"""Small exact complex algebraic field interface to FLINT 3.6 (64-bit).

No rounded comparisons, Python object layout assumptions or private Python
wrapper fields. FLINT reports the sizes of the opaque C objects. The only
root routine called on an input polynomial requires it to be squarefree.
"""
from contextlib import contextmanager
import ctypes as ct
from fractions import Fraction
from functools import cmp_to_key, lru_cache
from importlib.util import find_spec
import math
from pathlib import Path
import re


def library():
    spec = find_spec('flint')
    if not spec or not spec.origin:
        raise ImportError("Use a 64-bit python-flint 0.9.0 wheel.")
    folder = Path(spec.origin).resolve().parent
    libs = sorted((folder / '.dylibs').glob('libflint*.dylib'))
    libs += sorted((folder.parent / 'python_flint.libs').glob('libflint*.so*'))
    if len(libs) != 1 or ct.sizeof(ct.c_long) != 8:
        raise ImportError("Expected one bundled FLINT library on 64-bit macOS or Linux.")
    return ct.CDLL(str(libs[0]))


lib = library()
P, L, I = ct.c_void_p, ct.c_long, ct.c_int
version = ct.string_at(ct.addressof(ct.c_char.in_dll(lib, 'flint_version'))).decode('ascii')
if not version.startswith('3.6.'):
    raise ImportError(f'Expected FLINT 3.6.x, found {version}')


def bind(name, result, *args):
    fun = getattr(lib, name)
    fun.argtypes, fun.restype = args, result
    return fun


def elem_size(name):
    size = bind('gr_ctx_sizeof_ctx', L)()
    ctx = ct.create_string_buffer(size)
    bind('gr_ctx_init_' + name, None, P)(ctx)
    try:
        return bind('gr_ctx_sizeof_elem', L, P)(ctx)
    finally:
        bind('gr_ctx_clear', None, P)(ctx)


size = elem_size('complex_qqbar')
expr_size = elem_size('fexpr')
init = bind('qqbar_init', None, P)
clear = bind('qqbar_clear', None, P)
copy = bind('qqbar_set', None, P, P)
set_si = bind('qqbar_set_si', None, P, L)
zero = bind('qqbar_is_zero', I, P)
eq = bind('qqbar_equal', I, P, P)
cmp_re = bind('qqbar_cmp_re', I, P, P)
cmp_im = bind('qqbar_cmp_im', I, P, P)
sgn_re = bind('qqbar_sgn_re', I, P)
sgn_im = bind('qqbar_sgn_im', I, P)
neg, conj, sqrt = [bind('qqbar_' + op, None, P, P) for op in ('neg', 'conj', 'sqrt')]
add, sub, mul, div = [bind('qqbar_' + op, None, P, P, P)
                      for op in ('add', 'sub', 'mul', 'div')]
vec_alloc = bind('_qqbar_vec_init', P, L)
vec_free = bind('_qqbar_vec_clear', None, P, L)
root_fn = bind('_qqbar_roots_poly_squarefree', I, P, P, L, L, L)
conjugates = bind('qqbar_conjugates', None, P, P)
expr_init = bind('fexpr_init', None, P)
expr_clear = bind('fexpr_clear', None, P)
expr_indexed = bind('qqbar_get_fexpr_root_indexed', None, P, P)
expr_str = bind('fexpr_get_str', P, P)
free = bind('flint_free', None, P)


@contextmanager
def vector(n):
    a = vec_alloc(n)
    if not a:
        raise MemoryError
    try:
        yield a
    finally:
        vec_free(a, n)


class A:
    """An immutable scalar. Construction accepts integers and rational strings."""
    __slots__ = ('p',)

    def __init__(self, x=0):
        self.p = ct.create_string_buffer(size)
        init(self.p)
        if type(x) is int:
            if -(1 << 62) < x < (1 << 62):
                set_si(self.p, x)
            else:
                q, r = divmod(x, 1 << 31)
                temp = A(q) * (1 << 31) + r
                copy(self.p, temp.p)
        elif isinstance(x, (str, Fraction)):
            t = Fraction(x)
            temp = A(t.numerator) / t.denominator
            copy(self.p, temp.p)
        elif isinstance(x, A):
            copy(self.p, x.p)
        else:
            raise TypeError('Use exact integer, rational or algebraic coefficients')

    def __del__(self, release=clear):
        if hasattr(self, 'p'):
            release(self.p)

    def __bool__(self):
        return not zero(self.p)

    def __eq__(self, y):
        if not isinstance(y, (A, int, str, Fraction)):
            return NotImplemented
        y = scalar(y)
        return bool(eq(self.p, y.p))

    def __neg__(self):
        z = A()
        neg(z.p, self.p)
        return z

    def conjugate(self):
        z = A()
        conj(z.p, self.p)
        return z

    def sqrt(self):
        z = A()
        sqrt(z.p, self.p)
        return z

    def positive(self):
        return sgn_im(self.p) == 0 and sgn_re(self.p) > 0

    def __add__(self, y):
        z, y = A(), scalar(y)
        add(z.p, self.p, y.p)
        return z

    __radd__ = __add__

    def __sub__(self, y):
        z, y = A(), scalar(y)
        sub(z.p, self.p, y.p)
        return z

    def __rsub__(self, y):
        return scalar(y) - self

    def __mul__(self, y):
        z, y = A(), scalar(y)
        mul(z.p, self.p, y.p)
        return z

    __rmul__ = __mul__

    def __truediv__(self, y):
        y = scalar(y)
        if not y:
            raise ZeroDivisionError
        z = A()
        div(z.p, self.p, y.p)
        return z

    def __rtruediv__(self, y):
        return scalar(y) / self

    def __pow__(self, e):
        if type(e) is not int:
            return NotImplemented
        if e < 0:
            return (1 / self) ** (-e)
        v, z = A(1), self
        while e:
            if e % 2:
                v = v*z
            e //= 2
            if e:
                z = z*z
        return v

    def json(self):
        # Ask FLINT for its exact minimal polynomial. Use our own specified
        # order on its roots so the serialization is independent of FLINT's.
        out = ct.create_string_buffer(expr_size)
        expr_init(out)
        try:
            expr_indexed(out, self.p)
            data = expr_str(out)
            try:
                line = ct.string_at(data).decode('ascii')
            finally:
                free(data)
        finally:
            expr_clear(out)
        match = re.fullmatch(r'PolynomialRootIndexed\(List\(([-0-9, ]+)\), [0-9]+\)', line)
        if not match:
            raise ValueError('Unable to serialize FLINT expression ' + line)
        poly = [int(t) for t in match.group(1).split(',')]
        if len(poly) == 2:
            return str(Fraction(-poly[0], poly[1]))
        degree = len(poly)-1
        with vector(degree) as roots:
            conjugates(roots, self.p)
            j = sum((cmp_re(roots+i*size, self.p) or cmp_im(roots+i*size, self.p)) < 0
                    for i in range(degree))
        return {'poly': poly, 'index': j}

    def __repr__(self):
        return str(self.json())


def scalar(x):
    return x if isinstance(x, A) else A(x)


def roots_squarefree(coeffs):
    """All distinct roots in lexicographic order (real part, imaginary part).

    Ascending coefficients. Reject non-squarefree input before calling FLINT,
    and verify d distinct zeros directly before returning.
    """
    f = list(map(scalar, coeffs))
    d = len(f)-1
    if d < 1 or not f[-1]:
        raise ValueError('expected positive degree')
    a, b = f[:], [i*f[i] for i in range(1, d+1)]
    while b:
        while len(a) >= len(b):
            scale = a[-1] / b[-1]
            k = len(a)-len(b)
            for i, c in enumerate(b):
                a[i+k] = a[i+k] - scale*c
            while a and not a[-1]:
                a.pop()
        a, b = b, a
    if len(a) != 1:
        raise ValueError('expected squarefree polynomial')
    if d == 1:
        return [-f[0]/f[1]]
    with vector(d+1) as vec, vector(d) as out:
        for i, c in enumerate(f):
            copy(vec+i*size, c.p)
        if root_fn(out, vec, d+1, -1, -1) != 1:
            raise ArithmeticError('FLINT failed to split polynomial')
        roots = [A() for _ in range(d)]
        for i, a in enumerate(roots):
            copy(a.p, out+i*size)
    # Combining unrelated conjugates can pass through extremely large
    # extensions. Degree-many distinct exact zeros give the same check.
    roots.sort(key=cmp_to_key(lambda x, y: cmp_re(x.p, y.p) or cmp_im(x.p, y.p)))
    for i, r in enumerate(roots):
        if i and r == roots[i-1]:
            raise ArithmeticError('duplicate root')
        value = f[-1]
        for c in reversed(f[:-1]):
            value = value*r + c
        if value:
            raise ArithmeticError('not a root')
    return roots


@lru_cache(maxsize=128)
def _integer_roots(poly):
    return roots_squarefree(poly)


def read_scalar(value):
    """Safe JSON input, without evaluating code or accepting floats."""
    if isinstance(value, dict):
        if set(value) == {'poly', 'index'}:
            j, poly = value['index'], value['poly']
            if type(j) is not int or not isinstance(poly, list) or not 0 <= j < len(poly)-1:
                raise ValueError('bad root index')
            # A float or boolean can compare equal to an int in a cache key.
            if not all(type(c) is int for c in poly):
                raise ValueError('root polynomial must have integer coefficients')
            return _integer_roots(tuple(poly))[j]
        if set(value) == {'sqrt'}:
            return read_scalar(value['sqrt']).sqrt()
        if set(value) == {'mul'}:
            if not isinstance(value['mul'], list) or not value['mul']:
                raise ValueError('expected a nonempty array of factors')
            return math.prod(map(read_scalar, value['mul']), start=A(1))
        if set(value) == {'re', 'im'}:
            return A(value['re']) + A(-1).sqrt()*A(value['im'])
    return A(value)
