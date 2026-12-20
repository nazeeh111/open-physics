"""Four nonzero minors witnessing absolute irreducibility over C.

Use only integer arithmetic and Németh et al., Eq. (12). Multiply the
expression inside their brackets by 111 and clear the negative powers.
The result is h/2 in the paper. Test it before and after x=a^2, y=b^2.

For a polynomial H of degree d, use the linear map on pairs of polynomials
(U,V) of degree less than d given by
    H*(U_y - V_x) - U*H_y + V*H_x.
The gradient is in the kernel. Nullity one proves irreducibility by the
argument in Appendix A. The minors have entries in the Gaussian integers.
A nonzero reduction modulo 101 certifies a nonzero complex determinant.
This uses no irreducibility criterion in positive characteristic.
"""

MOD = 101

# Zero-based rows in lexicographic order (a,b) for a+b <= 2*d-2.
# Use the columns for U then V, both in lexicographic monomial order.
# Omit the column for the highest bidegree term of H_y in V.
ROWS = {
    1: (0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 22),
    2: (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 16, 17, 18, 19, 20, 21, 22,
        23, 24, 25, 26, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 42, 43,
        44, 45, 46, 47, 48, 49, 50, 51, 54, 55, 56, 57, 58, 59, 60, 62, 65,
        66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 85, 87, 89, 93, 100),
}


def monomials(bound):
    return [(i, j) for i in range(bound+1) for j in range(bound+1-i)]


def minor(power, imag):
    """Form the indicated square submatrix with i sent to imag modulo 101."""
    if (imag*imag+1) % MOD:
        raise ValueError('imag must be a square root of -1')
    k, d = power, 4*power
    # One term from each reversal pair and its negative under reversal.
    f = {(2*k, 2*k): 111, (k, 2*k): -3*(122+66*imag),
         (0, 2*k): 3*(56+114*imag), (2*k, k): 362-418*imag}
    f.update({(2*k-i, 2*k-j): -v for (i, j), v in f.items()})
    source, target = monomials(d-1), monomials(2*d-2)
    rows = ROWS[k]
    if len(set(rows)) != len(rows) or len(rows) != 2*len(source)-1:
        raise ValueError('the minor must have one fewer row than the full column count')
    matrix = []
    for index in rows:
        a, b = target[index]
        # The derivative lands on either the input monomial or a term of H.
        left = [(2*j-b-1)*f.get((a-i, b+1-j), 0) for i, j in source]
        right = [(a+1-2*i)*f.get((a+1-i, b-j), 0) for i, j in source
                 if (i, j) != (2*k, 2*k-1)]
        matrix.append([(v % MOD) for v in left+right])
    return matrix


def determinant(a):
    """Destructive elimination with row swaps over the field of 101 elements."""
    n, det = len(a), 1
    if any(len(row) != n for row in a):
        raise ValueError('expected a square matrix')
    for j in range(n):
        i = next((k for k in range(j, n) if a[k][j]), None)
        if i is None:
            return 0
        if i != j:
            a[i], a[j] = a[j], a[i]
            det = -det
        det = det*a[j][j] % MOD
        inv = pow(a[j][j], -1, MOD)
        for i in range(j+1, n):
            c = a[i][j]*inv % MOD
            if c:
                for r in range(j, n):
                    a[i][r] = (a[i][r]-c*a[j][r]) % MOD
    return det


def check():
    for k, expected in ((1, (24, 62)), (2, (92, 57))):
        values = tuple(determinant(minor(k, t)) for t in (10, -10))
        if values != expected:
            raise ArithmeticError((k, values, expected))
        print('Substitution power', k, 'rank', len(ROWS[k]), 'minor residues', values)


if __name__ == '__main__':
    check()
