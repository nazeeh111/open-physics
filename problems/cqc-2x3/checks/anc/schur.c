/* Optional accelerator for the integer Schur test in planes.py.
   cc -std=c11 -O3 -fPIC -shared schur.c -o schur.so
   Uses signed 128 bit arithmetic. The matrix arrives rounded down,
   scaled by a power of two and with the order subtracted on the diagonal. */
#include <stdint.h>
#include <limits.h>

typedef __int128 Wide;
static const Wide unit = (Wide)1 << 64;
static const Wide limit = (Wide)1 << 62;

/* Floor of sqrt(p * 2^64). Trial roots are at most 2^64 - 1.
   The input p is positive and bounded by INT64_MAX. */
static Wide root(int64_t p) {
    typedef unsigned __int128 UW;
    UW x = 0, v = (UW)p << 64;
    for (int i = 63; i >= 0; --i) {
        UW y = x + ((UW)1 << i);
        if (y*y <= v) x = y;
    }
    return (Wide)x;
}

int positive(int n, int64_t *a) {
    if (n < 1 || n > 256) return -1;
    int64_t w[256];
    for (int m = n - 1; m >= 0; --m) {
        int64_t *last = a + n*m;
        if (last[m] <= 0) return 0;
        Wide d = root(last[m]);
        for (int i = 0; i < m; ++i) {
            /* Truncation towards zero, error strictly below one.
               A signed 64 bit input times 2^64 fits in signed 128. */
            Wide u = (last[i] * unit)/d;
            if (u < -limit || u > limit) return -1;
            w[i] = (int64_t)u;
        }
        for (int i = 0; i < m; ++i) {
            for (int j = 0; j <= i; ++j) {
                /* Truncation again. The product has size at most
                   2^124, the quotient at most 2^60. */
                Wide v = ((Wide)w[i] * w[j])/unit;
                Wide z = (Wide)a[i*n+j] - v - (i==j ? 2*m : 0);
                if (z < INT64_MIN || z > INT64_MAX) return -1;
                a[i*n+j] = (int64_t)z;
            }
        }
    }
    return 1;
}
