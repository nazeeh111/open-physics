"""Exact upper bounds when any one test is dropped. No solver required."""


def basis():
    for K in (3,4,5):
        for j in range(8):
            A=[128*int(w==j) for w in range(8)]
            # Direct expansion of (1+3z)^(7-j)(1-z)^j through z^2.
            poly=[1,0,0]
            for t in range(7):
                c=-1 if t<j else 3
                poly=[x+c*y for x,y in zip(poly,[0]+poly[:-1])]
            B=[K*x for x in poly]
            S=[(-1)**j*x for x in B]
            D=[x-y for x,y in zip(B,A)]
            left=2*(5*D[0]+2*D[1]+D[2])
            right=((3*K-10)*A[0]+(3*K-4)*A[1]+(K-2)*A[2]+K*A[3]+4*(S[0]+S[1]))
            if left!=right:
                raise ValueError((K,j,left,right))
    print('Enumerator identity verified on all input columns at K = 3, 4, 5.')


if __name__=='__main__':
    basis()
