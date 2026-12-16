#include <cstdint>
#include <complex>
#include <algorithm>
#include <cmath>
using namespace std;
using c=complex<double>;
extern "C" double score(int k,int ne,const int*flip,const int*sign,const c*factor,const double*weight,const c*x,const c*u,c*g,double*detail,double*r) {
    c M[3][3],A[3][3],B[3][3],H[3][3]={};
    double total=0;
    fill_n(g,128*k,c(0));
    for(int e=0;e<ne;e++){
        for(int i=0;i<k;i++) for(int j=0;j<k;j++){
            c w=0;
            for(int b=0;b<128;b++){
                c tmp=conj(x[(b^flip[e])*k+i])*x[b*k+j];
                if(__builtin_parity((unsigned)(b&sign[e])))w-=tmp;else w+=tmp;
            }
            M[i][j]=factor[e]*w;
        }
        double tr=0,norm=0;
        for(int i=0;i<k;i++)for(int j=0;j<k;j++){
            c w=0; for(int l=0;l<k;l++)w+=u[k*i+l]*M[l][j];
            A[i][j]=w;
            if(i==j)tr+=w.real()/k;
        }
        for(int i=0;i<k;i++)A[i][i]-=tr;
        r[e]=tr;
        for(int i=0;i<k;i++)for(int j=0;j<k;j++){
            norm+=real(A[i][j]*A[j][i]);
            c w=0;for(int l=0;l<k;l++)w+=A[i][l]*u[k*l+j];
            B[i][j]=4.*weight[e]*w;
        }
        detail[e]=norm;
        total+=weight[e]*norm;
        for(int i=0;i<k;i++)for(int j=0;j<k;j++){
            for(int l=0;l<k;l++)H[i][j]+=(A[i][l]+(i==l?tr:0.))*B[l][j];
        }
        for(int b=0;b<128;b++){
            c mu=__builtin_parity((unsigned)(b&sign[e]))?-factor[e]:factor[e];
            for(int j=0;j<k;j++){
                c w=0;for(int i=0;i<k;i++) w+=x[b*k+i]*B[i][j];
                g[(b^flip[e])*k+j]+=mu*w;
            }
        }
    }
    for(int b=0;b<128;b++)for(int j=0;j<k;j++)for(int i=0;i<k;i++)g[b*k+j]-=x[b*k+i]*H[i][j];
    return total;
}

// X has full column rank, U=(X*X)^(-1). A[j] is the sum of squares
// of weight j expectations of the density X U X*/k. The Walsh transform
// is unnormalized; i^(number of Y's) converts X^f Z^s to Hermitian Paulis.
static void walsh(c *a) {
    for (int h=1; h<128; h*=2)
        for (int i=0; i<128; i+=2*h)
            for (int j=i; j<i+h; ++j) {
                c x=a[j], y=a[j+h];
                a[j]=x+y;
                a[j+h]=x-y;
            }
}

// Add sum_j scale[j]*(A[j]-target[j])^2 + linear[j]*A[j].
// The real gradient for sum_j C[j]*A[j] is (4/k)*(I-X U X*) S X U,
// S = sum_E C[wt(E)] tr(rho E) E. g already contains the KL gradient.
extern "C" double penalty(int k,const c *x,const c *u,const double *target,
                          const double *scale,const double *linear,c *g,double *A) {
    const c phase[]={1.,c(0,1),-1.,c(0,-1)};
    c y[128][3]={}, z[128][3]={}, tmp[128], p[3][3]={};
    double r[128][128], coeff[8];
    fill_n(A,8,0.);
    for(int b=0;b<128;b++) for(int i=0;i<k;i++) for(int j=0;j<k;j++)
        y[b][i]+=x[b*k+j]*u[j*k+i];
    for(int f=0;f<128;f++){
        for(int b=0;b<128;b++){
            c t=0.;
            for(int j=0;j<k;j++) t+=y[b][j]*conj(x[(b^f)*k+j]);
            tmp[b]=t/double(k);
        }
        walsh(tmp);
        for(int s=0;s<128;s++){
            double t=real(phase[__builtin_popcount(f&s)%4]*tmp[s]);
            r[f][s]=t;
            A[__builtin_popcount(f|s)]+=t*t;
        }
    }
    double cost=0.;
    bool active=false;
    for(int j=0;j<=7;j++){
        const double d=A[j]-target[j];
        cost+=scale[j]*d*d+linear[j]*A[j];
        coeff[j]=2.*scale[j]*d+linear[j];
        active|=(coeff[j]!=0.);
    }
    if(!active) return cost;
    for(int f=0;f<128;f++){
        for(int s=0;s<128;s++)
            tmp[s]=phase[__builtin_popcount(f&s)%4]*(r[f][s]*coeff[__builtin_popcount(f|s)]);
        walsh(tmp);
        for(int b=0;b<128;b++) for(int j=0;j<k;j++)
            z[b^f][j]+=tmp[b]*y[b][j];
    }
    for(int i=0;i<k;i++) for(int j=0;j<k;j++) for(int b=0;b<128;b++)
        p[i][j]+=conj(x[b*k+i])*z[b][j];
    for(int b=0;b<128;b++) for(int i=0;i<k;i++){
        c t=z[b][i];
        for(int j=0;j<k;j++) t-=y[b][j]*p[j][i];
        g[b*k+i]+=(4./k)*t;
    }
    return cost;
}
