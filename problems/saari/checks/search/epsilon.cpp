#include <array>
#include <algorithm>
#include <cmath>
#include <cstring>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <chrono>
using namespace std;
constexpr int N=7;
struct D{
    double y,g[N];
    D()=default;
    D(double a): y(a),g{}{}
    void operator+=(D b){y+=b.y;for(int i=0;i<N;++i)g[i]+=b.g[i];}
};
#define DO(op,gv,dx) inline D operator op(D a,D b){D t;t.y=gv;for(int i=0;i<N;++i)t.g[i]=dx;return t;}
DO(+,a.y+b.y,a.g[i]+b.g[i])
DO(-,a.y-b.y,a.g[i]-b.g[i])
DO(*,a.y*b.y,a.y*b.g[i]+b.y*a.g[i])
inline D operator*(double a,D b){b.y*=a;for(int i=0;i<N;++i)b.g[i]*=a;return b;}
inline D inv(D a){double inv=1/a.y;a.y=inv;for(int i=0;i<N;++i)a.g[i]*=-inv*inv;return a;}
inline D rsqrt(D a){double r=1/sqrt(a.y);a.y=r;for(int i=0;i<N;++i)a.g[i]*=-0.5*r*r*r;return a;}
inline double inv(double a){return 1/a;}
inline double rsqrt(double a){return 1/sqrt(a);}
template <class T> struct V{
    T x,y,z;
    void operator+=(V<T> b){x+=b.x;y+=b.y;z+=b.z;}
};
template <class T> inline V<T> operator+(V<T> a,V<T> b){return {a.x+b.x,a.y+b.y,a.z+b.z};}
template <class T> inline V<T> operator-(V<T> a,V<T> b){return {a.x-b.x,a.y-b.y,a.z-b.z};}
template <class T> inline V<T> operator*(T a,V<T> b){return {a*b.x,a*b.y,a*b.z};}
template <class T> inline T dot(V<T> a,V<T> b){return a.x*b.x+a.y*b.y+a.z*b.z;}
constexpr int K=2*N+10;
template <class T> struct Pair{
    V<T> d[K];
    T s[K],b[K],is,r;
    bool even;
    V<T> step(int n,V<T> x){
        d[n]=x;
        if(even&&(n&1)){s[n]=b[n]=T(0);}
        else{
            T q=0;
            for(int j=0;j<(n+1)/2;++j)q+=dot(d[j],d[n-j]);
            q=2*q;
            if(!(n&1))q+=dot(d[n/2],d[n/2]);
            s[n]=q;
            if(!n){is=inv(q);r=rsqrt(q);b[n]=is*r;}
            else{
                T a=0;for(int j=even?2:1;j<=n;j+=even?2:1)a+=double(2*n+j)*s[j]*b[n-j];
                b[n]=(-0.5/n)*is*a;
                if(!(n&1)){T f=0;for(int j=even?2:1;j<=n;j+=even?2:1)f+=double(j)*s[j]*b[n-j];r=(-0.5/n)*f;}
            }
        }
        V<T> f={0,0,0};
        for(int j=0;j<=n;j+=even?2:1)f+=b[j]*d[n-j];
        return f;
    }
};

template <class T>
void residual(T a,T b,T z,T *out,int k){
    V<T> B[K],A[K],U[K];
    T W[K];
    A[0]={0,0,1};A[1]={.5,0,0};
    B[0]={a,b,0};B[1]={0,0,z};
    U[0]={0,0,0};U[1]={rsqrt(1+a*a+b*b)-.5*z*z,0,0};
    Pair<T> AB;AB.even=false;
    for(int n=0;n<=2*k;++n){
        V<T> f=AB.step(n,A[n]-B[n]);
        T c=1./((n+2)*(n+1));
        A[n+2]=(T(-.25)*c)*A[n];
        V<T> np=(n&1)?V<T>{2*f.x,2*f.y,0}:V<T>{0,0,2*f.z};
        B[n+2]=c*(T(2)*f-np);
        if(!(n&1)){
            W[n]=0;
            for(int j=0;j<=n;j++)W[n]+=A[j].x*U[n-j].x+A[j].z*U[n-j].z;
            if(n)out[n/2-1]=2*AB.r-.5*W[n];
        }
        V<T> fw={0,0,0};
        for(int j=0;j<=n;j+=2)fw+=W[j]*A[n-j];
        U[n+2]=c*(T(-.25)*U[n]+T(.75)*fw-T(.5)*np);
    }
}
template <class T> void evaluate(T *x,T *F,int k){
    T g[K];
    residual(x[0],x[1],x[2],F,k);
    residual(x[3],x[4],x[5],g,k);
    for(int j=0;j<k;j++)F[j]+=x[6]*g[j];
}
using X=array<double,N>;
std::mt19937_64 rng;
double uniform(double a=0,double b=1){return uniform_real_distribution<double>(a,b)(rng);}
double normal(){return normal_distribution<double>()(rng);}

bool ok(X x){
    return abs(x[0])<10&&x[1]>.025&&x[1]<10&&abs(x[2])<5&&abs(x[3])<10&&x[4]>.025&&x[4]<10&&abs(x[5])<5&&x[6]>=.0001&&x[6]<1e4;
}
X randomX(){
   X x;
   do{
     for(int j=0;j<=3;j+=3){
       x[j]=uniform(-2.7,2.7);x[j+1]=exp(uniform(-2.,1.1));x[j+2]=uniform(-1.7,1.7);
     }
     x[6]=exp(uniform(-3.,3.));
   }while(!ok(x));
   return x;
}
void show(X x,int n=N){
    for(int i=0;i<n;i++)printf(" %.17g",x[i]);printf("\n");fflush(stdout);
}
bool solve(double G[N][N],double b[N],int k){
   for(int i=0;i<k;i++){
      int p=i;for(int j=i+1;j<k;j++)if(abs(G[j][i])>abs(G[p][i]))p=j;
      if(abs(G[p][i])<1e-27)return false;
      if(p!=i){swap(b[p],b[i]);for(int j=i;j<k;j++)swap(G[p][j],G[i][j]);}
      for(int j=i+1;j<k;j++){double c=G[j][i]/G[i][i];for(int h=i+1;h<k;h++)G[j][h]-=c*G[i][h];b[j]-=c*b[i];}
   }
   for(int i=k-1;i>=0;--i){for(int j=i+1;j<k;++j)b[i]-=G[i][j]*b[j];b[i]/=G[i][i];}
   return true;
}
int nfev=0,njac=0;
double sq(double a){return a*a;}
bool root(X& x,int k,int maxit,bool log=false){
    double damping=1e-7;
    for(int it=0;it<maxit;++it){
       D Xd[N],Fd[N];
       for(int j=0;j<N;j++){Xd[j]=x[j];Xd[j].g[j]=1;}
       evaluate(Xd,Fd,k);njac++;
       double w[N],d[N],A[N][N],F[N],J[N][N],loss=0;
       for(int j=0;j<N;j++)d[j]=j>=k?0:j==6?.05+x[6]:1.;
       for(int i=0;i<k;i++){
          double z=0;
          for(int j=0;j<k;j++)z+=sq(Fd[i].g[j]*d[j]);
          w[i]=1/sqrt(z+1e-100);
          F[i]=Fd[i].y*w[i];loss+=sq(F[i]);
          for(int j=0;j<k;j++)J[i][j]=Fd[i].g[j]*d[j]*w[i];
       }
       if(log){printf("%d: %g, %g",it,loss,damping);show(x);}
       if(loss<1e-29)return true;
       if(!(loss<1e8))return false;
       bool good=false;
       for(int r=0;r<15;r++){
          if(damping>1e9)break;
          double b[N]={},G[N][N]={};
          if(damping<1e-17){for(int i=0;i<k;i++){b[i]=-F[i];for(int j=0;j<k;j++)G[i][j]=J[i][j];}}
          else {
              for(int i=0;i<k;i++){
                for(int j=0;j<k;j++){
                   b[i]-=J[j][i]*F[j];
                   for(int h=0;h<k;h++)G[i][h]+=J[j][i]*J[j][h];
                }
                G[i][i]+=damping;
              }
          }
          if(!solve(G,b,k)){damping=max(1e-16,10*damping);continue;}
          X v=x;
          double longest=0;for(int j=0;j<k;j++)longest=max(longest,abs(b[j]));
          double c=min(1.,.65/longest);
          for(int j=0;j<k;j++)v[j]+=c*d[j]*b[j];
          if(!ok(v)){damping=max(1e-16,10*damping);continue;}
          double fo[N],newloss=0;
          evaluate(v.data(),fo,k);nfev++;
          for(int j=0;j<k;j++)newloss+=sq(fo[j]*w[j]);
          if(newloss<loss){
             x=v;good=true;
             damping=max(1e-24,damping*(newloss<.1*loss?.05:.35));
             break;
          }
          damping=max(1e-16,10*damping);
       }
       if(!good)return false;
    }
    return false;
}
int main(int argc,char **argv){
    int n=atoi(argv[1]),k=atoi(argv[2]),s=atoi(argv[3]),mx=atoi(argv[4]),count=0;
    rng.seed(s);
    auto t0=chrono::steady_clock::now();
    for(int r=0;r<n;r++){
       X x=randomX();
       if(argc==12)for(int j=0;j<N;j++)x[j]=atof(argv[5+j]);
       if(root(x,k,mx,n==1)){
          double f[K];evaluate(x.data(),f,k+2);
          printf("%d %d %.5g %.5g",r,k,f[k],f[k+1]);show(x);count++;
       }
       if((r+1)%1000==0||r==n-1){
         double dt=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
         fprintf(stderr,"%d/%d in %.2f s (%d %d)\n",count,r+1,dt,njac,nfev);
       }
    }
}
