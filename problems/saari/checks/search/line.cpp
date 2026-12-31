#include <array>
#include <algorithm>
#include <cmath>
#include <cstring>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <chrono>
using namespace std;
constexpr int N=10;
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
constexpr int K=2*N+6;

template <class T> struct Pair{
    V<T> d[K];
    T s[K],b[K],is,r;
    V<T> step(int n,V<T> x){
        d[n]=x;
        T q=0;
        for(int j=0;j<(n+1)/2;++j)q+=d[j].x*d[n-j].x+d[j].y*d[n-j].y;
        for(int j=0;j<n/2;++j)q+=d[j].z*d[n-j-1].z;
        q=2*q;
        if(!(n&1))q+=d[n/2].x*d[n/2].x+d[n/2].y*d[n/2].y;
        if(n&1)q+=d[n/2].z*d[n/2].z;
        s[n]=q;
        if(!n){is=inv(q);r=rsqrt(q);b[n]=is*r;}
        else{
           T se=0,sk=0;for(int j=1;j<=n;j++){T l=s[j]*b[n-j];se+=l;sk+=double(j)*l;}
           r=(-0.5/n)*sk;
           b[n]=is*(r-se);
        }
        V<T> f={0,0,0};
        for(int j=0;j<=n;j++)f+=b[j]*d[n-j];
        return f;
    }
};
template<class T>
void evaluate(T *a,T *F,int k){
    T m[4]={1,a[7],a[8],a[9]};
    T M=1+m[1]+m[2]+m[3];
    V<T> Q[4]={{0,0,0},{1,0,a[4]},{a[0],a[1],a[5]},{a[2],a[3],a[6]}};
    Pair<T> pairs[6];
    for(int n=0;n<k;++n){
        V<T> A[4]={};
        T U=0;
        int z=0;
        for(int i=0;i<4;i++)for(int j=i+1;j<4;j++){
           auto f=pairs[z].step(n,Q[i]-Q[j]);
           A[i]=A[i]-m[j]*f;
           A[j]=A[j]+m[i]*f;
           U+=m[i]*m[j]*pairs[z].r;
           z++;
        }
        F[n]=U;
        if(!n){
            T z=0,t=0;
            for(int i=1;i<4;i++){T v=m[i]*Q[i].z;z+=v;t+=v*Q[i].z;}
            F[n]=t-z*z*inv(M)-U;
        }
        for(int i=0;i<4;i++)Q[i]={(1./((2*n+1)*(2*n+2)))*A[i].x,(1./((2*n+1)*(2*n+2)))*A[i].y,(1./((2*n+2)*(2*n+3)))*A[i].z};
    }
}
using X=array<double,N>;
std::mt19937_64 rng;
double uniform(double a=0,double b=1){return uniform_real_distribution<double>(a,b)(rng);}
double normal(){return normal_distribution<double>()(rng);}

bool ok(X x){
    double a=x[0],b=x[1],c=x[2],d=x[3];
    for(int j=7;j<N;j++)if(x[j]<.003||x[j]>100)return false;
    if(abs(a)>10||abs(b)>10||abs(c)>10||abs(d)>10||abs(b)+abs(d)<.01)return false;
    return a*a+b*b>.01&&(a-1)*(a-1)+b*b>.01&&c*c+d*d>.01&&(c-1)*(c-1)+d*d>.01&&(a-c)*(a-c)+(b-d)*(b-d)>.01;
}
void normalize_vel(X &x){
   double y[N];x[4]=1+normal()*.12; x[5]=x[0]+normal()*.12; x[6]=x[2]+normal()*.12;
   evaluate(x.data(),y,1);
   double m[]={1,x[7],x[8],x[9]},a[]={0,1,x[0],x[2]},b[]={0,0,x[1],x[3]};
   double U=0;
   for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)U+=m[i]*m[j]/hypot(a[i]-a[j],b[i]-b[j]);
   for(int j=4;j<7;j++)x[j]*=sqrt(U/(U+y[0]));
}
X randomX(){
   X x;
   do{
      x[0]=uniform(-2.5,-.5);x[2]=uniform(1.5,3.5);
      x[1]=uniform(.04,.5);x[3]=uniform(-.5,.5);
      for(int j=7;j<N;j++)x[j]=exp(uniform(-1.5,1.5));
   }while(!ok(x));
   normalize_vel(x);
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
    double damping=1e-11;
    for(int it=0;it<maxit;++it){
       D Xd[N],Fd[N];
       for(int j=0;j<N;j++){Xd[j]=x[j];Xd[j].g[j]=1;}
       evaluate(Xd,Fd,k);njac++;
       double w[N],d[N],A[N][N],F[N],J[N][N],loss=0;
       for(int j=0;j<N;j++)d[j]=j>=k?0:j>=7?min(3.,.5+abs(x[j])):1;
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
       if(argc==15)for(int j=0;j<N;j++)x[j]=atof(argv[5+j]);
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
