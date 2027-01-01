// Power-of-two complement words as exact permutations of one common dataset.
// For each amplitude scale and order the initial predictor is v dot X.
#include <vector>
#include <cmath>
#include <algorithm>
#include <iostream>
#include <iomanip>
#include <random>
using namespace std;
using Vec=vector<double>;
using Ids=vector<int>;

int bit(int x){int s=0;for(;x;x>>=1)s^=x&1;return s;}
// Rotate the equal-quantile chunks within each label group. Each chunk is
// contiguous in arrival order of that group, with no repeated sample.
Ids order(const Vec& labels,int n,int flip,int rot){
    int q=1<<(n-1);
    Ids L[2],out;int count[]={0,0};
    for(int j=0;j<int(labels.size());++j)L[abs(labels[j])>1.?0:1].push_back(j);
    for(int i=0;i<2*q;++i){
        int s=bit(i)^flip;
        int j=(rot+count[s]++)%q;
        int lo=int(L[s].size())*j/q,hi=int(L[s].size())*(j+1)/q;
        for(;lo<hi;++lo)out.push_back(L[s][lo]);
    }
    return out;
}
double dot(const Vec& w,const double* x){
    double u=0.;for(int j=0;j<int(w.size());++j)u+=w[j]*x[j];
    return u;
}
struct Learner {
    double a;
    Vec w;bool bad=false;
    Learner(const Vec& row,double rho):a(1./rho),w(row){for(double& v:w)v*=rho;}
    void learn(const double *x,double y,double eta){
        if(bad)return;
        double z=dot(w,x),inc=eta*(y-a*z),b=a*inc;
        a+=z*inc;
        for(int k=0;k<int(w.size());k++)w[k]+=b*x[k];
        if(!(abs(a)+abs(w[0])<1.e6))bad=true;
    }
    void finish(bool save){
        double r2=dot(w,w.data());
        if(!(r2<1.e9))bad=true;
        if(bad){cout<<" 1 0 0 0 0";if(save)for(size_t i=0;i<w.size();++i)cout<<" 0";return;}
        cout<<" 0 "<<w[0]<<" "<<a<<" "<<r2-w[0]*w[0]<<" "<<a*w[0];
        if(save)for(double v:w)cout<<" "<<v;
    }
};
int main(){
    cout<<setprecision(17);
    int mode;
    while(cin>>mode){
        if(mode==-1){
            int n,flip,rot,N;
            cin>>n>>flip>>rot>>N;
            Vec y(N);for(double& a:y)cin>>a;
            auto ids=order(y,n,flip,rot);
            for(int i:ids)cout<<i<<" ";
            cout<<"\n";continue;
        }
        int d,N,offset,n,ng,keep;
        unsigned long long seed;
        double eta,L,R,p,sd;
        cin>>d>>N>>offset>>n>>seed>>eta>>L>>R>>p>>sd>>ng>>keep;
        if(!cin||d<3||N<1||N>500000||n<1||ng<1||mode!=1)return 2;
        Vec scales(ng);for(double& q:scales)cin>>q;
        for(int i=0;i<n;++i){
            Vec u(d);for(double& v:u)cin>>v;
            mt19937_64 engine(seed+i+offset);normal_distribution<double> normal;
            Vec x(size_t(d)*N),y(N);int count=0;
            for(int t=0;t<N;++t){
                for(int j=0;j<d;++j)x[t*d+j]=normal(engine);
                double z=x[t*d],r=z*z/2.;
                y[t]=copysign(1.,z)*((r>=L&&r<=R?1.:0.)-p)/sd;
                if(abs(y[t])>1.)count++;
            }
            cout<<i+offset<<" "<<count;
            for(int depth=1;depth<=3;++depth)for(int j=0;j<(1<<(depth-1));j++)for(int f=0;f<2;++f){
                auto ids=order(y,depth,f,j);
                for(double rho:scales){
                    Learner m(u,rho);
                    for(int t:ids)m.learn(x.data()+t*d,y[t],eta);
                    m.finish(i+offset<keep);
                }
            }
            cout<<"\n"<<flush;
        }
    }
}
