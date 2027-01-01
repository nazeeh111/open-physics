// Discrete heat-bath dynamics on S^2 with a prescribed sequence of axes.
// The local field excludes the updated site. Random sites, uniforms, azimuths
// and initial spins are shared across every field sequence within a set.
#include <cmath>
#include <vector>
#include <iostream>
#include <iomanip>
#include <chrono>
#include <random>
#include <array>
#include <algorithm>
using namespace std;
using Clock=chrono::steady_clock;
struct V{
    double a,b,c;
    V operator+(V v)const{return {a+v.a,b+v.b,c+v.c};}
    V operator-(V v)const{return {a-v.a,b-v.b,c-v.c};}
    V operator*(double t)const{return {a*t,b*t,c*t};}
    double dot(V u)const{return a*u.a+b*u.b+c*u.c;}
    V cross(V v)const{return {b*v.c-c*v.b,c*v.a-a*v.c,a*v.b-b*v.a};}
    V unit()const{return *this*(1./sqrt(dot(*this)));}
    void read(){cin>>a>>b>>c;}
    void print(){cout<<" "<<a<<" "<<b<<" "<<c;}
};
struct Basis{
    V x,y,z;
    void set(V v){
        x=v;
        V a=abs(v.c)<.75?V{0.,0.,1.}:V{1.,0.,0.};
        y=x.cross(a).unit();z=x.cross(y);
    }
};
double inverse(double h,double u){
    if(h==0.)return 2.*u-1.;
    return max(-1.,min(1.,log1p(expm1(2.*h)*u)/h-1.));
}
V draw(Basis B,double h,double u,double p,double q){
    double z=inverse(h,u);
    return B.x*z+(B.y*p+B.z*q)*sqrt(max(0.,1.-z*z));
}
struct Arm{
    array<Basis,4> axes;
    vector<int> key,end;
};
int main(){
    cout<<setprecision(17);int mode;const double tau=2*acos(-1.);
    while(cin>>mode){
        if(mode==-1){
            double x,u;cin>>x>>u;cout<<inverse(x,u)<<"\n";continue;
        }
        if(mode==-2){
            V total,spin,v;double u,p,K;int n;
            cin>>n>>K;total.read();spin.read();v.read();cin>>u>>p;
            Basis ax;ax.set(v);V y=total-spin;
            double h=K*y.dot(v)/n;
            cout<<h;V a=draw(ax,h,u,cos(p),sin(p));a.print();(y+a).print();cout<<"\n";continue;
        }
        int n,T,m,k,offset;uint64_t seed;double K;
        cin>>n>>T>>m>>k>>offset>>seed>>K;
        if(mode!=1||n<64||m<1||k<1||T<64||!cin)return 1;
        vector<Arm> plan(m);
        for(auto& arm:plan){
            for(auto& q:arm.axes){
                V v;v.read();if(abs(v.dot(v)-1.)>1.e-12)return 2;q.set(v);
            }
            int len;cin>>len;
            if(len<1||len>10)return 3;
            int s=0;
            for(int i=0;i<len;++i){
                int j,t;cin>>j>>t;if(t<=0||j<0||j>=4)return 4;
                s+=t;arm.end.push_back(s);arm.key.push_back(j);
            }
            if(s!=T||!cin)return 5;
        }
        // Checkpoints use nearest integer with ties to even.
        int grid[64];for(int j=0;j<64;++j)grid[j]=int(nearbyint((j+1)*T/64.));
        for(int i=offset;i<offset+k;++i){
            mt19937_64 rng(seed+i);
            uniform_int_distribution<int> site(0,n-1);
            auto tick=Clock::now();
            auto unif=[&](){return generate_canonical<double,53>(rng);};
            vector<V> first(n);V sum{0.,0.,0.};
            for(V& s:first){
                double z=2.*unif()-1.,a=tau*unif(),r=sqrt(max(0.,1.-z*z));
                s={r*cos(a),r*sin(a),z};sum=sum+s;
            }
            vector<int> sites(T);vector<V> randoms(T);
            for(int j=0;j<T;++j){
                sites[j]=site(rng);double u=unif(),a=tau*unif();randoms[j]={u,cos(a),sin(a)};
            }
            cout<<i;(sum*(1./n)).print();
            for(const Arm& arm:plan){
                V S=sum;vector<V> row=first;
                double levels[]={.22,.35,.50};
                int firsthit[]={-1,-1,-1};
                int block=0,check=0;double r=S.dot(S)/(double(n)*n);
                for(int t=0;t<3;++t)if(r>=levels[t]*levels[t])firsthit[t]=0;
                double peak=r;array<V,5> boundaries{};
                if(arm.key.size()>5)return 6;
                for(int j=0;j<T;++j){
                    const Basis& axis=arm.axes[arm.key[block]];
                    V& s=row[sites[j]];
                    S=S-s;
                    double h=K*S.dot(axis.x)/n;
                    V u=randoms[j];
                    s=draw(axis,h,u.a,u.b,u.c);S=S+s;
                    r=S.dot(S)/(double(n)*n);if(!(r>=0.&&r<1.00000001))return 7;
                    peak=max(peak,r);
                    for(int t=0;t<3;++t)if(firsthit[t]<0&&r>=levels[t]*levels[t])firsthit[t]=j+1;
                    if(check<64&&j+1==grid[check]){(S*(1./n)).print();++check;}
                    if(j+1==arm.end[block]){boundaries[block]=S*(1./n);++block;}
                }
                if(block!=int(arm.key.size())||check!=64)return 8;
                for(auto a:boundaries)a.print();
                for(int t:firsthit)cout<<" "<<t;
                V test{0.,0.,0.};double worst=0.;
                for(auto v:row){test=test+v;worst=max(worst,abs(1.-v.dot(v)));}
                cout<<" "<<sqrt(peak)<<" "<<worst<<" "<<sqrt((test-S).dot(test-S))/n;
            }
            cout<<" "<<chrono::duration<double>(Clock::now()-tick).count()<<"\n"<<flush;
        }
    }
}
