// Two hidden Gaussian axes, one visible scalar. The scheduler reads labels only.
// Different geometries have the same labels, projected length and other coordinates.
#include <vector>
#include <array>
#include <algorithm>
#include <cmath>
#include <iostream>
#include <iomanip>
#include <chrono>
#include <random>
#include <numeric>
using namespace std;
using Clock=chrono::steady_clock;
using Vec=vector<double>;
using Ids=vector<int>;
struct Code{
    double span,scale;
    double value(int digit,int sign)const{
        return 1.5+sign*(1.+span*(2.*digit/63.-1.))/scale;
    }
    int category(double y)const{
        int k=int(lround(((abs(y-1.5)*scale-1.)/span+1.)*31.5));
        if(k<0||k>=64)throw 1;
        return ((k%4+(k/4)%4+k/16)%4)^(y<1.5?1:0);
    }
    double label(double z,double t,mt19937_64& r)const{
        // The auxiliary axis selector is independent of the two projections.
        int family=r()&1U;
        double u=generate_canonical<double,53>(r);
        int raw=2*family+(u*(z*z+t*t)>=z*z);
        int high=r()&15U;
        int digit=4*high+((raw-high%4-high/4+8)%4);
        return value(digit,(r()&1U)?1:-1);
    }
};
struct Turn{
    double s,c;
    explicit Turn(double a):s(sin(a)),c(cos(a)){}
    void rotate(double& z,double& t)const{
        double a=c*z-s*t,b=s*z+c*t;z=a;t=b;
    }
};
struct Projected{
    double a,b;
    void advance(double z,double t,double u,double v,double y,double eta){
        double r=sqrt(max(0.,1.-a*a-b*b));
        double P=a*z+b*t+r*u;
        double l=eta*(y-.5*P*P)*P;
        double g=a+l*z,h=b+l*t,j=r+l*u;
        double w=1./sqrt(g*g+h*h+j*j+l*l*v);
        a=g*w;b=h*w;
    }
};
void full(Vec& x,const double* row,double z,double t,double y,double eta){
    double P=x[0]*z+x[1]*t;
    for(size_t i=2;i<x.size();++i)P+=row[i]*x[i];
    double l=eta*(y-.5*P*P)*P;
    x[0]+=l*z;x[1]+=l*t;
    double r=x[0]*x[0]+x[1]*x[1];
    for(size_t i=2;i<x.size();++i){x[i]+=l*row[i];r+=x[i]*x[i];}
    double a=1./sqrt(r);for(double& z:x)z*=a;
}
int main(){
    cout<<setprecision(17);int mode;
    while(cin>>mode){
        Code f;cin>>f.span>>f.scale;
        if(mode==-1){
            double y;cin>>y;cout<<f.category(y)<<"\n";continue;
        }
        if(mode==-2){
            Projected m;double z,t,u,v,y,eta;cin>>m.a>>m.b>>z>>t>>u>>v>>y>>eta;
            Vec w={m.a,m.b,sqrt(max(0.,1-m.a*m.a-m.b*m.b)),0.},row={z,t,u,sqrt(v)};
            m.advance(z,t,u,v,y,eta);full(w,row.data(),z,t,y,eta);
            cout<<m.a<<" "<<m.b<<" "<<w[0]<<" "<<w[1]<<"\n";continue;
        }
        if(mode==-3){
            int d;double y,h;cin>>d>>y>>h;
            Vec w(d),x(d);for(auto& v:w)cin>>v;for(auto& v:x)cin>>v;
            full(w,x.data(),x[0],x[1],y,h);for(auto q:w)cout<<q<<" ";cout<<"\n";continue;
        }
        int d,N,raw,n,offset;uint64_t seed;double b1,b2,eta;
        cin>>d>>N>>raw>>n>>offset>>seed>>b1>>b2>>eta;
        if(!cin||mode!=1||d<4||N<d||n<1||N%d||size_t(N)*(raw?d:4)>18000000ULL)return 2;
        for(int i=0;i<n;++i){
            Vec v(d);
            for(double& z:v)cin>>z;
            if(!cin)return 3;
            mt19937_64 rng(seed+i+offset);normal_distribution<double> normal;
            chi_squared_distribution<double> sq(d-3);
            auto tick=Clock::now();
            int dim=raw?d:4;
            Vec x(size_t(N)*dim),y(N);array<Ids,4> bins;
            for(int j=0;j<N;++j){
                double* a=&x[size_t(j)*dim];
                if(raw){for(int k=0;k<d;++k)a[k]=normal(rng);}
                else{a[0]=normal(rng);a[1]=normal(rng);a[2]=normal(rng);a[3]=sq(rng);}
                y[j]=f.label(a[0],a[1],rng);
                int g=f.category(y[j]);bins[g].push_back(j);
            }
            cout<<i+offset;
            for(auto& g:bins)cout<<" "<<g.size();
            // From the conditional label, q=0,1,2,3 has top axis x,y,beta,beta+pi/2.
            for(int arm=0;arm<5;++arm){
                Turn b(arm==3?0.:(arm==4?b2:b1));
                Vec row=v;Projected m{v[0],v[1]};
                array<int,3> first;double init=m.a*m.a+m.b*m.b;
                double levels[]={.1,.25,.4};
                for(int j=0;j<3;++j)first[j]=init>=levels[j]?0:-1;
                bool bad=false;int counter=0;
                auto apply=[&](int j){
                    ++counter;
                    if(!bad){
                        const double* a=&x[size_t(j)*dim];
                        double z=a[0],t=a[1];
                        if(f.category(y[j])>=2)b.rotate(z,t);
                        if(raw){full(row,a,z,t,y[j],eta);m.a=row[0];m.b=row[1];}
                        else m.advance(z,t,a[2],a[3],y[j],eta);
                        double r=m.a*m.a+m.b*m.b;
                        if(!(r<=1.0000001)){bad=true;m.a=m.b=0.;}
                        if(!bad)for(int k=0;k<3;++k)if(first[k]<0&&r>=levels[k])first[k]=counter;
                    }
                    if(counter%d==0)cout<<" "<<m.a<<" "<<m.b;
                };
                Vec boundary;
                if(arm==2){
                    for(int j=0;j<N;++j){
                        apply(j);
                        if((int64_t(j+1)*4)/N>(int64_t(j)*4)/N){boundary.push_back(m.a);boundary.push_back(m.b);}
                    }
                }else{
                    int seq[]={0,2,1,3};
                    if(arm==1)swap(seq[1],seq[2]);
                    for(int a:seq){
                        for(int id:bins[a])apply(id);
                        boundary.push_back(m.a);boundary.push_back(m.b);
                    }
                }
                if(counter!=N||boundary.size()!=8)return 4;
                for(auto z:boundary)cout<<" "<<z;
                cout<<" "<<bad;
                for(auto t:first)cout<<" "<<t;
                if(raw)for(auto u:row)cout<<" "<<(bad?0.:u);
            }
            cout<<" "<<chrono::duration<double>(Clock::now()-tick).count()<<"\n"<<flush;
        }
    }
    return 0;
}
