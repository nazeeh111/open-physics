// A single even neuron. Full-vector and exact scalar transition use the same
// labels in a buffer. Projection variables never enter the label-based sort.
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>
using namespace std;
using Vec=vector<double>;
using Ids=vector<int>;
using Clock=chrono::steady_clock;
struct Link{
    double a,p,b,q;
    void read(){cin>>a>>p>>b>>q;}
    pair<double,double> value(double x)const{
        double s=x*x,F=exp(-.5*a*s),r=p+s*(b+s*q);
        return {F*r,F*x*(2.*b+4.*q*s-a*r)};
    }
};
double dot(const Vec& w,const double *x){
    double z=0.;for(int i=0;i<int(w.size());i++)z+=w[i]*x[i];return z;
}
void update(Vec& w,const double *x,double y,double eta,const Link& f){
    auto z=f.value(dot(w,x));
    double h=eta*(y-z.first)*z.second;
    for(int j=0;j<int(w.size());j++)w[j]+=x[j]*h;
    double t=1./sqrt(dot(w,w.data()));
    for(double& u:w)u*=t;
}
double scalar(double m,double z,double u,double v,double y,double eta,const Link& f){
    double s=sqrt(max(0.,1.-m*m));
    auto a=f.value(m*z+s*u);
    double h=eta*(y-a.first)*a.second,g=m+h*z,e=s+h*u;
    return g/sqrt(g*g+e*e+h*h*v);
}
struct Order{
    vector<pair<double,double>> ranges;
    double simple;
    void read(){int m;cin>>simple>>m;ranges.resize(m);for(auto& r:ranges)cin>>r.first>>r.second;}
    bool positive(double y)const{
        for(auto& v:ranges)if(y>=v.first&&y<=v.second)return true;
        return false;
    }
    Ids arrange(const Vec& y,int arm)const{
        Ids v;v.reserve(y.size());
        if(arm==2){
            v.resize(y.size());iota(v.begin(),v.end(),0);return v;
        }
        for(int pass=0;pass<2;pass++){
            for(int j=0;j<int(y.size());j++){
                bool active=arm==3?(abs(y[j])<=simple):positive(y[j]);
                if(active==bool(pass^(arm==1)))v.push_back(j);
            }
        }
        return v;
    }
};
int main(){
    cout<<setprecision(17);
    int mode;
    while(cin>>mode){
        Link f;f.read();
        if(mode==-1){
            double m,z,u,v,y,h;cin>>m>>z>>u>>v>>y>>h;
            Vec w={m,sqrt(max(0.,1.-m*m)),0.},x={z,u,sqrt(v)};
            update(w,x.data(),y,h,f);
            cout<<scalar(m,z,u,v,y,h,f)<<" "<<w[0]<<"\n";continue;
        }
        if(mode==-2){
            Order r;r.read();int t;cin>>t;
            Vec y(t);for(double& v:y)cin>>v;
            for(int j=0;j<4;j++){
                auto a=r.arrange(y,j);
                for(int k:a)cout<<k<<" ";cout<<"\n";
            }
            continue;
        }
        if(mode==-3){
            int d;double y,eta;cin>>d>>y>>eta;
            Vec w(d),x(d);
            for(auto&v:w)cin>>v;for(auto&v:x)cin>>v;
            update(w,x.data(),y,eta,f);
            for(auto v:w)cout<<v<<" ";cout<<"\n";continue;
        }
        Order r;r.read();
        int raw,d,T,block,start,reps;uint64_t seed;double eta;Vec thresholds(4);
        cin>>raw>>d>>T>>block>>start>>reps>>seed>>eta;
        for(double& v:thresholds)cin>>v;
        if(!cin||mode!=1||d<4||T<2||block<1||T%block||reps<1||size_t(T)*(raw?d:3)>50000000ULL)return 1;
        for(int i=0;i<reps;++i){
            Vec initial(d);for(double& a:initial)cin>>a;
            if(!cin)return 2;
            mt19937_64 eng(seed+start+i);
            normal_distribution<double> normal;
            chi_squared_distribution<double> sq(d-2);
            auto before=Clock::now();
            int dim=raw?d:3;Vec x(size_t(T)*dim),labels(T);
            int count=0,base=0;
            for(int j=0;j<T;++j){
                double* v=&x[size_t(j)*dim];
                if(raw)for(int h=0;h<d;h++)v[h]=normal(eng);
                else{v[0]=normal(eng);v[1]=normal(eng);v[2]=sq(eng);}
                labels[j]=f.value(v[0]).first;
                count+=r.positive(labels[j]);base+=abs(labels[j])<=r.simple;
            }
            cout<<start+i<<" "<<count<<" "<<base;
            for(int j=0;j<4;++j){
                auto ids=r.arrange(labels,j);
                if(int(ids.size())!=T)return 3;
                double m=initial[0],sw=m;
                int cutoff=j==0?T-count:(j==1?count:(j==3?T-base:T));
                Vec w=initial;array<int,4> hit;
                for(int k=0;k<4;++k)hit[k]=abs(m)>=thresholds[k]?0:-1;
                bool failed=false;
                for(int b=0;b<T;++b){
                    int id=ids[b];double* v=&x[size_t(id)*dim];
                    if(!failed){
                        if(raw){update(w,v,labels[id],eta,f);m=w[0];}
                        else m=scalar(m,v[0],v[1],v[2],labels[id],eta,f);
                        if(!(abs(m)<=1.00000001)){failed=true;m=0.;}
                    }
                    if(!failed)for(int k=0;k<4;++k)if(hit[k]<0&&abs(m)>=thresholds[k])hit[k]=b+1;
                    if(b+1==cutoff)sw=m;
                    if((b+1)%block==0)cout<<" "<<m;
                }
                cout<<" "<<sw<<" "<<failed;
                for(int k:hit)cout<<" "<<k;
                if(raw)for(double z:w)cout<<" "<<(failed?0.:z);
            }
            cout<<" "<<chrono::duration<double>(Clock::now()-before).count()<<"\n"<<flush;
        }
    }
    return 0;
}
