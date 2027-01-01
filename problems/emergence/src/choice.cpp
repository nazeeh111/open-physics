// Real source regressions followed by transfer on fresh pairs of views.
// The source trajectories never inspect the target identity, targets or pilot summaries.
#include <array>
#include <vector>
#include <cmath>
#include <iomanip>
#include <iostream>
#include <algorithm>
#include <random>
#include <chrono>
using namespace std;
using Vec=vector<double>;
using Clock=chrono::steady_clock;
double dot(const Vec& a,const Vec& b){
    double v=0.;for(size_t i=0;i<a.size();++i)v+=a[i]*b[i];return v;
}
void unit(Vec& a){
    double n=sqrt(dot(a,a));
    if(!(n>1.e-20&&n<1.e8))throw 7;
    for(auto& x:a)x/=n;
}
double radial(const Vec& w,const Vec& theta){
    double z=dot(w,w);if(z<=0.)return 0.;
    return dot(w,theta)/sqrt(z);
}
int link(const Vec& cuts,double z){
    return ((cuts.end()-upper_bound(cuts.begin(),cuts.end(),z))%2)?-1:1;
}
void update(Vec& w,const Vec& x,double g,double eta,int kind){
    double p=dot(w,x);
    double u=tanh(p),r=eta*(kind?(tanh(g)-u)*(1.-u*u):g-p);
    for(size_t j=0;j<w.size();++j)w[j]+=r*x[j];
    if(kind)unit(w);
}
struct Outcome{
    Vec w,grid,init;
    int hit[3]={-1,-1,-1};
    double seconds=0.;
    int valid=0,test=0;
};
int main(){
    cout<<setprecision(17);
    int mode;
    while(cin>>mode){
        if(mode==-1){
            int d,k;double y,eta;cin>>d>>k>>y>>eta;Vec w(d),x(d);
            for(auto& v:w)cin>>v;for(auto& v:x)cin>>v;
            update(w,x,y,eta,k);for(auto v:w)cout<<v<<" ";cout<<"\n";continue;
        }
        if(mode==-2){
            int k;cin>>k;Vec u(k);for(auto& v:u)cin>>v;
            double x;cin>>x;cout<<link(u,x)<<"\n";continue;
        }
        int d,k,n,start,valid,tests,budgets[2],points;uint64_t trainseed,testseed;
        double eta[2],lambda,thresholds[3];
        cin>>d>>k>>n>>start>>trainseed>>testseed>>valid>>tests>>budgets[0]>>budgets[1]>>points>>eta[0]>>eta[1]>>lambda;
        if(!cin||d<3||k<2||n<1||mode!=1||valid<1||tests<1||budgets[0]%d||budgets[1]%d||min(budgets[0],budgets[1])<points||points<1)return 1;
        Vec cuts(k);for(auto& v:cuts)cin>>v;
        for(auto& v:thresholds)cin>>v;
        for(int l=0;l<n;++l){
            int J;cin>>J;
            array<Vec,2> teacher;
            for(Vec& a:teacher){a.resize(d);for(auto& v:a)cin>>v;}
            if(!cin||J<0||J>1)return 2;
            array<array<Outcome,2>,2> m;Vec x(d);
            int id=start+l;
            for(int j=0;j<2;++j){
                mt19937_64 rn(trainseed+2*id+j);
                normal_distribution<double> norm;
                for(int u=0;u<2;++u){
                    auto& a=m[j][u];a.w.resize(d);
                    if(u){for(auto& v:a.w)v=norm(rn);unit(a.w);}
                    a.init=a.w;
                }
                // Reconstruct a single source stream twice to time each learner separately.
                for(int u=0;u<2;++u){
                    mt19937_64 seq(trainseed+100000000+2*id+j);
                    normal_distribution<double> normal;
                    auto& a=m[j][u];
                    a.grid.push_back(radial(a.w,teacher[j]));
                    int steps=budgets[u];
                    for(int h=0;h<3;++h)if((k%2?a.grid[0]:abs(a.grid[0]))>=thresholds[h])a.hit[h]=0;
                    auto tick=Clock::now();
                    for(int i=1;i<=steps;++i){
                        for(auto& v:x)v=normal(seq);
                        double Z=dot(teacher[j],x);
                        update(a.w,x,Z,eta[u],u);
                        double s=radial(a.w,teacher[j]);
                        if(!(abs(s)<=1.00000001))return 3;
                        if((int64_t(i)*points)/steps>(int64_t(i-1)*points)/steps)a.grid.push_back(s);
                        double mag=k%2?s:abs(s);
                        for(int h=0;h<3;++h)
                            if(a.hit[h]<0 && mag>=thresholds[h])a.hit[h]=i;
                    }
                    a.seconds=chrono::duration<double>(Clock::now()-tick).count();
                    if(int(a.grid.size())!=points+1)return 4;
                }
            }
            auto begin=Clock::now();
            mt19937_64 gen(testseed+id);normal_distribution<double> normal;
            double norms[2][2];
            for(int j=0;j<2;++j)for(int u=0;u<2;++u)norms[j][u]=sqrt(dot(m[j][u].w,m[j][u].w));
            for(int i=0;i<valid+tests;++i){
                int y=1,preds[2][2];
                for(int j=0;j<2;++j){
                    for(auto& v:x)v=normal(gen);
                    if(j==J)y=link(cuts,dot(teacher[j],x));
                    for(int u=0;u<2;++u)preds[j][u]=link(cuts,dot(m[j][u].w,x)/norms[j][u]);
                }
                if(generate_canonical<double,53>(gen)>.5+.5*lambda)y=-y;
                for(int j=0;j<2;++j)for(int u=0;u<2;++u)if(preds[j][u]==y){
                    if(i<valid)++m[j][u].valid;
                    else ++m[j][u].test;
                }
            }
            cout<<id<<" "<<J<<" "<<chrono::duration<double>(Clock::now()-begin).count();
            for(int j=0;j<2;++j)for(int u=0;u<2;++u){
                auto& a=m[j][u];
                cout<<" "<<a.seconds<<" "<<a.valid<<" "<<a.test;
                for(int h:a.hit)cout<<" "<<h;
                for(double z:a.grid)cout<<" "<<z;
                for(double z:a.init)cout<<" "<<z;
                for(double z:a.w)cout<<" "<<z;
            }
            cout<<"\n"<<flush;
        }
    }
}
