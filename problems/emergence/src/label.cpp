// A trainable linear readout and a trainable nonlinear readout on the same unit row.
// One simultaneous gradient on every example, with row normalization after the step.
#include <cmath>
#include <cstdint>
#include <random>
#include <vector>
#include <array>
#include <iostream>
#include <iomanip>
#include <chrono>
#include <numeric>
using namespace std;
using Clock=chrono::steady_clock;
using Vec=vector<double>;

struct Link {
    double decay;Vec coef;
    void read(){
        int k;cin>>decay>>k;coef.resize(k);
        for(double& v:coef)cin>>v;
    }
    pair<double,double> operator()(double z)const{
        double z2=z*z,scale=exp(-decay*z2/2.);
        double a=coef.back(),b=0.;
        for(int i=int(coef.size())-2;i>=0;--i){b=a+z2*b;a=coef[i]+z2*a;}
        return {z*scale*a,scale*((1.-decay*z2)*a+2.*z2*b)};
    }
};
double dot(const Vec& u,const Vec& v){
    double g=0.;for(size_t i=0;i<v.size();++i)g+=u[i]*v[i];return g;
}
double norm(Vec& w){
    double s=sqrt(dot(w,w));
    if(s>0.&&isfinite(s))for(double& v:w)v/=s;
    return s;
}
struct Net {
    double a,b;
    Vec w;bool bad=false;
    explicit Net(int d):a(1.),b(0.),w(d){}
    void read(){
        cin>>a>>b;for(double& v:w)cin>>v;
    }
    void step(const Vec& x,double Y,const Link& g,double eta,double scale){
        if(bad)return;
        double s=dot(w,x);
        auto p=g(s);
        double e=eta*(Y-a*s-scale*b*p.first);
        double z=e*(a+scale*b*p.second);
        for(size_t j=0;j<w.size();++j)w[j]+=z*x[j];
        double t=norm(w);
        a+=e*s;
        b+=e*scale*p.first;
        if(!(abs(a)+abs(b)<1.e6&&t>1.e-24&&t<1.e6))bad=true;
    }
    void record(const Vec& theta,double scale)const{
        if(bad){cout<<" 1 0 0 0";return;}
        cout<<" 0 "<<dot(theta,w)<<" "<<a<<" "<<scale*b;
    }
    void save()const{
        if(bad){for(size_t i=0;i<2+w.size();++i)cout<<" 0";return;}
        cout<<" "<<a<<" "<<b;for(double z:w)cout<<" "<<z;
    }
};
// Stable partition using only the magnitude of the observed label.
bool first_high(double y,double cut){return abs(y)>cut;}
vector<int> ordering(const Vec& y,double cut,int t0,int arm){
    vector<int> ids;ids.reserve(y.size());
    if(arm==2){
        ids.resize(y.size());iota(ids.begin(),ids.end(),0);return ids;
    }
    for(int part=0;part<2;++part)
        for(int i=0;i<t0;++i)
            if(first_high(y[i],cut)==(part!=arm))ids.push_back(i);
    for(int i=t0;i<int(y.size());++i)ids.push_back(i);
    return ids;
}
int main(){
    cout<<setprecision(17);
    int mode;
    while(cin>>mode){
        Link g;g.read();
        if(mode==-4){
            int d,length;unsigned long long seed;
            cin>>d>>length>>seed;
            mt19937_64 engine(seed);normal_distribution<double> normal;
            for(int j=0;j<length;++j){
                for(int i=0;i<d;++i)cout<<normal(engine)<<" ";
                cout<<"\\n";
            }
            continue;
        }
        if(mode==-1){
            double z;cin>>z;auto v=g(z);cout<<v.first<<" "<<v.second<<"\n";continue;
        }
        if(mode==-2){
            int d;double y,h,l;cin>>d>>y>>h>>l;Net m(d);m.read();
            Vec x(d);for(double& t:x)cin>>t;
            m.step(x,y,g,h,l);m.save();cout<<"\n";continue;
        }
        if(mode==-3){
            int n,t;double cut;cin>>n>>t>>cut;
            Vec y(n);for(double& a:y)cin>>a;
            for(int arm=0;arm<3;++arm){
                for(int i:ordering(y,cut,t,arm))cout<<i<<" ";
                cout<<"\n";
            }
            continue;
        }
        int d,start,n,T,budget,points;double cut,eta,scale;uint64_t seed;
        cin>>d>>start>>n>>T>>budget>>points>>seed>>cut>>eta>>scale;
        if(!cin||mode!=1||budget>T||T>=1000000000||points>T||n<1||d<3)return 2;
        vector<int> grid(points);for(int& q:grid)cin>>q;
        for(int j=0;j<n;++j){
            Net init(d);Vec theta(d),x(d),y(T);
            for(double& z:theta)cin>>z;init.read();
            // The first pass trains the original-order arm and the first group of
            // each sorted arm. Regenerate the same prefix once to apply the
            // complementary groups, then continue on the shared fresh suffix.
            vector<Net> arm(3,init);
            vector<Vec> path(3);
            vector<int> steps(3),idx(3);
            auto update=[&](int r,double label){
                arm[r].step(x,label,g,eta,scale);
                if(++steps[r]==grid[idx[r]]){
                    ++idx[r];auto& v=arm[r];auto& z=path[r];
                    if(v.bad)z.insert(z.end(),{1.,0.,0.,0.});
                    else z.insert(z.end(),{0.,dot(v.w,theta),v.a,v.b*scale});
                }
            };
            int low=0,directIndex=0;
            Vec direct(d),dm;
            auto tick=Clock::now();
            double sum=0.,sum2=0.;
            for(int pass=0;pass<2;pass++){
                mt19937_64 rng(seed+start+j);normal_distribution<double> normal;
                for(int i=0;i<(pass?T:budget);++i){
                    for(double& z:x)z=normal(rng);
                    double label=g(dot(theta,x)).first;
                    if(i<budget){
                        int high=first_high(label,cut);
                        if(!pass){
                            low+=!high;y[i]=label;
                            update(2,label);
                        }else if(y[i]!=label)return 4;
                        update(high^pass,label);
                    }else{
                        for(int r=0;r<3;r++)update(r,label);
                    }
                    if(pass){
                        double z=label*(first_high(label,cut)?1.:-1.);
                        for(int k=0;k<d;++k)direct[k]+=z*x[k];
                        if(i+1==grid[directIndex]){
                            ++directIndex;
                            dm.push_back(dot(direct,theta)/sqrt(dot(direct,direct)));
                        }
                        sum+=label;sum2+=label*label;
                    }
                }
            }
            cout<<j+start<<" "<<low<<" "<<sum<<" "<<sum2;
            for(int r=0;r<3;r++){
                if(idx[r]!=points||steps[r]!=T)return 5;
                for(double z:path[r])cout<<" "<<z;
                arm[r].save();
            }
            if(directIndex!=points)return 6;
            for(double z:dm)cout<<" "<<z;
            for(double z:direct)cout<<" "<<z;
            cout<<" "<<chrono::duration<double>(Clock::now()-tick).count();
            cout<<"\n"<<flush;
        }
    }
    return 0;
}
