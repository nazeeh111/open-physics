// Identical unordered pairs and labels for all arms. Ordering reads only the two
// hidden response differences and the observed labels. No latent inputs in policy.
#include <iostream>
#include <iomanip>
#include <random>
#include <vector>
#include <algorithm>
#include <cmath>
using namespace std;
using Vec=vector<double>;
int parity(int v){int r=0;while(v){r^=v&1;v>>=1;}return r;}
double dot(const Vec& a,const Vec& b){
    double u=0.;for(size_t j=0;j<a.size();++j)u+=a[j]*b[j];return u;
}
struct Code {
    int count;double scale,span;
    void read(){cin>>count>>scale>>span;}
    pair<int,int> decode(double y)const{
        int v=int(lround(((abs(y-1.)*scale-1.)/span+1.)*.5*(count-1)));
        if(v<0||v>=count)throw 1;
        return {parity(v),y<1.?-1:1};
    }
    double y(int v,int sign)const{
        return 1.+sign*(1.+span*(2.*v/(count-1)-1.))/scale;
    }
};
struct Ex {
    Vec x;
    double y=0.;
    int bit=0,eps=0;
    explicit Ex(int d):x(d){}
    void draw(mt19937_64& gen,normal_distribution<double>& gauss,const Code& c){
        for(double& v:x)v=gauss(gen);
        int k=int(gen()%(c.count/2));
        int s=(gen()&1)?1:-1;
        int j=2*k+(parity(k)^(abs(x[0])>1.));
        y=c.y(j,s);
        auto v=c.decode(y);bit=v.first;eps=v.second;
        if(bit!=(abs(x[0])>1.)||eps!=s)throw 2;
    }
};
int policy(const Ex& x,const Ex& y,double p,double q){
    return x.eps*y.eps*(p>=0?1:-1)*(q>=0?1:-1)*(y.bit-x.bit);
}
struct Full {
    Vec u,w;
    double a,b,stat=0.;
    int swaps=0;
    bool bad=false;
    explicit Full(int d):u(d),w(d){}
    void read(){
        cin>>a>>b;
        for(Vec* v:{&u,&w})for(double& z:*v)cin>>z;
    }
    void learn(const Ex& x,double step,double p){
        double longU=dot(u,x.x);
        double L=step*(x.y-a*(1.+longU)-b*p);
        // b and p still refer to the old state. Compute all parameter increments there.
        for(size_t j=0;j<u.size();++j){
            u[j]+=L*a*x.x[j]; w[j]+=L*b*x.x[j];
        }
        a+=L*(1.+longU);b+=L*p;
        if(!(abs(a)+abs(b)+abs(w[0])+abs(u[0])<1.e5))bad=true;
    }
    int observe_learn(const Ex& x,const Ex& y,double eta,int bias){
        if(bad)return 0;
        double p=dot(w,x.x),q=dot(w,y.x),R=dot(w,w);
        if(!(R>1.e-180&&R<1.e8)){bad=true;return 0;}
        stat+=x.bit*(p*p/R-1.)+y.bit*(q*q/R-1.);
        int h=policy(x,y,p,q);
        if(bias*h<0){swaps++;learn(y,eta,q);learn(x,eta,dot(w,x.x));}
        else{learn(x,eta,p);learn(y,eta,dot(w,y.x));}
        return h;
    }
    void checkpoint(){
        double R=dot(w,w),H=dot(u,u);
        if(!(R>1.e-180&&H+R<1.e8&&isfinite(stat))){bad=true;}
        if(bad){cout<<" 1 0 0 0 0 0 0 0 0";return;}
        double B=a*a*H+2*a*b*dot(w,u)+b*b*R;
        cout<<" 0 "<<w[0]/sqrt(R)<<" "<<R<<" "<<H<<" "<<a<<" "<<(1.+(a-1.)*(a-1.)+B)
            <<" "<<((a*u[0]+b*w[0])/sqrt(max(B,1.e-300)))<<" "<<stat<<" "<<swaps;
        stat=0.;swaps=0;
    }
    void save()const{
        if(bad){for(size_t j=0;j<2*u.size()+2;++j)cout<<" 0";return;}
        cout<<" "<<a<<" "<<b;for(double v:u)cout<<" "<<v;for(double v:w)cout<<" "<<v;
    }
};
int main(){
    cout<<setprecision(17);
    int mode;
    while(cin>>mode){
        Code code;code.read();
        if(mode==-1){
            double y;cin>>y;auto r=code.decode(y);cout<<r.first<<" "<<r.second<<"\n";continue;
        }
        if(mode==-2){
            int d,bias;double h;cin>>d>>bias>>h;Full u(d);u.read();
            Ex x(d),y(d);
            for(Ex* e:{&x,&y}){
                for(double& v:e->x)cin>>v;
                cin>>e->y;auto g=code.decode(e->y);e->bit=g.first;e->eps=g.second;
            }
            cout<<u.observe_learn(x,y,h,bias);u.checkpoint();u.save();cout<<"\n";continue;
        }
        int d,start,n,checks;
        unsigned long long seed;double h;
        cin>>d>>seed>>start>>n>>checks>>h;
        if(!cin||d<3||d%2||n<1||checks<1||mode!=1)return 1;
        for(int j=0;j<n;++j){
            mt19937_64 rng(seed+start+j);
            normal_distribution<double> gauss;
            Full base(d);base.read();if(!cin)return 2;
            Ex x(d),y(d);vector<Full> rows(3,base);int bias[]={1,0,-1};
            cout<<start+j;
            for(int t=0;t<checks;++t){
                for(int i=0;i<d*d/2;++i){
                    x.draw(rng,gauss,code);y.draw(rng,gauss,code);
                    for(int k=0;k<3;++k)rows[k].observe_learn(x,y,h,bias[k]);
                }
                for(auto& r:rows)r.checkpoint();
            }
            for(auto& r:rows)r.save();
            cout<<"\n"<<flush;
        }
    }
}
