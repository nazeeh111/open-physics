// Every arm sees the same fresh, unordered data. Only the vector estimator
// (arm four) changes the learning rule. No angle data enter any intervention.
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
    double a,b;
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
    void save()const{
        if(bad){for(size_t j=0;j<2*u.size()+2;++j)cout<<" 0";return;}
        cout<<" "<<a<<" "<<b;for(double v:u)cout<<" "<<v;for(double v:w)cout<<" "<<v;
    }
};
#include <array>
#include <chrono>
#include <numeric>
using Clock=chrono::steady_clock;

vector<int> cycle(const Vec& w,const vector<Ex>& data,int direction){
    int B=int(data.size());
    array<vector<int>,8> groups;
    for(int i=0;i<B;++i){
        int bit=data[i].bit;
        int sign=data[i].eps*(dot(w,data[i].x)>=0.?1:-1);
        if(i>=B/2)sign=-sign;
        if(bit==1)sign*=direction;
        groups[(i<B/2?0:4)+bit+(sign<0?2:0)].push_back(i);
    }
    vector<int> order;order.reserve(B);
    for(auto& g:groups)order.insert(order.end(),g.begin(),g.end());
    return order;
}

void buffered(Full& model,const vector<Ex>& data,int direction,double eta){
    if(model.bad)return;
    vector<int> ids=cycle(model.w,data,direction);
    for(int id:ids){
        const Ex& s=data[id];model.learn(s,eta,dot(model.w,s.x));
        if(model.bad)break;
    }
}
void pairwise(Full& model,const vector<Ex>& data,double eta){
    for(size_t i=0;i<data.size()&&!model.bad;i+=2){
        const Ex& x=data[i];const Ex& y=data[i+1];
        double p=dot(model.w,x.x),q=dot(model.w,y.x);
        if(policy(x,y,p,q)<0){model.learn(y,eta,q);model.learn(x,eta,dot(model.w,x.x));}
        else{model.learn(x,eta,p);model.learn(y,eta,dot(model.w,y.x));}
    }
}
void natural(Full& model,const vector<Ex>& data,double eta){
    for(auto& s:data){
        if(model.bad)break;
        model.learn(s,eta,dot(model.w,s.x));
    }
}
void rank_one(Vec& w,const vector<Ex>& data,double eta,double p1){
    for(auto& e:data){
        double l=eta*(e.bit-p1)*dot(w,e.x);
        for(size_t j=0;j<w.size();++j)w[j]+=l*e.x[j];
        double z=1./sqrt(dot(w,w));for(double& v:w)v*=z;
    }
}
void probe(const Full& m){
    double R=dot(m.w,m.w),H=dot(m.u,m.u),B=m.a*m.a*H+2*m.a*m.b*dot(m.u,m.w)+m.b*m.b*R;
    if(m.bad||!(R>1.e-180&&H+R+B<1.e8)){cout<<" 1 0 0 0 0 0 0";return;}
    cout<<" 0 "<<m.w[0]/sqrt(R)<<" "<<R<<" "<<H<<" "<<(1.+(m.a-1.)*(m.a-1.)+B)
        <<" "<<((m.a*m.u[0]+m.b*m.w[0])/sqrt(max(B,1.e-300)))<<" "<<m.a;
}
int main(){
    cout<<setprecision(17);
    int mode;
    while(cin>>mode){
        Code code;code.read();
        if(mode==-1){
            int d,B,sgn;double eta;
            cin>>d>>B>>sgn>>eta;Full model(d);model.read();
            vector<Ex> data(B,Ex(d));
            for(auto& e:data){
                for(double& x:e.x)cin>>x;
                cin>>e.y;auto v=code.decode(e.y);e.bit=v.first;e.eps=v.second;
            }
            auto ids=cycle(model.w,data,sgn);
            for(int i:ids)cout<<i<<" ";
            cout<<"0";buffered(model,data,sgn,eta);model.save();cout<<"\n";continue;
        }
        int d,start,n,B,t;
        unsigned long long seed;
        double eta,jump,p1;
        cin>>d>>start>>n>>B>>t>>seed>>eta>>jump>>p1;
        if(mode!=1||!cin||d<3||B<4||B%2||n<1||t<1)return 2;
        for(int j=0;j<n;++j){
            mt19937_64 gen(seed+start+j);
            normal_distribution<double> gauss;
            Full init(d);init.read();if(!cin)return 3;
            vector<Full> arms(4,init);Vec est=init.w;
            vector<Ex> data(B,Ex(d));Vec times(6);
            cout<<start+j;
            for(int i=0;i<t;++i){
                auto tic=Clock::now();
                for(auto& e:data)e.draw(gen,gauss,code);
                times[5]+=chrono::duration<double>(Clock::now()-tic).count();
                for(int k=0;k<5;++k){
                    int a=(i+j+start+k)%5;
                    tic=Clock::now();
                    switch(a){
                        case 0:buffered(arms[0],data,1,eta);break;
                        case 1:pairwise(arms[1],data,eta);break;
                        case 2:natural(arms[2],data,eta);break;
                        case 3:buffered(arms[3],data,-1,eta);break;
                        case 4:rank_one(est,data,jump,p1);break;
                    }
                    times[a]+=chrono::duration<double>(Clock::now()-tic).count();
                }
                for(auto& u:arms)probe(u);
                cout<<" "<<est[0];
            }
            for(auto& v:arms)v.save();
            for(double z:est)cout<<" "<<z;
            for(double z:times)cout<<" "<<z;
            cout<<"\n"<<flush;
        }
    }
    return 0;
}
