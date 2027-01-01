// Direct full vector SGD in a fixed orthogonal basis of the two neuron indices.
// Readout and both input rows are updated at the same old residual.
#include <algorithm>
#include <cmath>
#include <iostream>
#include <iomanip>
#include <random>
#include <vector>
using namespace std;
using Vec=vector<double>;
struct Link {
    double a,w,sd;
    bool outer;
    Vec poly;
    void read(){
        int n;
        cin>>a>>w>>sd>>outer>>n;
        poly.resize(n);
        for(double& x:poly)cin>>x;
    }
    double y(double z) const{
        double h=z*z,p=0.;
        for(int j=int(poly.size())-1;j>=0;--j)p=p*h+poly[j];
        double raw=outer?z*cos(w*z):sin(w*z);
        return 1.+(exp(-a*h)*raw-z*p)/sd;
    }
};
struct Net {
    double a,b;
    Vec u,w;
    bool failed=false;
    explicit Net(int d):a(0.),b(0.),u(d),w(d){}
    void read(){
        cin>>a>>b;
        for(double& z:u)cin>>z;
        for(double& z:w)cin>>z;
    }
    void step(const Vec& x,double Y,double eta){
        if(failed)return;
        double U=0.,W=0.;
        for(size_t j=0;j<u.size();++j){U+=u[j]*x[j];W+=w[j]*x[j];}
        double dr=eta*(Y-a*(1.+U)-b*W),du=dr*a,dw=dr*b;
        a+=dr*(1.+U);
        b+=dr*W;
        for(size_t j=0;j<u.size();++j){u[j]+=du*x[j];w[j]+=dw*x[j];}
        if(!(abs(a)+abs(b)+abs(u[0])+abs(w[0])<1.e5))failed=true;
    }
    void record(){
        double R=0.,H=0.,B=0.,uw=0.;
        for(size_t j=0;j<u.size();++j){
            double v=a*u[j]+b*w[j];
            H+=u[j]*u[j];R+=w[j]*w[j];B+=v*v;uw+=u[j]*w[j];
        }
        if(!(R>1.e-120&&R+H+B+abs(a)+abs(b)<1.e9))failed=true;
        if(failed){cout<<" 1 0 0 0 0 0 0 0 0";return;}
        double m=w[0]/sqrt(R),q=b/sqrt(R);
        double visible=B>0.?(a*u[0]+b*w[0])/sqrt(B):0.;
        cout<<" 0 "<<m<<" "<<R<<" "<<q<<" "<<H<<" "<<a<<" "<<(1.+B+(a-1.)*(a-1.))<<" "<<visible<<" "<<uw/sqrt(R);
    }
    void save() const{
        if(failed){for(size_t j=0;j<2+u.size()*2;++j)cout<<" 0";return;}
        cout<<" "<<a<<" "<<b;
        for(double z:u)cout<<" "<<z;
        for(double z:w)cout<<" "<<z;
    }
};
int main(){
    cout<<setprecision(17);
    int mode;
    while(cin>>mode){
        if(mode==-1){Link f;f.read();double z;cin>>z;cout<<f.y(z)<<"\n";continue;}
        if(mode==-2){
            int d;double eta,y;cin>>d>>eta>>y;
            Net n(d);n.read();
            Vec x(d);for(double& z:x)cin>>z;
            n.step(x,y,eta);n.save();cout<<"\n";continue;
        }
        int d,nlinks,nets,rep,blocks;
        unsigned long long seed;
        cin>>d>>nlinks>>nets>>rep>>blocks>>seed;
        if(!cin||mode!=1||d<5||nets<1||rep<1||blocks<1)return 1;
        vector<Link> links(nlinks);for(auto& f:links)f.read();
        vector<int> link(nets);Vec eta(nets),ys(nlinks);
        for(int j=0;j<nets;++j)cin>>link[j]>>eta[j];
        for(int i=0;i<rep;++i){
            Net init(d);init.read();
            if(!cin)return 2;
            vector<Net> net(nets,init);
            mt19937_64 eng(seed+i);normal_distribution<double> g;
            Vec x(d);
            cout<<i;
            for(int t=0;t<blocks;++t){
                for(int k=0;k<d*d;++k){
                    for(double& z:x)z=g(eng);
                    for(int j=0;j<nlinks;++j)ys[j]=links[j].y(x[0]);
                    for(int j=0;j<nets;++j)net[j].step(x,ys[link[j]],eta[j]);
                }
                for(auto& nn:net)nn.record();
            }
            for(auto& nn:net)nn.save();
            cout<<"\n"<<flush;
        }
    }
}
