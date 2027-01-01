// Shared smooth activation. Both neurons take gradients at the same old residual.
#include <iostream>
#include <iomanip>
#include <random>
#include <algorithm>
#include <cmath>
#include <vector>
using namespace std;
using Vec=vector<double>;
const double r2=sqrt(2.);
struct Shape {
    double a,b,w,c;
    pair<double,double> eval(double z)const{
        double x=r2*z,x2=x*x,t=exp(-.5*w*w*x2);
        double u=x*(a+b*x2),du=a+3*b*x2;
        return {(1+c*(x+u*t))/r2,c*(1+(du-w*w*x*u)*t)};
    }
};
double dot(const Vec& x,const Vec& y){
    double p=0.;
    for(size_t j=0;j<x.size();j++)p+=x[j]*y[j];
    return p;
}
struct Pair {
    double a,b;
    Vec u,v;
    bool failed=false;
    explicit Pair(int d):a(1./r2),b(1./r2),u(d),v(d){}
    void update(const Shape& f,const Vec& x,double Y,double step){
        if(failed)return;
        auto s=f.eval(dot(u,x)),t=f.eval(dot(v,x));
        double e=step*(Y-a*s.first-b*t.first);
        double gu=a*e*s.second,gv=b*e*t.second;
        a+=e*s.first;
        b+=e*t.first;
        for(size_t j=0;j<u.size();j++){
            u[j]+=gu*x[j];
            v[j]+=gv*x[j];
        }
        // Small finite guard only for reporting. An invalid step is an experimental failure.
        if(!(abs(a)+abs(b)+abs(u[0])+abs(v[0])<50.))failed=true;
    }
    Vec record(){
        Vec w(u.size()),s(u.size());
        for(size_t i=0;i<u.size();i++){w[i]=(u[i]-v[i])/r2;s[i]=(u[i]+v[i])/r2;}
        double r=sqrt(dot(w,w)),n=dot(s,s),A=(a+b)/r2-1.,B=(a-b)/r2;
        if(!(r>1.e-8&&r<20.&&n<400.&&abs(A)+abs(B)<20.))failed=true;
        if(failed)return Vec{1.,0.,0.,0.,0.};
        return Vec{0.,r,w[0]/r,sqrt(n+A*A+B*B),A*A};
    }
    void save(){
        if(failed){for(size_t i=0;i<2*u.size()+2;i++)cout<<" 0";return;}
        cout<<" "<<a<<" "<<b;for(double x:u)cout<<" "<<x;for(double x:v)cout<<" "<<x;
    }
};
int main(){
    cout<<setprecision(17);
    int mode;
    while(cin>>mode){
        Shape f;cin>>f.a>>f.b>>f.w>>f.c;
        if(mode==-1){
            double x;cin>>x;auto y=f.eval(x);cout<<y.first<<" "<<y.second<<"\n";continue;
        }
        if(mode==-2){
            int d;double y,h;
            cin>>d>>y>>h;Pair m(d);cin>>m.a>>m.b;
            Vec x(d);for(auto v:{&m.u,&m.v,&x})for(double& j:*v)cin>>j;
            m.update(f,x,y,h);m.save();cout<<"\n";continue;
        }
        int d,n,t,checks;
        uint64_t seed;
        double eta,m0,theta,amp;
        cin>>d>>n>>seed>>eta>>m0>>theta>>amp>>t>>checks;
        if(!cin||mode!=1||d<3||t<checks||n<=0)return 2;
        for(int i=0;i<n;i++){
            mt19937_64 engine(seed+i);
            normal_distribution<double> normal;
            uniform_real_distribution<double> U;
            Vec x(d);x[0]=0.;
            for(int j=1;j<d;j++)x[j]=normal(engine);
            double scale=sqrt((1.-m0*m0)/dot(x,x));
            Pair one(d);
            for(int j=0;j<d;j++){
                one.u[j]=(j?scale*x[j]:m0)/r2;
                one.v[j]=-one.u[j];
            }
            vector<Pair> group(3,one);
            vector<Vec> history(3);
            int index=0;
            double Ysum=0.,Ysq=0.,base=0.;
            for(int h=1;h<=t;h++){
                // Draw a Gaussian teacher input, an opposite-bin draw, and an independent control.
                // Unused coordinates, latent input sign, and label agree exactly in each triple.
                double z=normal(engine),v,u;
                bool outside=abs(z)>theta;
                do{v=normal(engine);}while((abs(v)>theta)==outside);
                u=normal(engine);
                double Z[]={z,copysign(abs(v),z),copysign(abs(u),z)};
                double Y=1.+(U(engine)<.5?1.:-1.)*sqrt(1.+(outside?-amp:amp));
                Ysum+=Y;Ysq+=Y*Y;base+=(Y-1.)*(Y-1.);
                for(int j=1;j<d;j++)x[j]=normal(engine);
                for(int j=0;j<3;j++){
                    x[0]=Z[j];group[j].update(f,x,Y,eta);
                }
                if(h==int((int64_t(index+1)*t)/checks)){
                    for(int j=0;j<3;j++){
                        auto val=group[j].record();
                        history[j].insert(history[j].end(),val.begin(),val.end());
                    }
                    index++;
                }
            }
            if(index!=checks)return 3;
            for(int j=0;j<3;j++){
                cout<<i<<" "<<j<<" "<<Ysum/t<<" "<<Ysq/t<<" "<<base/t;
                for(auto z:history[j])cout<<" "<<z;
                group[j].save();cout<<"\n";
            }
        }
        cout.flush();
    }
    return 0;
}
