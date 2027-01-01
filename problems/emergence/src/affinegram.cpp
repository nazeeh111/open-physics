// Exact Gaussian transition for the Gram statistics of the affine SGD iterate.
// Does not use the drift approximation or a diffusion for updating the network.
#include <algorithm>
#include <cmath>
#include <iostream>
#include <iomanip>
#include <random>
#include <vector>
using namespace std;
struct Gram {
    double a,h,q,x,t,m,R;
    bool dead=false;
    void read(){cin>>a>>h>>q>>x>>t>>m>>R;}
    void print()const{
        if(dead){cout<<" 1 0 0 0 0 0 0 0";return;}
        cout<<" 0 "<<a<<" "<<h<<" "<<q<<" "<<x<<" "<<t<<" "<<m<<" "<<R;
    }
    void update(double z,double p,double u,double l2,double rate,double y){
        double f=rate*(y-a*(1.+u)-R*q*p);
        double w=f*q,b=f*a;
        double J2=1.+2.*w*p+w*w*l2;
        double inv=1./sqrt(J2);
        a+=f*(1.+u);
        h+=2.*b*u+b*b*l2;
        x=(x+b*p+w*u+b*w*l2)*inv;
        t+=b*z;
        m=(m+w*z)*inv;
        q=(q+f*p)*inv;
        R*=J2;
        if(!(h>=0.&&h+R+abs(q)+abs(a)<1.e8&&R>1.e-180&&abs(m)<=1.00000000001))dead=true;
    }
    // Given Z, sample P and U from their conditional Gaussian, then the unused squared norm.
    void project(double z,double n1,double n2,double &p,double &u){
        double s2=1.-m*m;
        if(!(s2>1.e-16)){dead=true;return;}
        double s=sqrt(s2),e=(x-m*t)/s;
        double res=h-t*t-e*e;
        if(!(res>=-2.e-9*(1.+h))){dead=true;return;}
        p=m*z+s*n1;
        u=t*z+e*n1+sqrt(max(res,0.))*n2;
    }
};
struct Link {
    double a,w,sd;
    vector<double> poly;
    void read(){
        int n;
        cin>>a>>w>>sd>>n;
        poly.resize(n);
        for(double& x:poly)cin>>x;
    }
    double operator()(double z) const {
        double h=z*z,p=0.;
        for(int j=int(poly.size())-1;j>=0;--j)p=p*h+poly[j];
        return 1.+(exp(-a*h)*sin(w*z)-z*p)/sd;
    }
};
int main(){
    cout<<setprecision(17);
    int mode;
    while(cin>>mode){
        if(mode==-1){
            Gram v;v.read();
            double z,n1,n2,l,rate,y,p=0.,u=0.;
            cin>>z>>n1>>n2>>l>>rate>>y;
            v.project(z,n1,n2,p,u);
            v.update(z,p,u,z*z+n1*n1+n2*n2+l,rate,y);
            cout<<p<<" "<<u;v.print();cout<<"\n";continue;
        }
        int d,n,start,H;
        unsigned long long seed;
        double rate;
        cin>>d>>n>>start>>H>>seed>>rate;
        Link link;link.read();
        if(!cin||mode!=1||d<5||n<1||H<1)return 1;
        for(int i=0;i<n;++i){
            Gram v;v.read();
            if(!cin)return 2;
            mt19937_64 rng(seed+start+i);
            normal_distribution<double> normal;
            chi_squared_distribution<double> radius(d-3);
            cout<<start+i;
            for(int j=0;j<H;++j){
                for(int k=0;k<d*d&&!v.dead;++k){
                    double z=normal(rng),n1=normal(rng),n2=normal(rng),p=0.,u=0.;
                    v.project(z,n1,n2,p,u);
                    if(v.dead)break;
                    v.update(z,p,u,z*z+n1*n1+n2*n2+radius(rng),rate,link(z));
                }
                v.print();
            }
            cout<<"\n"<<flush;
        }
    }
}
