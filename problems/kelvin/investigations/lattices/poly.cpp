// Equal-volume periodic power-diagram screening for cubic lattices.
// Each orbital representative returns (volume, area) and first derivatives
// against every site position (Cartesian) and power weight. One thread.
#include <algorithm>
#include <array>
#include <cmath>
#include <vector>
using namespace std;
namespace {
struct V {
    double x,y,z;
    V operator+(V b)const{return {x+b.x,y+b.y,z+b.z};}
    V operator-(V b)const{return {x-b.x,y-b.y,z-b.z};}
    V operator*(double b)const{return {x*b,y*b,z*b};}
    double dot(V b)const{return x*b.x+y*b.y+z*b.z;}
    V cross(V b)const{return {y*b.z-z*b.y,z*b.x-x*b.z,x*b.y-y*b.x};}
    double sq()const{return dot(*this);}
    double len()const{return sqrt(sq());}
};
struct Corner {V y; int incoming;};
using Face=vector<Corner>;
struct Plane {V n; double h,d; int other;};
constexpr double eps=4e-13;
int poly(int n, const double *x, const double *w, double period, int i, double *out){
    int cols=4*n+1;
    double *vol=out,*area=out+cols;
    fill(out,out+2*cols,0.);
    vector<Plane> planes;
    vector<Face> faces;
    // The site's own periodic copies bound the cell by this cube.
    const double a=period*.5;
    V ax[3]={{1,0,0},{0,1,0},{0,0,1}};
    for(int k=0;k<3;k++)for(int s:{1,-1}){
        V u=ax[k]*s,b=ax[(k+1)%3],c=u.cross(b);
        planes.push_back({u,a,period,i});
        int f=2*((k+1)%3),g=2*((k+2)%3)+(s<0);
        faces.push_back({{(u-b-c)*a,f+1},{(u+b-c)*a,g^1},
                         {(u+b+c)*a,f},{(u-b+c)*a,g}});
    }
    // Omitted images are at least 1.5 periods away. Verify after clipping.
    double cutoff=min(3.,period*1.5), inside=cutoff*.5;
    for(int j=0;j<n;j++){
        if(i==j)continue;
        double dw=w[i]-w[j];
        inside=min(inside,(cutoff*cutoff+dw)/(2*cutoff));
        if(abs(dw)>=cutoff*cutoff)return 1;
        double t[3];
        for(int k=0;k<3;k++){
            double d=x[3*j+k]-x[3*i+k];
            t[k]=d-period*nearbyint(d/period);
        }
        for(int p=-1;p<=1;p++)for(int q=-1;q<=1;q++)for(int r=-1;r<=1;r++){
            V D={t[0]+p*period,t[1]+q*period,t[2]+r*period};
            double d2=D.sq();
            if(d2>=cutoff*cutoff)continue;
            if(d2+dw<1e-9 || d2<1e-10)return 2;
            double d=sqrt(d2);
            planes.push_back({D*(1./d),(d2+dw)/(2*d),d,j});
        }
    }
    sort(planes.begin()+6,planes.end(),[](Plane a, Plane b){return a.h<b.h;});
    double radius=a*sqrt(3.);
    Face poly,cut;
    for(int p=6;p<(int)planes.size();p++){
        const auto &h=planes[p];
        if(h.h>radius+eps)break;
        cut.clear();
        for(int f=0;f<p;f++){
            Face &face=faces[f];
            if(face.empty())continue;
            poly.clear();
            Corner prev=face.back();
            double u=h.n.dot(prev.y)-h.h;
            if(abs(u)<eps)u=0;
            for(auto curr:face){
                double v=h.n.dot(curr.y)-h.h;
                if(abs(v)<eps)v=0;
                if(u<=0 && v>0){
                    V z=prev.y+(curr.y-prev.y)*(u/(u-v));
                    if(u<0)poly.push_back({z,curr.incoming});
                    cut.push_back({z,f});
                }
                if(u>0 && v<=0){
                    V z=prev.y+(curr.y-prev.y)*(u/(u-v));
                    poly.push_back({z,p});
                }
                if(v<=0 && !(v==0 && u>0))poly.push_back(curr);
                prev=curr; u=v;
            }
            if(poly.size()<3)poly.clear();
            swap(poly,face);
        }
        if(cut.size()>=3){
            V center={0,0,0};
            for(auto z:cut)center=center+z.y;
            center=center*(1./cut.size());
            V b=h.n.cross(ax[abs(h.n.x)<.85?0:1]),c=h.n.cross(b);
            auto arg=[&](Corner z){V d=z.y-center;return atan2(c.dot(d),b.dot(d));};
            sort(cut.begin(),cut.end(),[&](Corner u,Corner v){return arg(u)<arg(v);});
            // Multiple old faces can meet the same clipping vertex. Recover
            // each incident edge by its endpoints when a tie occurs.
            bool tie=false;
            for(int k=0;k<(int)cut.size();k++)
                if((cut[k].y-cut[(k+1)%cut.size()].y).sq()<1e-22)tie=true;
            if(tie){
                poly.clear();
                for(auto z:cut)if(poly.empty() || (z.y-poly.back().y).sq()>1e-22)poly.push_back(z);
                if(poly.size()>1 && (poly.front().y-poly.back().y).sq()<1e-22)poly.pop_back();
                swap(poly,cut);
                if(cut.size()>=3){
                    V prev=cut.back().y;
                    for(auto &z:cut){
                        double best=1e-9;
                        for(int f=0;f<p;f++){
                            if(faces[f].empty())continue;
                            auto g=planes[f];
                            double d=abs(prev.dot(g.n)-g.h)+abs(z.y.dot(g.n)-g.h);
                            if(d<best){best=d;z.incoming=f;}
                        }
                        if(best>=1e-9)return 3;
                        prev=z.y;
                    }
                }
            }
        }
        if(cut.size()<3)cut.clear();
        faces.push_back(cut);
        if(!cut.empty()){
            radius=0;
            for(auto &face:faces)for(auto z:face)radius=max(radius,z.y.sq());
            radius=sqrt(radius);
        }
    }
    if(radius>=inside-eps)return 4;
    auto push=[&](double *v,const Plane &P,V y,double factor){
        const double c=factor/P.d;
        V u=y*c, z=P.n*factor-u;
        v[4*i+1]+=u.x;v[4*i+2]+=u.y;v[4*i+3]+=u.z;v[4*i+4]+=.5*c;
        int j=P.other;
        v[4*j+1]+=z.x;v[4*j+2]+=z.y;v[4*j+3]+=z.z;v[4*j+4]-=.5*c;
    };
    for(int f=0;f<(int)faces.size();f++){
        const Face &face=faces[f];
        if(face.empty())continue;
        const Plane &F=planes[f];
        V prev=face.back().y;
        V center={0,0,0};
        double ar=0;
        for(auto cur:face){
            V y=cur.y;
            double tri=.5*F.n.dot(prev.cross(y));
            ar+=tri;
            center=center+(prev+y+F.n*F.h)*(tri/3.);
            // First variation of planar polygon area. The intersection
            // of planes F,G moves with outward co-normal speed on F
            // (speed_G - cos(angle)*speed_F)/sin(angle).
            double len=(prev-y).len();
            if(len>1e-11){
                const Plane &G=planes[cur.incoming];
                double cs=F.n.dot(G.n);
                if(abs(cs)>=1-1e-13 || abs(G.n.dot(prev)-G.h)>1e-8 ||
                   abs(G.n.dot(y)-G.h)>1e-8)return 5;
                double factor=len/sqrt(1-cs*cs);
                V mid=(prev+y)*.5;
                push(area,G,mid,factor);push(area,F,mid,-factor*cs);
            }
            prev=y;
        }
        if(ar<-1e-10)return 6;
        if(ar<1e-16)continue;
        area[0]+=ar;vol[0]+=ar*F.h/3.;
        push(vol,F,center*(1./ar),ar);
    }
    if(vol[0]<=0 || !isfinite(vol[0]) || !isfinite(area[0]))return 7;
    return 0;
}
}
extern "C" int compute(int n, const double *x, const double *w, double period,
                       int nrep, const int *rep, double *out){
    for(int k=0;k<nrep;k++){
        int code=poly(n,x,w,period,rep[k],out+2*k*(1+4*n));
        if(code)return code;
    }
    return 0;
}
