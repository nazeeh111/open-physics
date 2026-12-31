// Promotional figures from the same tessellated surfaces as the interactive display.
// Orthographic depth buffer and deterministic hemisphere visibility on the true mesh.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
constexpr double PI=3.141592653589793;
struct V{
    double x=0,y=0,z=0;
    double at(int j) const{return j==0?x:j==1?y:z;}
    V operator+(V a)const{return {x+a.x,y+a.y,z+a.z};}
    V operator-(V a)const{return {x-a.x,y-a.y,z-a.z};}
    V operator*(double d)const{return {x*d,y*d,z*d};}
    V operator*(V a)const{return {x*a.x,y*a.y,z*a.z};}
    double dot(V a)const{return x*a.x+y*a.y+z*a.z;}
    double mag()const{return sqrt(dot(*this));}
    V cross(V b)const{return {y*b.z-z*b.y,z*b.x-x*b.z,x*b.y-y*b.x};}
    V unit()const{return *this*(1/max(1.e-10,mag()));}
    V rotate(double az,double el)const{
        double u=cos(az),v=sin(az),a=cos(el),b=sin(el),d=v*x+u*z;
        return {u*x-v*z,a*y-b*d,b*y+a*d};
    }
};
V mix(V a,V b,double t){return a*(1-t)+b*t;}
double sat(double t){return max(0.,min(1.,t));}
double smooth(double t){t=sat(t);return t*t*(3-2*t);}
struct Dot{V p,n;double b;int cell,faces;double occ=1;};
vector<Dot> pts;
struct Box{
    V lo{100,100,100},hi{-100,-100,-100};
    void add(V p){lo={min(lo.x,p.x),min(lo.y,p.y),min(lo.z,p.z)};hi={max(hi.x,p.x),max(hi.y,p.y),max(hi.z,p.z)};}
    bool hit(V p,V inv)const{
        V l=(lo-p)*inv,r=(hi-p)*inv;
        double a=max({1.e-6,min(l.x,r.x),min(l.y,r.y),min(l.z,r.z)});
        double b=min({2.8,max(l.x,r.x),max(l.y,r.y),max(l.z,r.z)});
        return b>=a;
    }
};
struct Tri{
    uint32_t i,j,k;
    V p,e,f,c;
    void setup(){p=pts[i].p;e=pts[j].p-p;f=pts[k].p-p;c=p+(e+f)*(1./3);}
    bool hit(V o,V v)const{
        V x=v.cross(f);
        double d=e.dot(x);if(abs(d)<1.e-10)return false;
        V a=o-p;double u=a.dot(x)/d;if(u<0||u>1)return false;
        V y=a.cross(e);double w=v.dot(y)/d;if(w<0||w+u>1)return false;
        double t=f.dot(y)/d;return t>1.e-5 && t<2.8;
    }
};
vector<Tri> tris;
struct Node{Box b;int start=0,stop=0,L=-1,R=-1;};
vector<Node> tree;
int build(int l,int h){
    int id=(int)tree.size();tree.emplace_back();
    Box center;
    for(int a=l;a<h;a++){
        const auto &t=tris[a];center.add(t.c);
        tree[id].b.add(t.p);tree[id].b.add(t.p+t.e);tree[id].b.add(t.p+t.f);
    }
    if(h-l<=8){tree[id].start=l;tree[id].stop=h;return id;}
    V dx=center.hi-center.lo;int j=dx.x>dx.y?0:1;if(dx.z>dx.at(j))j=2;
    int mid=(l+h)/2;
    nth_element(tris.begin()+l,tris.begin()+mid,tris.begin()+h,[&](const Tri& a,const Tri& b){return a.c.at(j)<b.c.at(j);});
    int L=build(l,mid),R=build(mid,h);
    tree[id].L=L;tree[id].R=R;return id;
}
bool hit(int i,V p,V v,V inv) {
    auto &n=tree[i];if(!n.b.hit(p,inv))return false;
    if(n.L>=0)return hit(n.L,p,v,inv)||hit(n.R,p,v,inv);
    for(int j=n.start;j<n.stop;j++)if(tris[j].hit(p,v))return true;
    return false;
}
void illuminate(int count){
    if(!count)return;
    for(auto& q:pts){
        V p=q.p+q.n*.0003;
        V a=q.n.cross(abs(q.n.x)<.83?V{1,0,0}:V{0,1,0}).unit(),b=q.n.cross(a);
        double occ=0;
        for(int j=0;j<count;j++){
            double u=(j+.5)/count,t=j*2.39996322972865;
            V v=(a*cos(t)+b*sin(t))*sqrt(u)+q.n*sqrt(1-u);
            if(!hit(0,p,v,{1/v.x,1/v.y,1/v.z}))occ+=1;
        }
        q.occ=occ/count;
    }
}
V shade(const Dot& p,V n,V y){
    double oc=p.occ;
    if(n.z<0)n=n*(-1);
    bool barrel=p.faces==14;
    V body=barrel?V{.040,.43,.47}:V{.975,.520,.095};
    V base=barrel?V{.007,.039,.068}:V{.136,.043,.014};
    V light=V{-.45,.82,.34}.unit(),key=V{.85,.38,.18}.unit();
    V ref=n*(2*n.z)-V{0,0,1};
    double source=sat(.24+.83*n.dot(light)),fill=sat(.28+.61*n.dot(key));
    V c=mix(base,body,.09+.84*source+.15*fill);
    c=c*V{.95,1.,1.01}+V{.016,.045,.058}*fill;
    double occ=(.115+.885*pow(oc,1.14));
    c=c*occ;
    double f=smooth((ref.y+.06)/.86);
    double a=pow(sat(ref.dot(V{-.74,.64,.16}.unit())),14);
    double b=pow(sat(ref.dot(V{.64,.42,-.7}.unit())),8);
    double sheen=.075*f+.24*a+.15*b+.22*pow(1.-sat(n.z),3);
    c=c+V{.88,.98,1.}*(sheen*(.23+.77*oc));
    c=c+V{.004,.011,.017}*(1-oc)+V{.022,.012,.005}*sat(-n.y-.2);
    c=c*(.90+.1*sat((y.z+1.)*.7));
    return c;
}
struct Camera{V p,c;};
vector<uint8_t> project(int W,int H,double az,double el,double zoom) {
    vector<Camera> a;
    Box box;
    for(auto &p:pts){
        V v=p.p.rotate(az,el),n=p.n.rotate(az,el);
        a.push_back({v,shade(p,n,v)});box.add(v);
    }
    V ctr=(box.lo+box.hi)*.5;
    double d=zoom*min(W/(box.hi.x-box.lo.x),H/(box.hi.y-box.lo.y));
    for(auto& q:a)q.p=(q.p-ctr)*V{d,-d,1}+V{W*.5,H*.5,0};
    vector<float> z(W*H,-100);
    vector<uint8_t> out(W*H*4,0);
    for(auto& t:tris){
        V x=a[t.i].p,y=a[t.j].p-x,h=a[t.k].p-x;
        int l=max(0,int(x.x+min({0.,y.x,h.x}))),r=min(W,int(x.x+max({0.,y.x,h.x}))+1);
        int b=max(0,int(x.y+min({0.,y.y,h.y}))),u=min(H,int(x.y+max({0.,y.y,h.y}))+1);
        double det=y.x*h.y-y.y*h.x;if(abs(det)<1.e-10)continue;
        double ux=h.y/det,uy=-h.x/det,vx=-y.y/det,vy=y.x/det;
        double f=pts[t.i].b,g=pts[t.j].b-f,j=pts[t.k].b-f;
        double e=1./max(1.e-6,hypot(g*ux+j*vx,g*uy+j*vy));
        for(int py=b;py<u;py++)for(int px=l;px<r;px++){
            double m=px+.5-x.x,n=py+.5-x.y,A=m*ux+n*uy,B=m*vx+n*vy;
            if(A<-.0000001||B<-.0000001||A+B>1.0000001)continue;
            long k=py*W+px;double depth=x.z+y.z*A+h.z*B;if(depth<=z[k])continue;z[k]=depth;
            double edge=(f+g*A+j*B)*e*1200/H;
            V rgb=a[t.i].c*(1-A-B)+a[t.j].c*A+a[t.k].c*B;
            rgb=mix(rgb,V{1,.99,.88},.60*exp(-pow((edge-.92)/.6,2)));
            rgb=mix(V{.012,.034,.044},rgb,smooth((edge+.22)/.72));
            for(int q=0;q<3;q++){
                double c=sat(rgb.at(q));
                double v=c<.0031308?12.92*c:1.055*pow(c,1/2.4)-.055;
                out[k*4+q]=(uint8_t)round(v*255);
            }
            out[k*4+3]=255;
        }
    }
    return out;
}
int main(int argc,char** argv){
    if(argc<6)return 1;
    int size=stoi(argv[2]),count=stoi(argv[3]),frames=stoi(argv[4]);
    ifstream src(argv[1],ios::binary);
    uint32_t n,m;src.read((char*)&n,4);src.read((char*)&m,4);
    assert(src&&n<1000000&&m<1000000);
    for(unsigned i=0;i<n;i++){
        float v[9];src.read((char*)v,sizeof v);
        pts.push_back({{v[0],v[1],v[2]},{v[3],v[4],v[5]},v[6],int(v[7]),int(v[8])});
    }
    for(unsigned i=0;i<m;i++){Tri t;src.read((char*)&t,12);assert(src&&t.i<n&&t.j<n&&t.k<n);t.setup();tris.push_back(t);}
    build(0,(int)tris.size());illuminate(count);
    for(int i=0;i<frames;i++){
        double t=2*PI*i/frames;
        auto pic=project(size,size,-.63+.34*sin(t),.42+.24*(1-cos(t)),.955);
        ofstream dest(string(argv[5])+to_string(i)+".rgba",ios::binary);
        dest.write((char*)pic.data(),pic.size());assert(dest);
    }
}

