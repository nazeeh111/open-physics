// Independent proof on the two signed distance intervals. All lengths
// and function estimates are rounded in integer arithmetic.
#ifdef NDEBUG
#error Do not disable assertions
#endif
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <deque>
#include <iostream>
#include <limits>
#include <vector>

namespace {
using std::min;
using std::max;
using I=long long;
using W=__int128_t;
constexpr I N=250,H=800,D=N*H,S=100000000,margin=(S+4095)/4096;
static_assert(S%D==0);

I down(W x,W d) {
    assert(d>0);
    W q=x/d-(x%d<0);
    assert(q>=std::numeric_limits<I>::min() && q<=std::numeric_limits<I>::max());
    return I(q);
}
I up(W x,W d) {return -down(-x,d);}
I root(I x) {
    assert(x>=0 && x<=S*S);
    I y=0;
    for(I bit=I(1)<<27;bit;bit/=2)
        if((y+bit)*(y+bit)<=x)y+=bit;
    assert(y*y<=x && (y+1)*(y+1)>x);
    return y;
}
struct Range {I l,r;};
Range cube(Range z,I a,I b,I m) {
    // Enclose (a z^3 + b z) / m including its possible interior extremum.
    auto f=[a,b](W x){return x*(a*x*x+W(b)*S*S);};
    W l=min(f(z.l),f(z.r)),r=max(f(z.l),f(z.r));
    I L=down(l,W(m)*S*S),R=up(r,W(m)*S*S);
    W B=b<0?-b:b,A=a<0?-a:a;
    assert(a*b<0);
    if(3*A*z.l*z.l<=B*S*S && B*S*S<=3*A*z.r*z.r) {
        I x=root(down(B*S*S,3*A));
        for(I y : {x,x+1}) {
            L=min(L,down(2*b*y,3*m));
            R=max(R,up(2*b*y,3*m));
        }
    }
    return {L,R};
}
Range prod(Range x,Range y) {
    I a=x.l*y.l,b=x.l*y.r,c=x.r*y.l,d=x.r*y.r;
    return {min({a,b,c,d}),max({a,b,c,d})};
}
struct Point {
    Range m,l,o;
    int sign;
    bool center;
    I width,slope,intercept;
};
std::vector<Point> mesh(I hindex) {
    std::vector<Point> points;
    I h0=hindex*(S/H),h1=h0+S/H;
    I r=root(S*S-h1*h1),R=root(S*S-h0*h0)+1;
    // Keep extremal values of the factor multiplying the divided difference.
    I gam=down(W(h0)*(80*S*S+W(57)*h0*h0)*S,W(100)*R*R*R);
    I Gam=up(W(h1)*(80*S*S+W(57)*h1*h1)*S,W(100)*r*r*r);
    for(int s : {1,-1}) {
        I end=D+(-s)*(s>0?hindex:hindex+1)*N;
        for(I a=0;a<end;) {
            I b=min(end,a+(a?H:2*H));
            I x=h0+s*(s>0?a:b)*(S/D);
            I y=h1+s*(s>0?b:a)*(S/D);
            x=max(-S,x);y=min(S,y);
            assert(-S<=x && x<=y && y<=S);
            Range u{max({0LL,x,-y}),max(-x,y)};
            Range c{root(S*S-u.r*u.r),root(S*S-u.l*u.l)+1};
            I q=down(c.l*c.l+r*c.l+r*r,c.l+r);
            I Q=up(c.r*c.r+R*c.r+R*R,c.r+R);
            W rad=u.l*u.l+h0*h0+min(x*h0,x*h1);
            W v=(x+h0>=0?W(gam)*q:W(Gam)*Q);
            I price=down(W(80)*S*S*S+57*rad*S+100*v*(x+h0),W(100)*S*S);
            assert(price>0);
            points.push_back({cube(u,163,-63,100),cube(u,-1,1,1),
                cube(c,1000,-853,200),s,a==0,b-a,price,a*price});
            a=b;
        }
    }
    return points;
}
I bound(const Point &a,const Point &b) {
    Range m=prod(a.m,b.m),l=prod(a.l,b.l),o=prod(a.o,b.o);
    W mn=81600*W(m.l)+91875*W(l.l);
    W mx=81600*W(m.r)+91875*W(l.r);
    W upper=9620*W(a.sign==b.sign?o.r:-o.l);
    return margin+up(max(W(0),upper+mx)+max(W(0),upper-mn),W(S)*20000);
}
struct Audit {
    const std::vector<Point> pts;
    int n;
    std::vector<W> load,cap;
    std::vector<int> label,cur;
    std::vector<W> assigned;
    std::deque<int> active;
    explicit Audit(int k):pts(mesh(k)),n(pts.size()),load(n),cap(n),
            label(n),cur(n),assigned(n*n) {
        for(int i=0;i<n;++i) {
            auto &x=pts[i];
            cap[i]=2*W(x.intercept)*x.width;
            I row=0;
            for(int j=0;j<n;++j) {
                auto &y=pts[j];
                I q=bound(x,y);
                if(x.center && y.center)row+=q;
                else if(i==j)cap[i]-=W(max(0LL,q-x.slope))*x.width*x.width;
                else {
                    at(i,j)=W(q)*x.width*y.width;
                    load[i]+=at(i,j);
                }
            }
            assert(cap[i]>=0 && row<=x.slope);
        }
    }
    W &at(int i,int j){return assigned[n*i+j];}
    void move(int i,int j,W mass) {
        assert(mass>0 && at(i,j)>=mass);
        at(i,j)-=mass;at(j,i)+=mass;
        load[i]-=mass;load[j]+=mass;
    }
    long long solve() {
        // First distribute to neighbors with direct spare capacity.
        for(int i=0;i<n;++i) {
            for(int j=0;j<n && load[i]>cap[i];++j) {
                W m=min({at(i,j),load[i]-cap[i],cap[j]-load[j]});
                if(m>0)move(i,j,m);
            }
            if(load[i]>cap[i])active.push_back(i);
        }
        long long ops=0;
        while(!active.empty()) {
            int i=active.front();active.pop_front();
            while(load[i]>cap[i]) {
                if(cur[i]==n) {
                    int low=n+1;
                    for(int j=0;j<n;++j)if(at(i,j)>0)low=min(low,label[j]);
                    assert(low<n);
                    label[i]=low+1;
                    cur[i]=0;
                    continue;
                }
                int j=cur[i];
                if(label[i]!=label[j]+1 || at(i,j)==0) {++cur[i];continue;}
                bool was=load[j]<=cap[j];
                move(i,j,min(load[i]-cap[i],at(i,j)));
                if(was && load[j]>cap[j])active.push_back(j);
                ++ops;
            }
        }
        // Reconstruct all demanded masses and verify the final allocation.
        for(int i=0;i<n;++i) {
            W x=0;
            for(int j=0;j<n;++j) {
                assert(at(i,j)>=0);
                W demand=0;
                if(i!=j && !(pts[i].center && pts[j].center))
                    demand=2*W(bound(pts[i],pts[j]))*pts[i].width*pts[j].width;
                assert(at(i,j)+at(j,i)==demand);
                x+=at(i,j);
            }
            assert(x==load[i] && x<=cap[i]);
        }
        return ops;
    }
};
}
int main() {
    long long transfers=0,cells=0;
    for(int k=0;k<3*H/5;++k) {
        Audit check(k);
        transfers+=check.solve();
        cells+=check.n;
    }
    std::cout<<"Second meridian comparison. Strips "<<3*H/5<<", cells "
             <<cells<<", transfers "<<transfers<<std::endl;
}
