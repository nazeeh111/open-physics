// Uniform and alternating planar dimer tilts. Outward-rounded interval verification for
// equal-volume power cells. No numerical libraries, optimizer, or input files.
#ifdef NDEBUG
#error Assertions must be enabled
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <utility>
#include <vector>
using namespace std;
using Z=int64_t;
using W=__int128;
constexpr Z Q=Z(1)<<36, bound=Z(1)<<60;

struct I {
    Z lo,hi;
    I(int a=0):lo(Z(a)*Q),hi(Z(a)*Q){assert(-bound<lo && hi<bound);}
    static I range(W a,W b){
        assert(-bound<a && a<=b && b<bound);
        I v;v.lo=Z(a);v.hi=Z(b);return v;
    }
    I operator-()const{return range(-hi,-lo);}
    friend I operator+(I a,I b){return range(a.lo+b.lo,a.hi+b.hi);}
    friend I operator-(I a,I b){return range(a.lo-b.hi,a.hi-b.lo);}
    friend I operator*(I a,I b){
        W p=W(a.lo)*b.lo,q=W(a.lo)*b.hi,r=W(a.hi)*b.lo,s=W(a.hi)*b.hi;
        W x=min(min(p,q),min(r,s)),y=max(max(p,q),max(r,s));
        return range((x-(x<0?Q-1:0))/Q,(y+(y>0?Q-1:0))/Q);
    }
    friend I inv(I a){
        if(a.hi<0)return -inv(-a);
        assert(a.lo>0);
        return range(W(Q)*Q/a.hi,(W(Q)*Q+a.lo-1)/a.lo);
    }
    friend I operator/(I a,I b){return a*inv(b);}
    double lower()const{return double(lo)/Q;}
    double upper()const{return double(hi)/Q;}
};
I intersect(I a,I b){return I::range(max(a.lo,b.lo),min(a.hi,b.hi));}
Z root(Z n){
    assert(n>0);
    W goal=W(n)*Q;
    Z a=0,b=bound;
    while(a+1<b){
        Z c=(a+b)/2;
        if(W(c)*c<=goal)a=c;else b=c;
    }
    return a;
}
I square_root(I n){return I::range(root(n.lo),root(n.hi)+1);}

struct J {
    I v,d,dd;
    J(int n=0):v(n){}
    J(I s,I t=0,I u=0):v(s),d(t),dd(u){}
    J operator-()const{return J(-v,-d,-dd);}
    friend J operator+(J a,J b){return J(a.v+b.v,a.d+b.d,a.dd+b.dd);}
    friend J operator-(J a,J b){return a+(-b);}
    friend J operator*(J a,J b){
        I p=a.d*b.d;
        return J(a.v*b.v,a.d*b.v+a.v*b.d,a.dd*b.v+a.v*b.dd+p+p);
    }
    friend J reciprocal(J a){
        I b=inv(a.v),d=-(b*a.d*b),p=d*a.d;
        return J(b,d,-((p+p+b*a.dd)*b));
    }
    friend J operator/(J a,J b){return a*reciprocal(b);}
};
J length(J a){
    I r=square_root(a.v),s=inv(r+r),d=s*a.d;
    I p=d*d;
    return J(r,d,(a.dd-p-p)*s);
}
template<class T> using Vec=array<T,3>;
using V=Vec<J>;
template<class T> Vec<T> add(Vec<T> a,Vec<T> b){return {a[0]+b[0],a[1]+b[1],a[2]+b[2]};}
template<class T> Vec<T> sub(Vec<T> a,Vec<T> b){return {a[0]-b[0],a[1]-b[1],a[2]-b[2]};}
template<class T> Vec<T> scale(Vec<T> a,T k){return {a[0]*k,a[1]*k,a[2]*k};}
template<class T> T dot(const Vec<T>& a,const Vec<T>& b){return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];}
template<class T> Vec<T> cross(const Vec<T>& a,const Vec<T>& b){
    return {a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]};
}
template<class T> T det(const Vec<T>& a,const Vec<T>& b,const Vec<T>& c){return dot(a,cross(b,c));}
Vec<I> val(const V& v){return {v[0].v,v[1].v,v[2].v};}

struct Neighbor{int j;Vec<int> offset;};
using Triple=array<int,3>;
struct Star {
    int i,n;
    vector<Neighbor> images;
    vector<Triple> tri;
    vector<vector<int>> faces;
};
array<V,8> positions(J t){
    J u=t*t,r=reciprocal(1+u),a=(1-u)*r/2,c=t*r;
    array<V,8> X;
    X[0]={0,0,0};X[1]={1,1,1};
    for(int k=0;k<3;k++)for(int h=0;h<2;h++){
        V y={1,1,1};y[k]=0;
        y[(k+1)%3]=1+(h?-a:a);
        y[(k+2)%3]=1+(h?-c:c);
        X[2+2*k+h]=y;
    }
    return X;
}
bool has(const Triple &t,int k){return t[0]==k || t[1]==k || t[2]==k;}
Star template_for(int i){
    // All coordinates of this initial list are doubled. The rational test
    // weights just select a trial graph. The box proof checks the real graph.
    array<Vec<int>,8> X;
    auto S=positions(0);
    for(int j=0;j<8;j++)for(int k=0;k<3;k++){
        I u=S[j][k].v;
        int v=int((u.lo+Q/4)/(Q/2));
        assert(u.lo==u.hi && u.lo==v*(Q/2));
        X[j][k]=v;
    }
    Star st;st.i=i;
    vector<Vec<int>> D;vector<int> B;
    vector<Neighbor> tail;
    for(int j=0;j<8;j++)for(int x=-2;x<=2;x++)for(int y=-2;y<=2;y++)for(int z=-2;z<=2;z++){
        Vec<int> shift={x,y,z};
        Vec<int> d=sub(add(X[j],scale(shift,4)),X[i]);
        int m=dot(d,d);
        if(!m || m>25)continue;
        if(m>6){tail.push_back({j,shift});continue;}
        st.images.push_back({j,shift});
        D.push_back(d);
        B.push_back(25*m+int(i<2)-int(j<2));
    }
    st.n=int(D.size());
    st.images.insert(st.images.end(),tail.begin(),tail.end());
    assert(st.n==(i<2?12:14));
    vector<Vec<int>> verts;
    for(int a=0;a<st.n;a++)for(int b=a+1;b<st.n;b++)for(int c=b+1;c<st.n;c++){
        int d=det(D[a],D[b],D[c]);
        if(!d)continue;
        Vec<int> w=add(add(scale(cross(D[b],D[c]),B[a]),scale(cross(D[c],D[a]),B[b])),
                       scale(cross(D[a],D[b]),B[c]));
        if(d<0){w=scale(w,-1);d=-d;}
        bool ok=true;
        for(int k=0;k<st.n;k++)if(k!=a && k!=b && k!=c && dot(D[k],w)>=d*B[k])ok=false;
        if(ok){st.tri.push_back({a,b,c});verts.push_back(w);}
    }
    assert(st.tri.size()==(i<2?20:24));
    map<pair<int,int>,int> counts;
    for(auto t:st.tri)for(int j:t)for(int k:t)if(j<k)counts[{j,k}]++;
    for(auto entry:counts)assert(entry.second==2);
    for(int k=0;k<st.n;k++){
        vector<int> pool,cycle;
        for(int r=0;r<(int)st.tri.size();r++)if(has(st.tri[r],k))pool.push_back(r);
        auto adjacent=[&](int u,int v){
            int n=0;for(int a:st.tri[u])n+=has(st.tri[v],a);
            return n==2;
        };
        cycle.push_back(pool.back());pool.pop_back();
        while(!pool.empty()){
            auto it=find_if(pool.begin(),pool.end(),[&](int u){return adjacent(u,cycle.back());});
            assert(it!=pool.end());
            cycle.push_back(*it);pool.erase(it);
        }
        assert(cycle.size()>=3 && adjacent(cycle.front(),cycle.back()));
        // Only the orientation matters. Use 64-bit entries for the sign test.
        auto Wv=[&](int t)->Vec<Z>{auto v=verts[cycle[t]];return {v[0],v[1],v[2]};};
        if(det(Wv(0),Wv(1),Wv(2))<0)reverse(cycle.begin(),cycle.end());
        st.faces.push_back(cycle);
    }
    return st;
}
struct Plane {V n;J b;};
struct Pattern {
    array<V,8> X[2];
    bool alternating;
    int phase(int origin,Vec<int> t)const{
        return alternating && (origin+t[0]+t[1]+t[2])%2!=0;
    }
};
// H[0], H[1] are the even core weights for the two parities. H[2] is
// the common weight of the odd cores. Every tip has weight zero.
using Weights=array<J,3>;
struct Geometry {
    const Star &s;
    vector<Plane> planes;
    vector<V> P,R;
    vector<int> core;
    int origin;
    Geometry(const Star &source,const Pattern &pat,int phase,const Weights &H={}):s(source),origin(phase){
        int i=s.i;
        for(auto e:s.images){
            int jphase=pat.phase(origin,e.offset);
            V n=sub(pat.X[jphase][e.j],pat.X[origin][i]);
            for(int k=0;k<3;k++)n[k]=n[k]+2*e.offset[k];
            core.push_back(e.j==0?jphase:2);
            J h=e.j<2?H[core.back()]:J(0);
            // For either core the active constraints involve no other core.
            planes.push_back({n,(dot(n,n)-h)/2});
        }
        for(auto t:s.tri){
            auto &a=planes[t[0]], &b=planes[t[1]], &c=planes[t[2]];
            V x=cross(b.n,c.n),y=cross(c.n,a.n),z=cross(a.n,b.n);
            J d=reciprocal(dot(a.n,x));
            P.push_back(scale(add(add(scale(x,a.b),scale(y,b.b)),scale(z,c.b)),d));
            if(i<2){
                for(int k:t)assert(s.images[k].j>=2);
                R.push_back(scale(add(add(x,y),z),d/2));
            }
        }
    }
    // For a core P(h)=P+Rh. Its signed volume is cubic in h.
    array<J,4> coefficients()const{
        array<J,4> C{};
        for(const auto &f:s.faces)for(int k=2;k<(int)f.size();k++){
            int a=f[0],b=f[k-1],c=f[k];
            V x=cross(P[b],P[c]),y=add(cross(P[b],R[c]),cross(R[b],P[c])),z=cross(R[b],R[c]);
            C[0]=C[0]+dot(P[a],x);
            C[1]=C[1]+dot(R[a],x)+dot(P[a],y);
            C[2]=C[2]+dot(R[a],y)+dot(P[a],z);
            C[3]=C[3]+dot(R[a],z);
        }
        for(J &v:C)v=v/6;
        C[0]=C[0]-1;
        return C;
    }
    J area(const Weights &H,Z &slack)const{
        J h=s.i==0?H[origin]:s.i==1?H[2]:J(0);
        vector<V> Y=P;
        if(s.i<2)for(size_t r=0;r<P.size();r++)Y[r]=add(Y[r],scale(R[r],h));
        // Recover every offset, including the other core in the slack tests.
        vector<I> offset;
        for(size_t k=0;k<planes.size();k++){
            int j=s.images[k].j;
            I b=planes[k].b.v+h.v/2;
            if(s.i<2 && j<2)b=b-H[core[k]].v/2;
            assert(b.lo>0);offset.push_back(b);
        }
        for(size_t r=0;r<Y.size();r++){
            Vec<I> y=val(Y[r]);
            assert((dot(y,y)*100).hi<81*Q);
            for(int k=0;k<(int)planes.size();k++)if(!has(s.tri[r],k)){
                I gap=offset[k]-dot(val(planes[k].n),y);
                slack=min(slack,gap.lo);
            }
        }
        J cost=0;
        for(int k=0;k<s.n;k++){
            auto &f=s.faces[k];const V &n=planes[k].n;
            V Z0{};
            for(int l=0;l<(int)f.size();l++){
                int a=f[l],b=f[(l+1)%f.size()];
                Z0=add(Z0,cross(Y[a],Y[b]));
                if(l>=2){
                    I orientation=det(val(Y[f[0]]),val(Y[f[l-1]]),val(Y[f[l]]));
                    slack=min(slack,orientation.lo);
                }
            }
            cost=cost+dot(n,Z0)/(2*length(dot(n,n)));
        }
        return cost;
    }
};
J weight(const Geometry &g){
    auto C=g.coefficients();
    auto value=[&](J h){return ((C[3]*h+C[2])*h+C[1])*h+C[0];};
    auto deriv=[&](I h){return (3*C[3].v*h+2*C[2].v)*h+C[1].v;};
    I h=I::range(-Q/5,Q/5);
    assert(value(I::range(h.lo,h.lo)).v.hi<0);
    assert(value(I::range(h.hi,h.hi)).v.lo>0);
    for(int k=0;k<6;k++){
        Z t=(h.lo+h.hi)/2;
        I mid=I::range(t,t);
        I L=deriv(h);
        assert(L.lo>0);
        h=intersect(h,mid-value(mid).v/L);
    }
    I d=deriv(h);
    I u=-value(h).d/d;
    I v=-value(J(h,u)).dd/d;
    return J(h,u,v);
}

void verify(int n,bool alternating){
    auto c0=template_for(0),c1=template_for(1),c2=template_for(2);
    printf("%s tilts\n",alternating?"alternating":"uniform");
    Z target=alternating?7*Q/4:3*Q;
    assert(0<n && n<=1000000);
    Z end=(151*Q+999)/1000;
    assert(end*1000>=151*Q && end*100<16*Q);
    // sin(2 atan(.151)) = 302000/1022801 exceeds (5-sqrt(7))/8.
    constexpr Z b=1022801,a=5*b-8*302000;
    static_assert(a>0 && a*a<7*b*b);
    Z slack=bound,min_dd=bound,max_dd=-bound;
    int failures=0;
    I radical=square_root(I(7));
    I cap=(5-radical)/(13+radical);
    assert(cap.lo>0 && cap.hi<end);
    for(int i=-n;i<=n+2;i++){
        I t=i<n?I::range(i*end/n,(i+1)*end/n):(i==n?I(0):i==n+1?cap:-cap);
        J u(t,1);
        Pattern pat{{positions(u),positions(-u)},alternating};
        Geometry even(c0,pat,0),odd(c1,pat,0);
        Z local=bound;
        J F;
        if(alternating){
            Geometry opposite(c0,pat,1);
            Weights H={weight(even),weight(opposite),weight(odd)};
            Geometry tip(c2,pat,0,H);
            F=(even.area(H,local)+opposite.area(H,local)+2*odd.area(H,local)+12*tip.area(H,local))/16;
        }else{
            J A=weight(even);
            Weights H={A,A,weight(odd)};
            Geometry tip(c2,pat,0,H);
            F=(even.area(H,local)+odd.area(H,local)+6*tip.area(H,local))/8;
        }
        if(i>n){
            assert(local>0 && F.dd.lo>target);
            printf("at %s angle cap, area numerators [%lld,%lld]\n",
                   i==n+1?"positive":"negative",(long long)F.v.lo,(long long)F.v.hi);
            continue;
        }
        if(i==n){
            assert(local>0 && W(F.v.lo)*10000>52969*Q && W(F.v.hi)*10000<52970*Q);
            assert(F.d.lo<=0 && F.d.hi>=0);
            printf("at t = 0, area numerators [%lld,%lld]\n",(long long)F.v.lo,(long long)F.v.hi);
            continue;
        }
        if(i==-n || i==0 || i==n-1){
            printf("box %d F [%.9f, %.9f] F'' [%.9f, %.9f] min sign %.8f\n",
                    i,F.v.lower(),F.v.upper(),F.dd.lower(),F.dd.upper(),double(local)/Q);
            fflush(stdout);
        }
        if(local<=0 || F.dd.lo<=target)failures++;
        min_dd=min(min_dd,F.dd.lo);max_dd=max(max_dd,F.dd.hi);slack=min(slack,local);
    }
    printf("%d boxes, %d failures, denominator %lld, minimum sign %lld, F'' numerators [%lld,%lld]\n",
            2*n,failures,(long long)Q,(long long)slack,(long long)min_dd,(long long)max_dd);
    fflush(stdout);
    assert(slack>0 && min_dd>target && failures==0);
}

int main(){
    verify(4096,false);
    verify(4096,true);
}
