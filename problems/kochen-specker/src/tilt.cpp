// A pivot with two distinct perpendicular pairs. Derive admissible metrics
// from one more contact at each of the four rays in the pivot plane.
#include <algorithm>
#include <array>
#include <cassert>
#include <climits>
#include <fstream>
#include <cstdlib>
#include <iostream>
#include <bitset>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <vector>
#include <tuple>
using namespace std;
#ifdef NDEBUG
#error Use assertions
#endif
using I=long long;
using V=array<I,3>;
using Q=array<I,6>;
using U=unsigned long long;
using Frac=pair<I,I>;
static I dot(V a,V b){return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];}
template<size_t N>static array<I,N> prim(array<I,N> p){
    I d=0;for(I u:p)d=gcd(d,u);assert(d);
    for(I u:p)if(u){if(u<0)d=-d;break;}
    for(I &u:p)u/=d;
    return p;
}
static V cross(V p,V q){return {p[1]*q[2]-p[2]*q[1],p[2]*q[0]-p[0]*q[2],p[0]*q[1]-p[1]*q[0]};}
static V eval(Q g,V v){return {g[0]*v[0]+g[1]*v[1]+g[2]*v[2],g[1]*v[0]+g[3]*v[1]+g[4]*v[2],g[2]*v[0]+g[4]*v[1]+g[5]*v[2]};}
static Q metric(V x,V y,V z,I a,I b,I c){
    Q t{};int k=0;
    for(int i=0;i<3;i++)for(int j=i;j<3;j++)t[k++]=a*x[i]*x[j]+b*y[i]*y[j]+c*z[i]*z[j];
    return prim(t);
}
static Frac reduce(I a,I b){
    assert(a&&b);I d=gcd(a,b);
    if(b<0)d=-d;
    return {a/d,b/d};
}
struct Plane{V normal;vector<int> on;};
vector<Plane> planes;
vector<vector<int>> pairs;
vector<vector<int>> through;
vector<V> rays;
constexpr int h=4;
static void build(){
   for(I a=0;a<=h;a++)for(I b=a?-h:0;b<=h;b++)for(I c=a||b?-h:1;c<=h;c++)if(gcd(a,gcd(b,c))==1)rays.push_back({a,b,c});
   const int n=int(rays.size());
   pairs.assign(n,vector<int>(n,-1));through.resize(n);
   map<V,int> lookup;
   for(int i=0;i<n;i++)for(int j=0;j<i;j++){
       V z=prim(cross(rays[i],rays[j]));
       auto it=lookup.emplace(z,int(lookup.size()));
       int k=it.first->second;
       if(it.second)planes.push_back({z,{}});
       planes[k].on.push_back(i);planes[k].on.push_back(j);
       pairs[i][j]=pairs[j][i]=k;
   }
   for(int r=0;r<int(planes.size());r++){
       auto& a=planes[r].on;
       sort(a.begin(),a.end());a.erase(unique(a.begin(),a.end()),a.end());
       if(a.size()>=3)for(int k:a)through[k].push_back(r);
   }
}
vector<Frac> spectrum(int pole,int first,int mate){
   // q(first)/q(pole) from an additional neighbour of mate.
   V x=rays[pole],y=rays[first];
   V A=cross(x,y);
   int k=0;while(A[k]==0)++k;
   vector<Frac> allowed;
   for(int w:planes[pairs[pole][first]].on)if(w!=pole&&w!=first){
       I a=cross(rays[w],y)[k],b=cross(x,rays[w])[k];
       assert(a&&b);
       for(int j:through[mate]){
           V m=planes[j].normal;
           I num=dot(m,y)*a,den=dot(m,x)*b;
           if(num&&den&&(num>0)==(den>0))allowed.push_back(reduce(num,den));
       }
   }
   sort(allowed.begin(),allowed.end());
   allowed.erase(unique(allowed.begin(),allowed.end()),allowed.end());
   return allowed;
}
using Perm=array<int,3>;
V trans(V x,Perm p){V r{};for(int i=0;i<3;++i)r[i]=(p[i]>0?1:-1)*x[abs(p[i])-1];return prim(r);}
vector<Perm> group;
void sym(){
    Perm p={1,2,3};
    do{
        for(int t:{-1,1})for(int s:{-1,1})group.push_back({p[0],t*p[1],s*p[2]});
    }while(next_permutation(p.begin(),p.end()));
}
U nplanes=0,quads=0,forms=0,join1=0,join2=0,join3=0;
// Keep one compact copy per candidate until sorting. Check every narrowing.
using Entry=array<int,6>;
static vector<Entry> output;
using Set=vector<Frac>;
void one(int pole,int line){
   const auto& l=planes[line];
   vector<int> R;
   for(int v:l.on)if(planes[pairs[pole][v]].on.size()>=3)R.push_back(v);
   int n=int(R.size());
   if(n<4)return;
   ++nplanes;
   V x=rays[pole];
   vector<vector<Set>> table(n,vector<Set>(n));
   vector<vector<bool>> filled(n,vector<bool>(n,false));
   auto candidates=[&](int i,int j)->const Set&{
       if(!filled[i][j]){table[i][j]=spectrum(pole,R[i],R[j]);filled[i][j]=true;}
       return table[i][j];
   };
   auto process=[&](int i,int j,int k,int w){
       int yi=R[i],zi=R[j];
       V y=rays[yi],z=rays[zi],u=rays[R[k]],v=rays[R[w]];
       V N=cross(y,z),Y=cross(z,x),Z=cross(x,y);
       I d=dot(x,N);assert(d);
       I up=dot(Y,u),uq=dot(Z,u),vp=dot(Y,v),vq=dot(Z,v);
       auto [r,s]=reduce(-up*vp,uq*vq);
       if(r<0)return;
       ++forms;
       const auto& A=candidates(i,j);
       const auto& B=candidates(j,i);
       if(A.empty()||B.empty())return;
       auto check=[&](const Set& C,I a,I b){return binary_search(C.begin(),C.end(),reduce(a,b));};
       for(auto [p,q]:A){
           if(!check(B,p*r,q*s))continue;
           ++join1;
           if(!check(candidates(k,w),p*(up*up*s+uq*uq*r),q*s*d*d))continue;
           ++join2;
           if(!check(candidates(w,k),p*(vp*vp*s+vq*vq*r),q*s*d*d))continue;
           ++join3;
           Q g=metric(N,Y,Z,q*s,p*s,p*r);
           assert(!dot(eval(g,x),y)&&!dot(eval(g,x),z)&&!dot(eval(g,y),z)&&!dot(eval(g,u),v));
           Entry e;
           for(int t=0;t<6;++t){
               assert(INT_MIN<=g[t]&&g[t]<=INT_MAX);
               e[t]=int(g[t]);
           }
           output.push_back(e);
       }
   };
   for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++)for(int w=k+1;w<n;w++){
       ++quads;
       process(i,j,k,w);process(i,k,j,w);process(i,w,j,k);
   }
}
static void generate(){
   build();sym();output.reserve(3349407);
   int n=rays.size();cout<<n<<" rays "<<planes.size()<<" planes"<<endl;
   for(int i=0;i<n;i++){
       auto q=rays[i];
       auto [a,b,c]=q;if(!(0<=a&&a<=b&&b<=c))continue;
       vector<Perm> stabilizer;for(auto P:group)if(trans(q,P)==q)stabilizer.push_back(P);
       for(int j=0;j<int(planes.size());j++){
           auto& z=planes[j];
           if(z.on.size()<4||!dot(q,z.normal))continue;
           if(any_of(stabilizer.begin(),stabilizer.end(),[&](Perm g){return trans(z.normal,g)<z.normal;}))continue;
           one(i,j);
       }
       cout<<"axis "<<a<<b<<c<<" pairs "<<nplanes<<" forms "<<forms<<" first "<<join1<<" second "<<join2<<" third "<<join3<<" raw "<<output.size()<<endl;
   }
   assert(quads==forms&&forms>0);
   assert(join3==3349407&&output.size()==join3);
   sort(output.begin(),output.end());
   output.erase(unique(output.begin(),output.end()),output.end());
   assert(output.size()==2071605);
}

// Rebuild the full core and colour it by choosing an uncovered basis.
using Bits=bitset<300>;
static Q canonical(Q g){
    Q best=g;
    for(Perm p:group){
        Q a{};int k=0;
        V e[3]{};
        for(int i=0;i<3;i++)e[i][abs(p[i])-1]=p[i]>0?1:-1;
        for(int i=0;i<3;i++)for(int j=i;j<3;j++)a[k++]=dot(e[j],eval(g,e[i]));
        best=min(best,a);
    }
    return best;
}
static Bits nearbits[300];
static vector<array<int,3>> triples;
static bool paint(Bits marked,Bits forbidden){
    int score=4;
    array<int,3> options{};
    for(auto t:triples){
        if(marked[t[0]]||marked[t[1]]||marked[t[2]])continue;
        int left=3-int(forbidden[t[0]])-int(forbidden[t[1]])-int(forbidden[t[2]]);
        if(!left)return false;
        if(left<score){score=left;options=t;}
    }
    if(score==4)return true;
    for(int i:options)if(!forbidden[i]){
        marked.set(i);
        if(paint(marked,forbidden|nearbits[i]))return true;
        marked.reset(i);
    }
    return false;
}
static int lines[65][65][65];
static int line_no(V v){
    I a=abs(v[0]),b=abs(v[1]),c=abs(v[2]);
    I d=gcd(gcd(a,b),c);
    if(max(a,max(b,c))>32*d)return -1;
    if(v[0]<0 || (!v[0]&&(v[1]<0||(!v[1]&&v[2]<0))))d=-d;
    return lines[32+v[0]/d][32+v[1]/d][32+v[2]/d]-1;
}
static int pole[300];
static int outcome(Q g,int&count,int &edges,int &trip){
    const int n=int(rays.size());
    Bits live;
    vector<int> active;active.reserve(n);
    for(int i=0;i<n;i++){
        int k=line_no(eval(g,rays[i]));
        if(k>=0){live.set(i);active.push_back(i);pole[i]=k;}
    }
    if(active.size()<4)return 0;
    for(;;){
        auto s=active.size();
        for(int i=0;i<int(active.size());){
            int a=active[i],d=0;
            for(int b:planes[pole[a]].on)if(live[b])++d;
            if(d<3){live.reset(a);active[i]=active.back();active.pop_back();}
            else ++i;
        }
        if(s==active.size())break;
        if(active.size()<4)return 1;
    }
    if(active.empty())return 1;
    for(int v:active){
        nearbits[v].reset();
        for(int j:planes[pole[v]].on)if(live[j])nearbits[v].set(j);
    }
    triples.clear();
    for(int i:active)for(int j:planes[pole[i]].on)if(i<j&&live[j])
        for(int k:planes[pole[j]].on)if(j<k&&nearbits[i][k])triples.push_back({i,j,k});
    for(;;){
        Bits have;
        for(auto t:triples)if(live[t[0]]&&live[t[1]]&&live[t[2]])for(int j:t)have.set(j);
        for(int i:active)if(have[i]&&(nearbits[i]&have).count()<3)have.reset(i);
        if(have==live)break;
        if(have.none())return 2;
        live=have;
    }
    triples.erase(remove_if(triples.begin(),triples.end(),[&](auto t){return !live[t[0]]||!live[t[1]]||!live[t[2]];}),triples.end());
    count=live.count();edges=0;trip=triples.size();
    for(int i:active)if(live[i])edges+=(nearbits[i]&live).count();
    assert(edges%2==0);edges/=2;
    return paint({},{})?3:4;
}

int main(int argc,char**argv){
    assert(argc==2);
    generate();
    for(int i=0;i<int(planes.size());i++)if(planes[i].on.size()>=3){
        auto [a,b,c]=planes[i].normal;
        assert(abs(a)<=32&&abs(b)<=32&&abs(c)<=32);
        lines[a+32][b+32][c+32]=i+1;
    }
    using Sizes=array<int,3>;
    array<int,5> counts{};
    map<Q,Sizes> failed;
    size_t total=0;
    for(auto row:output){
        Q g;copy(row.begin(),row.end(),g.begin());
        int n=0,e=0,t=0;
        int ans=outcome(g,n,e,t);
        counts[ans]++;
        if(ans==4){
            auto result=failed.emplace(canonical(g),Sizes{n,e,t});
            assert((result.first->second==Sizes{n,e,t}));
        }
        if(++total%200000==0)cout<<total<<" checked, "<<failed.size()<<" classes"<<endl;
    }
    assert((counts==array<int,5>{0,1583162,454312,33018,1113}));
    cout<<total<<" distinct metrics, "<<counts[0]+counts[1]+counts[2]
        <<" empty, "<<counts[3]<<" marked, "<<counts[4]<<" unresolved before symmetry"<<endl;
    assert(failed.size()==116);
    ifstream f(argv[1]);assert(f);
    for(int i=0;i<116;i++){
        int index;Q g;Sizes v;string tag;
        assert(f>>index&&i==index);
        for(auto& u:g)assert(f>>u);
        for(auto& u:v)assert(f>>u);
        assert(f>>tag);
        assert(failed.at(g)==v);
        failed.erase(g);
    }
    string extra;
    assert(!(f>>extra)&&f.eof()&&failed.empty());
    cout<<"Exactly 116 classes remain. Check each in the terminal list."<<endl;
}
