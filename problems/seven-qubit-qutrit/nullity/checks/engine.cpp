// Exact homogeneous equations. Unrepresentably large combinations are skipped.
#include <algorithm>
#include <cstdint>
#include <vector>
#include <numeric>
#include <tuple>
#include <cstdio>
#include <cstdlib>
#include <cassert>
using namespace std;
using I = long long;
using L = __int128;
const I BOUND = 1LL<<55;
using R=vector<pair<int,I>>;
static L absv(L u) {return u<0?-u:u;}
static L gg(L a,L b) {
    a=absv(a); b=absv(b);
    if (a<((L)1<<62)&&b<((L)1<<62))return gcd(I(a),I(b));
    while(b){L r=a%b;a=b;b=r;}
    return a;
}
// Stream of integer choices consumed by proof.cpp. No transformed rows.
static vector<I> events;
extern "C" const I* certificate(I *len) {
    *len=I(events.size());
    static I dummy=0;
    return events.empty()?&dummy:events.data();
}
static void null_vector(int f,const R&v) {
    events.insert(events.end(),{-2,f,I(v.size())});
    for(auto [i,w]:v) events.insert(events.end(),{i,w});
}

struct System {
    int n,used=0,skip=0,maxL=0;
    I ops=0;
    vector<int> occ,prior,seq;
    vector<R> basis;
    vector<pair<int,L>> cache;
    System(int nn):n(nn),occ(n),prior(n,n),seq(),basis(n){}
    bool apply(R &a,int p,I v) {
        const R &b=basis[p];
        auto u=lower_bound(b.begin(),b.end(),make_pair(p,-BOUND));
        assert(u!=b.end()&&u->first==p);
        I x=u->second,d=gcd(v,x);
        assert(d>0);x/=d;v/=d;
        cache.clear();
        size_t i=0,j=0;
        int ia,ib,k;
        L cm=0;
        while(i<a.size()||j<b.size()){
            ia=i<a.size()?a[i].first:n; ib=j<b.size()?b[j].first:n;
            k=min(ia,ib); L y=0;
            if(ia==k)y+=L(a[i++].second)*x;
            if(ib==k)y-=L(b[j++].second)*v;
            if(!y)continue;
            if(cm!=1)cm=gg(cm,y);
            cache.emplace_back(k,y);
        }
        ++ops;
        if(cache.empty()){a.clear();return true;}
        if(cache.size()>1800||ops>25000000)return false;
        for(auto [k,t]:cache)if(absv(t)>BOUND && absv(t)/cm>BOUND)return false;
        a.clear();a.reserve(cache.size());
        for(auto [k,t]:cache)a.emplace_back(k,I(cm==1?t:t/cm));
        return true;
    }
    bool reduce(R &row) {
        while(!row.empty()){
            int ord=n, k=-1;I val=0;
            for(auto [i,t]:row)if(prior[i]<ord){
                ord=prior[i];k=i;val=t;
            }
            if(k<0)break;
            if(!apply(row,k,val))return false;
        }
        return true;
    }
    bool add(R &row,int source){
        if(!reduce(row)){++skip;return false;}
        if(row.empty())return false;
        int p=-1;
        tuple<int,I,int> m{2000000000,0,-1};
        for(auto [i,t]:row)if(tuple<int,I,int>{occ[i],abs(t),i}<m){
            p=i;m={occ[i],abs(t),i};
        }
        assert(p>=0 && prior[p]==n);
        prior[p]=used++;seq.push_back(p);
        maxL=max(maxL,int(row.size()));
        if(source<0)events.insert(events.end(),{-3,-1-source,p});
        else events.insert(events.end(),{source,p});
        basis[p].swap(row);
        return true;
    }
    void shorten(){
        for(int j=used-1;j>=0;--j){
            int i=seq[j]; R &r=basis[i];
            if(r.size()==1)continue;
            int times=0;
            while(!r.empty()) {
                int k=-1,end=n;I x=0;
                for(auto [f,t]:r)if(f!=i&&prior[f]<end){
                    k=f;end=prior[f];x=t;
                }
                if(k<0)break;
                if(!apply(r,k,x)){++skip;break;}
                ++times;
            }
            assert(!r.empty());
            if(times)events.insert(events.end(),{-1,i,times});
        }
    }
    int forced(R &v){
        if(!reduce(v))return -1;
        return (int)v.empty();
    }
};
#include <set>
#include <array>
#include <map>
using IV=vector<int>;
struct Dyn: System {
    vector<std::set<int>> touch;
    vector<R> eq;
    vector<int> weight;
    set<pair<int,int>> active;
    long long work=0;
    Dyn(int n):System(n),touch(n),weight(n){}
    void attach(int j) {
        R &v=eq[j];if(v.empty())return;
        active.emplace(int(v.size()),j);
        for(auto [f,k]:v)touch[f].insert(j);
    }
    void remove(int j) {
        R &v=eq[j];
        active.erase(make_pair(int(v.size()),j));
        for(auto [f,k]:v)touch[f].erase(j);
    }
    void eliminate(int variant) {
        for(int j=0;j<int(eq.size());j++)attach(j);
        while(!active.empty()){
            int j=-1,p=-1;tuple<I,I,I> best{1LL<<61,0,0};
            int tries=active.begin()->first<=2?1:((variant&1)?18:3);
            for(auto [l,u]:active){
                for(auto [i,t]:eq[u]){
                    int d=int(touch[i].size());
                    I cost=I(d-1)*(l-1);
                    I a=abs(t);
                    I plus=(variant&4)?((a>1)*l*4+(a>=16)*l*8):0;
                    I penalty=(variant&2)?weight[i]*20000:weight[i]*l;
                    if(l==1){penalty=0;plus=0;}
                    tuple<I,I,I> b{cost+plus+penalty,a,i};
                    if(b<best){best=b;j=u;p=i;}
                }
                if(--tries==0)break;
            }
            assert(j>=0&&p>=0&&prior[p]==n);
            remove(j);
            events.insert(events.end(),{j,p});
            R &b=basis[p];b.swap(eq[j]);prior[p]=used++;seq.push_back(p);maxL=max(maxL,int(b.size()));
            while(!touch[p].empty()){
                int u=*touch[p].begin();
                remove(u);
                R &v=eq[u];
                I c=lower_bound(v.begin(),v.end(),make_pair(p,-BOUND))->second;
                work+=v.size()+b.size();
                if(!apply(v,p,c)||v.size()>1400||work>45000000){++skip;v.clear();}
                else attach(u);
            }
        }
    }
    bool rowsv(int j,int f,int d,const R&v){
        R r;
        for(auto [k,y]:v){
            assert(k<d);
            int z=f+(k>j?k*(k+1)/2+j:j*(j+1)/2+k);
            r.emplace_back(z,y);
        }
        return add(r,-1-j);
    }
    bool squared(int f,int d,const R&v) {
        R u;
        for(auto [j,a]:v){
            assert(j<d&&abs(a)<1000000);
            for(auto [k,b]:v) {
                if(k>j)break;
                u.emplace_back(f+j*(j+1)/2+k,a*b*(1+(k!=j)));
            }
        }
        return forced(u)==1;
    }
};
extern "C" int solve(int n,int neq,int ntests,const I *arr,int *answers,I *stats,int steps){
    if(n<=0||n>100000)return -2;
    events.clear(); Dyn A(n);A.eq.resize(neq);
    vector<R> extra(ntests);
    auto parse=[&](R &v){
        int len=int(*arr++),last=-1;
        for(int j=0;j<len;j++){
            int i=int(*arr++);I x=*arr++;
            assert(i>last&&i>=0&&i<n&&x&&absv(x)<=BOUND);
            last=i;v.emplace_back(i,x);
        }
    };
    for(auto &v:A.eq)parse(v);
    for(auto &v:extra)parse(v);

    // For each PSD block, try coordinate directions first.
    int d=int(*arr++);
    vector<tuple<int,int,int>> bands;
    for(int i=0;i<d;i++){
        int f=int(*arr++),u=int(*arr++);
        assert(f>=0&&u>0&&u<500&&f+u*(u+1)/2<=n);
        for(int j=0;j<u;j++){
            bands.emplace_back(f,u,j);
            int diag=f+j*(j+1)/2+j;
            A.occ[diag]+=500000;
            A.weight[diag]=2;
        }
    }
    int variant=int(*arr++);
    int count=int(*arr++);
    vector<tuple<int,int,R>> squares;
    for(int j=0;j<count;j++){
        int f=int(*arr++),k=int(*arr++);assert(f>=0&&k>0&&f+k*(k+1)/2<=n);
        R v;parse(v);
        squares.emplace_back(f,k,std::move(v));
    }
    assert(*arr==7113);

    if(variant<0){
        vector<int> order(neq);
        iota(order.begin(),order.end(),0);
        for(auto &row:A.eq)for(auto [j,t]:row)A.occ[j]++;
        stable_sort(order.begin(),order.end(),[&](int a,int b){return A.eq[a].size()<A.eq[b].size();});
        for(int j:order)A.add(A.eq[j],j);
    }else A.eliminate(variant);
    stats[0]=A.used;
    for(int k=0;k<steps;k++){
        int before=A.used;
        A.shorten();
        for(auto &[f,u,j]:bands)if(j>=0){
            R r{{f+j*(j+1)/2+j,1}};
            if(A.forced(r)!=1)continue;
            null_vector(f,{{j,1}});
            for(int a=0;a<=u;a++){
                int i=a==0?j:a-1;
                if(a>0 && i==j)continue;
                R v{{f+max(i,j)*(max(i,j)+1)/2+min(i,j),1}};
                A.add(v,-1-i);
            }
            j=-1;
        }
        for(auto &[f,u,v]:squares)if(!v.empty()){
            if(!A.squared(f,u,v))continue;
            null_vector(f,v);
            for(int j=0;j<u;j++)A.rowsv(j,f,u,v);
            v.clear();
        }
        if(A.used==before)break;
    }
    for(int j=0;j<ntests;j++)answers[j]=A.forced(extra[j]);
    stats[1]=A.used;stats[2]=A.ops;stats[3]=A.maxL;stats[4]=A.skip;stats[5]=A.work;
    return 0;
}


// Generate the homogeneous equations in the marked minor basis.
struct G {
    int n=0;
    vector<int> D;
    map<int,vector<int>> A;
    map<int,int> offsets;
    map<int,vector<pair<int,int>>> X,F,E;
    map<int,vector<pair<int,int>>> rep;
    vector<int> zero;
    map<pair<int,int>,array<R,16>> ids;
    map<int,int> rel;
    set<R> visited;
    vector<R> rows;
    R terms;
    using PI=pair<int,int>;
    int sign(int x){return __builtin_parity(x)?-1:1;}
    void encode(const I*b) {
        n=int(*b++);assert(n>0&&n<1000000);
        int cells=int(*b++);
        while(cells--){
            int f=int(*b++);D.push_back(f);
            int nb=int(*b++);
            while(nb--){
                int g=int(*b++);A[f].push_back(g);
                if(f>g)continue;
                int h=f^g;X[h].emplace_back(f,g);
                offsets[h]=int(*b++);
                for(int r=0;r<16;r++){
                    int k=int(*b++);
                    while(k--){
                        int j=int(*b++);I y=*b++;
                        assert(j>=0&&j<2000&&absv(y)<10000);
                        ids[{f,g}][r].emplace_back(j,y);
                        if(f<g)ids[{g,f}][4*(r%4)+r/4].emplace_back(j,-y);
                    }
                }
            }
        }
        int e=int(*b++);
        while(e--){
            int h=int(*b++),z=int(*b++),k=int(*b++);
            if(h)E[h].emplace_back(z,k);
            else rep[k].emplace_back(z,0);
        }
        int z=int(*b++);
        while(z--)zero.push_back(int(*b++));
        for(int j=0;j<256;j++)rel[j]=int(*b++);
        assert(*b==8000001);
        for(int h=0;h<128;h++){
            for(int f:D)if((f^h)>=f && A.count(f^h))F[h].emplace_back(f,f^h);
        }
    }
    bool drop(int k){return find(zero.begin(),zero.end(),k)!=zero.end();}
    bool has(int f,int g){auto &v=A[f];return find(v.begin(),v.end(),g)!=v.end();}
    void T(int f,int g,int u,int v,int p,int q,int i,int j,I val){
        if(!val)return;
        auto a=ids.find({f,g}),b=ids.find({p,q});
        if(a==ids.end()||b==ids.end())return;
        assert((f^g)==(p^q));
        int t=offsets[f^g];
        for(auto [k,x]:a->second[4*u+v])for(auto [l,y]:b->second[4*i+j]){
            int m=max(k,l),r=t+m*(m+1)/2+min(k,l);
            assert(r>=0&&r<n);terms.emplace_back(r,val*x*y);
        }
    }
    R normalized(){
        sort(terms.begin(),terms.end());
        R v;
        for(auto [i,c]:terms){
            if(!v.empty() && v.back().first==i)v.back().second+=c;
            else v.emplace_back(i,c);
        }
        terms.clear();
        v.erase(remove_if(v.begin(),v.end(),[](auto r){return !r.second;}),v.end());
        return v;
    }
    void flush(){
        R v=normalized();
        if(v.empty())return;
        I d=0;for(auto x:v)d=gcd(x.second,d);
        if(v[0].second<0)d=-d;
        for(auto &x:v)x.second/=d;
        if(visited.insert(v).second)rows.push_back(std::move(v));
    }
    void off(){
        for(auto &hz:E){
            int h=hz.first;
            for(auto [f,p]:F[h]){
                vector<int> cells;
                for(int g:A[f])if(has(p,g^h))cells.push_back(g);
                if(cells.empty())continue;
                for(auto [z,k]:hz.second){
                    int x=k&3,t=k>>2;
                    for(int a=0;a<4;a++)for(int d=0;d<4;d++){
                        for(int g:cells)for(int v=0;v<4;v++)
                            T(f,g,v,a,p,g^h,v^d,a^x,sign(z&g)*sign(t&v));
                        flush();
                    }
                }
            }
        }
    }
    void on(){
        for(auto &e:rep){
            int k=e.first,x=k&3,t=k>>2;
            for(int f:D)for(auto [z,q]:e.second){
                if(drop(k)){
                    for(int a=0;a<4;a++)for(int d=0;d<4;d++){
                        for(int g:A[f])for(int v=0;v<4;v++)
                            T(f,g,v,a,f,g,v^d,a^x,sign(z&g)*sign(t&v));
                        flush();
                    }
                }
                for(int g:A[f])for(int u=0;u<4;u++)for(int v=0;v<4;v++){
                    T(f,g,u,v,f,g,u^x,v^x,sign(z&g)*sign(t&(u^v)));
                    T(f,g,u,v,f,g,u^x,v,-sign(t&(v^x)));
                }
                flush();
            }
        }
    }
    void zeros(){
        for(int j:zero)for(auto &b:X){
            int x=j&3,z=j>>2;
            auto &group=b.second;
            for(size_t i=0;i<group.size();i++){
                auto [f,r]=group[i];
                for(size_t l=i;l<group.size();l++){
                    auto [p,s]=group[l];
                    for(int u=0;u<4;u++)for(int v=0;v<4;v++)for(int d=0;d<4;d++){
                        for(int w=0;w<4;w++){
                            int q=w^u^v;
                            T(f,r,u^q,v^q,p,s,d^q,u^v^d^x^q,sign(w&z));
                        }
                        flush();
                    }
                }
            }
        }
    }
    void products(){
        for(auto &e:rep){
            int k=e.first,h=k&3,t=k>>2;
            if(drop(k))continue;
            for(int l=1;l<16;l++){
                if(drop(l))continue;
                int x=l&3,w=l>>2,m=k^l,a=m&3,d=m>>2,c=rel[16*k+l];
                if(c==2&&e.second.size()==1)continue;
                for(int f:D){
                    R save;bool first=true;
                    for(auto [z,j]:e.second){
                        for(int g:A[f])for(int u=0;u<4;u++)for(int v=0;v<4;v++){
                            T(f,g,u,v,f,g,u^a,v^h,sign(z&g)*sign(t&v)*sign(d&u)*sign(w&(u^v^x)));
                            if(c!=2&&c)T(f,g,u,v,f,g,u^a,v,-c*sign(d&(v^a)));
                        }
                        if(c==2){
                            if(first){save=normalized();first=false;continue;}
                            for(auto [i,v]:save)terms.emplace_back(i,-v);
                        }
                        flush();
                    }
                }
            }
        }
    }
};
static vector<I> flat;
extern "C" const I *prepare(const I*b,I *meta) {
    G g;
    g.encode(b);g.off();g.on();g.zeros();g.products();
    flat.clear();
    for(auto &r:g.rows){
        flat.push_back(r.size());
        for(auto [i,c]:r){flat.push_back(i);flat.push_back(c);}
    }
    meta[0]=g.rows.size();meta[1]=flat.size();
    return flat.data();
}
