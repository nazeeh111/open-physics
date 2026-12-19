// Exact ordinary squares. Use signed 128-bit arithmetic and compile with -ftrapv.
#include <iostream>
#include <fstream>
#include <vector>
#include <array>
#include <cstdint>
#include <unordered_map>
#include <algorithm>
#include <limits>
#include <cassert>
#include <numeric>
#include <map>
#include <cstdlib>
#ifdef NDEBUG
#error "The proof requires assertion checks"
#endif
using U=uint64_t;
struct Label { int x,y,beg,n,v[9]{}; };
int gr(const Label&k,int l,int u) {
    int r=0;
    for(int i=l;i<u;i++)r^=k.v[i];
    return r&15;
}
bool anti(int i,int j) {return i&&j&&i!=j;}
int pp(int u,int v) {return (anti(u&3,v&3)^anti(u>>2,v>>2))?-1:1;}
int cp(int i) {return (i&1)*2+(i>>1);}
U raw(const Label&k) {
    U r=4*k.x+k.y;
    for(int j=0;j<k.beg;j++)r=64*r+k.v[j];
    r*=64;
    for(int j=k.beg;j<k.n;j++)r=64*r+k.v[j];
    return r<<(6*(8-k.n));
}
std::pair<U,int> code(const Label&k) {
    int a=gr(k,0,k.beg),b=gr(k,k.beg,k.n);
    if(k.x==k.y){
        int m=(k.x>>1?0:12)+(k.x&1?0:3);
        if((k.beg==0&&(b&m))||(k.n==k.beg&&(a&(m^15))))return {0,0};
    }
    int s=pp(a,b),sig=0;U best=std::numeric_limits<U>::max();
    for(int z=0;z<8;z++){
        bool rev=z&1,c=z&2,r=z&4;
        auto id=[&](int p){if(rev)p^=3;return c?cp(p):p;};
        U x=4*id(r?k.y:k.x)+id(r?k.x:k.y);
        if(x>(best>>54))continue;
        int used[2][4]{},h[2]{};
        for(int u=0;u<2;u++){
            bool side=rev^bool(u);
            int l=side?k.beg:0,w=side?k.n:k.beg;
            if(u)x*=64;
            for(int i=l;i<w;i++){
                int f=k.v[r?w+l-1-i:i];
                int y=id(f>>4);
                for(int t=0;t<2;t++){
                    int p=(f>>((1-t)*2))&3;
                    if(p&&!used[t][p])used[t][p]=++h[t];
                }
                int p=used[0][(f>>2)&3],q=used[1][f&3];
                x=64*x+16*y+(c?4*q+p:4*p+q);
            }
        }
        x<<=6*(8-k.n);
        int g=rev^r?s:1;
        if(x<best){best=x;sig=g;}
        else if(x==best&&sig!=g)sig=0;
    }
    return {best,sig};
}

#include <string>
using I=__int128;
struct Word {
    int v[9]{},n=0;
    int charge()const{int w=0;for(int i=0;i<n;i++)w^=v[i];return w&15;}
    void add(int r){
        if(n && (r>>4)==(v[n-1]>>4)){
            r^=v[--n]&15;
            if((r&15)==0)return;
        }
        assert(n<8);v[n++]=r;
    }
    void read(int k,int m,int player){
        const int allow[2][4]={{15,12,3,0},{0,3,12,15}};
        assert(k>=0 && k<=8);
        for(int j=0;j<k;j++){
            int p; std::cin>>p; assert(std::cin&&p>=0&&p<64&&(p&15)&&((p&15)&~allow[player][p>>4])==0);
            if(m)assert(j==0||p/16!=v[j-1]/16);
            v[n++]=p;
        }
    }
};
struct Desc{int x,i,j;Word a,b;};
std::vector<std::array<int,4>> per;
int cor[4][4][6]{};
int weight(int k, const std::array<int,4> &p){
    if(k==0)return 1;
    if(k==1)return 3*(p[1]==1)-1;
    if(k==2)return int(p[2]==1)-int(p[3]==1);
    return (p[1]%3)+1==p[2]?1:-1;
}
void init(){
    std::array<int,4> a{0,1,2,3};
    do{per.push_back(a);}while(std::next_permutation(a.begin()+1,a.end()));
    for(int i=0;i<4;i++)for(int j=0;j<4;j++)for(int h=0;h<6;h++)
        for(auto p:per){
            auto q=p;for(int k=1;k<=3;k++)q[k]=p[per[h][k]];
            cor[i][j][h]+=weight(i,p)*weight(j,q);
        }
}
std::string asdec(I v){
    if(v<0)return "-"+asdec(-v);
    if(!v)return "0";
    std::string s;
    while(v){s.push_back(char('0'+int(v%10)));v/=10;}
    std::reverse(s.begin(),s.end());return s;
}
struct Shift{Desc d;int m;};
using Family=std::array<std::vector<Shift>,16>;
Family build(Desc d){
    Family f;
    for(int i=0;i<4;i++)for(int j=0;j<4;j++){
        std::vector<Shift>&a=f[4*i+j];
        std::map<U,int> ids;
        for(int k=0;k<6;k++)for(int l=0;l<6;l++){
            int m=cor[i][d.i][k]*cor[j][d.j][l];
            if(!m)continue;
            Desc e=d;U key=0;
            for(auto w:{&e.a,&e.b}){
                key*=64;
                for(int r=0;r<w->n;r++){
                    int t=w->v[r];int y=(t&48)+4*per[k][(t>>2)&3]+per[l][t&3];
                    key=64*key+y;w->v[r]=y;
                }
            }
            auto [it,fresh]=ids.emplace(key,(int)a.size());
            if(fresh)a.push_back({e,m});else a[it->second].m+=m;
        }
    }
    return f;
}
Word merge(const Word&a,const Word&b){
    Word q;
    for(int i=a.n-1;i>=0;i--)q.v[q.n++]=a.v[i];
    for(int i=0;i<b.n;i++)q.add(b.v[i]);
    return q;
}
std::pair<U,int> contract(const Desc&u,const Desc&v){
    Word a=merge(u.a,v.a),b=merge(u.b,v.b);
    int x=u.x,y=v.x;
    int sg=pp(u.b.charge(),a.charge());
    int la=(a.n&&a.v[0]/16==x),ra=a.n;
    int lb=0,rb=b.n-(b.n&&b.v[b.n-1]/16==y);
    if(la<ra&&a.v[ra-1]/16==y){
        int e=0;for(int k=lb;k<rb;k++)e^=b.v[k];
        sg*=pp(a.v[--ra]&15,e&15);
    }
    if(lb<rb&&b.v[lb]/16==x){
        int e=0;for(int k=la;k<ra;k++)e^=a.v[k];
        sg*=pp(e&15,b.v[lb++]&15);
    }
    Label z{};z.x=x;z.y=y;
    assert(ra-la+rb-lb<=8);
    for(int i=la;i<ra;i++)z.v[z.n++]=a.v[i];
    z.beg=z.n;
    for(int i=lb;i<rb;i++)z.v[z.n++]=b.v[i];
    auto res=code(z);res.second*=sg;return res;
}
int main(){
    std::ios::sync_with_stdio(false);std::cin.tie(nullptr);
    init();
    int h;std::cin>>h;assert(std::cin&&h>0);
    std::unordered_map<U,int> dict;dict.reserve(h);
    std::vector<I> v(h);
    for(int i=0;i<h;i++){
        Label d{};int m;std::cin>>d.x>>d.y>>d.beg>>m;
        assert(std::cin&&d.x>=0&&d.y>=0&&d.x<4&&d.y<4&&d.beg>=0&&d.beg<=8&&m>=0&&m<=8-d.beg);
        d.n=m+d.beg;
        Word a,b;a.read(d.beg,1,0);b.read(m,1,1);
        for(int j=0;j<d.n;j++)d.v[j]=(j<d.beg?a.v[j]:b.v[j-d.beg]);
        U t=raw(d);
        auto p=code(d);assert(p.first==t&&p.second==1);
        bool ok=dict.emplace(t,i).second;assert(ok);
    }
    int count;std::cin>>count;assert(std::cin&&count>=0);
    for(int blk=0;blk<count;blk++){
        int n,r;std::cin>>n>>r;assert(std::cin&&n>0&&r>0);
        std::vector<Desc>D(n);std::vector<Family>fs(n);
        std::vector<std::vector<int64_t>>F(n,std::vector<int64_t>(r));
        for(int i=0;i<n;i++){
            auto&d=D[i];int a,b;
            std::cin>>d.x>>d.i>>d.j>>a>>b;
            assert(std::cin&&d.x>=0&&d.x<4&&d.i>=0&&d.i<4&&d.j>=0&&d.j<4&&a>=0&&a<=4&&b>=0&&b<=4-a);
            d.a.read(a,1,0);d.b.read(b,1,1);
            fs[i]=build(d);
            for(int64_t&u:F[i])std::cin>>u;
            assert(std::cin);
        }
        std::cerr<<"relative square block "<<blk<<" "<<n<<" x "<<r<<"\n";
        for(int i=0;i<n;i++)for(int j=0;j<=i;j++){
            I z=0;for(int k=0;k<r;k++)z+=I(F[i][k])*F[j][k];
            if(!z)continue;
            z*=i==j?4:8;
            for(const auto&u:fs[j][4*D[i].i+D[i].j]){
                if(!u.m)continue;
                auto p=contract(D[i],u.d);if(!p.second)continue;
                auto it=dict.find(p.first);assert(it!=dict.end());
                v[it->second]+=z*u.m*p.second;
            }
        }
    }
    std::string rest;assert(!(std::cin>>rest));
    for(auto q:v)std::cout<<asdec(q)<<'\n';
}
