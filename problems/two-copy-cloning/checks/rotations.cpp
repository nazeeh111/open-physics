// Integer row generator for finite rotations of signed Pauli moments.
// variational_direct.py supplies a separate Python reference implementation.
#include <iostream>
#include <vector>
#include <array>
#include <algorithm>
#include <map>
#include <unordered_map>
#include <cstdint>
#include <cassert>
#include <limits>
using U = std::uint64_t;
struct Label {
    int x,y,beg,n;
    int v[9]={};
};
int phasecode[16][16];
int phase(const Label &k) {
    int s=0,r=0;
    for(int j=0;j<k.n;++j){s-=phasecode[r][k.v[j]&15];r^=(k.v[j]&15);}
    return s;
}
// Use big-endian digits with a zero separator, followed by padding.
U raw(const Label &k) {
    U v=(4*k.x+k.y);
    for(int j=0;j<k.beg;j++)v=64*v+k.v[j];
    v*=64;
    for(int j=k.beg;j<k.n;j++)v=64*v+k.v[j];
    return v<<(6*(8-k.n));
}
std::pair<U,int> code(const Label&k,int original) {
    U best=std::numeric_limits<U>::max();
    int sign=0;
    for(int act=0;act<8;act++){
        bool exchange=act&1,position=act&2,reverse=act&4;
        auto id=[&](int i){
            if(exchange)i=3-i;
            return position?(i/2+(i&1)*2):i;
        };
        int x=id(reverse?k.y:k.x),y=id(reverse?k.x:k.y);
        U r=4*x+y;
        if (r>(best>>54))continue;
        int used[2][4]={},size[2]={};
        int residue=0,d=0;
        for(int letter=0;letter<2;letter++){
            bool side=exchange^bool(letter);
            int l=side?k.beg:0, u=side?k.n:k.beg;
            if(letter) r*=64;
            for(int j=l;j<u;++j){
                int w=k.v[reverse?(l+u-1-j):j];
                int g=id(w>>4);
                int p=position?(w%4)*4+(w/4)%4:w%16;
                d-=phasecode[residue][p];residue^=p;
                for(int i=0;i<2;++i){
                    int a=(p>>(2-2*i))&3;
                    if(a&&!used[i][a])used[i][a]=++size[i];
                    g=4*g+used[i][a];
                }
                r=64*r+g;
            }
        }
        int f=original+(reverse?d:-d);
        assert((f&1)==0);
        int sig=f%4==0?1:-1;
        r<<=6*(8-k.n);
        if(r<best){best=r;sign=sig;}
        else if(r==best&&sign!=sig)sign=0;
    }
    return {best,sign};
}
int main(){
    std::ios::sync_with_stdio(false);std::cin.tie(nullptr);
    for(int i=0;i<16;i++)for(int j=0;j<16;j++){
        auto f=[](int a,int b){return (a==2)+(b==2)-((a^b)==2)+2*((a==2||a==3)&&(b==1||b==2));};
        phasecode[i][j]=f(i/4,j/4)+f(i%4,j%4);
    }
    int n; if(!(std::cin>>n) || n<=0 || n>10000000)return 2;
    std::vector<Label>a(n);
    std::unordered_map<U,int> pos;
    pos.reserve(2*n);
    for(int i=0;i<n;i++){
        auto&k=a[i];int len;
        if(!(std::cin>>k.x>>k.y>>k.beg>>len))return 2;
        assert(k.beg>=0&&k.beg<=8&&len>=0&&len<=8);
        k.n=k.beg+len;
        assert(k.n<=8&&k.beg>=0&&len>=0&&k.x>=0&&k.y>=0&&k.x<4&&k.y<4);
        for(int j=0;j<k.n;j++){
            std::cin>>k.v[j];
            assert(k.v[j]>0&&k.v[j]<64&&k.v[j]%16);
        }
        assert(std::cin);
        auto p=raw(k); auto checked=code(k,phase(k));
        assert(checked.first==p&&checked.second==1);
        assert(pos.count(p)==0);pos.emplace(p,i);
    }
    int nr=0;
    for(int i=0;i<n;++i) {
        auto k=a[i];int h=phase(k),r=0;
        for(int j=0;j<k.n;j++)r^=(k.v[j]&15);
        k.v[k.n]=r;
        for(int shift:{2,0})for(int p=1;p<=3;p++) {
            int q=p%3+1;
            int ids[9],m=0,neg=0;
            for(int j=0;j<=k.n;j++) {
                int v=(k.v[j]>>shift)&3;
                if(v==p||v==q){
                    if(v==q)neg|=1<<m;
                    ids[m++]=j;
                }
            }
            assert(m%2==0);
            if(m<4)continue;
            std::map<U,int> row;
            row[raw(k)]+=1<<(m/2);
            for(int mask=0;mask<(1<<m);mask++) {
                if(__builtin_parity((unsigned)mask))continue;
                Label t=k;
                for(int j=0;j<m;j++)if((mask>>j)&1)t.v[ids[j]]^=(p^q)<<shift;
                int x=t.v[t.n];
                for(int j=0;j<t.n;j++)x^=(t.v[j]&15);
                assert(x==0);
                auto a=code(t,h);
                if(a.second)row[a.first]+=__builtin_parity((unsigned)(mask&neg))?a.second:-a.second;
            }
            bool ok=true;
            std::map<int,int> out;
            for(auto z:row)if(z.second){
                auto it=pos.find(z.first);
                if(it==pos.end()){ok=false;break;}
                out[it->second]=z.second;
            }
            if(!ok||out.empty())continue;
            ++nr;std::cout<<i;
            for(auto z:out)std::cout<<" "<<z.first<<" "<<z.second;
            std::cout<<"\n";
        }
    }
    std::cerr<<"labels "<<n<<" finite relations "<<nr<<"\n";
}

