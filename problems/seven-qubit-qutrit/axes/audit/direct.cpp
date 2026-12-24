// Second reconstruction, enumerating the actual tableaux words in the row sums.
#include <stdexcept>
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <vector>
#include <numeric>
#include <string>
#include <sstream>
#include <map>
#include <tuple>
#include <unordered_map>
#include <utility>
#include <set>
#ifdef NDEBUG
#error Checks require assertions
#endif
using namespace std;
using I=__int128_t;
using U=__uint128_t;
using L=long long;
using Vec=vector<int>;
using Pair=pair<int,int>;
using Sparse=vector<Pair>;
using Word=array<int,5>;
using Perm=array<int,4>;
struct Hash {size_t operator()(U x)const{
    uint64_t z=uint64_t(x)+(uint64_t(x>>64)*0x9e3779b97f4a7c15ULL);
    z^=z>>30;z*=0xbf58476d1ce4e5b9ULL;z^=z>>27;z*=0x94d049bb133111ebULL;return z^(z>>31);
}};
I mul(I a,I b){I x;if(__builtin_mul_overflow(a,b,&x))throw runtime_error("mul");return x;}
void accum(I &a,I b){if(__builtin_add_overflow(a,b,&a))throw runtime_error("add");}
string str(I a){
    if(a<0)return "-"+str(mul(-1,a));
    if(a<10)return string(1,'0'+a);
    return str(a/10)+char('0'+a%10);
}
I number(){
    string x;cin>>x;assert(cin);I a=0;
    for(char c:x)if(c!='-'){assert(c>='0'&&c<='9');a=mul(a,10);accum(a,c-'0');}
    return (x[0]=='-'?-a:a);
}
template<class T> int sgn(const T& p){
    int a=1;
    for(int i=0;i<p.size();i++)
        for(int j=0;j<i;j++)if(p[j]>p[i])a=-a;
    return a;
}
const Perm unity={0,1,2,3};
vector<Perm> S;
int order(int x,Perm p){
    int y=0;for(int i=0;i<4;i++)if(x>>p[i]&1)y|=1<<i;
    return y;
}
int canon(int t){return min(t,255-t);}
int wt(int x){return __builtin_popcount(unsigned(x));}
int fact(int a){return a<1?1:a*fact(a-1);}
Vec alphabet;
U unit[256];
U key(const Word& w){
    U a=0;
    for(int i:w){assert(unit[i]);a+=unit[i];}
    return a;
}
U change(const Word& w,Perm g,Perm h,bool transpose){
    Word q;
    for(int j=0;j<5;j++){
        int a=w[j]/16,b=w[j]%16;
        if(transpose)swap(a,b);
        q[j]=canon(16*order(a,g)+order(b,h));
    }
    return key(q);
}
unordered_map<U,int,Hash> raw;
vector<Word> words;

using Mat=array<array<int,16>,16>;
array<Mat,14> B;
array<array<Pair,14>,48> actions;
using Matrix14=array<array<int,14>,14>;
array<Matrix14,24> operatorR;
array<array<Matrix14,24>,3> spectator;
int mass[14],bit[14];
int trprod(const Mat&A,const Mat&B){
    int t=0;for(int i=0;i<16;i++)for(int j=0;j<16;j++)t+=A[i][j]*B[i][j];return t;
}
Mat compose(const Mat&A,const Mat&B){
    Mat U={};for(int i=0;i<16;i++)for(int j=0;j<16;j++)for(int k=0;k<16;k++)U[i][j]+=A[i][k]*B[k][j];return U;
}
Mat swapmat(int i,int j){
    Mat V={};
    for(int r=0;r<16;r++){
        int s=(r>>i^r>>j)&1;
        V[r][r]++;V[r][r^(s<<i)^(s<<j)]-=2;
    }
    return V;
}
int reverse4(int i){return order(i,{3,2,1,0});}
void init(){
    Perm id=unity;do{S.push_back(id);}while(next_permutation(id.begin(),id.end()));
    for(int i=0;i<16;i++)B[0][i][i]=1;
    int slot=0;
    for(int i=0;i<4;i++)for(int j=i+1;j<4;j++){
        B[++slot]=swapmat(i,j);
        bit[slot]=j==3;
    }
    for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)for(int k=j+1;k<4;k++){
        auto a=compose(swapmat(i,j),swapmat(i,k));auto b=swapmat(j,k);
        ++slot;
        for(int x=0;x<16;x++)for(int y=0;y<16;y++)B[slot][x][y]=a[x][y]+b[x][y];
        bit[slot]=k==3;
    }
    B[11]=compose(B[1],B[6]);
    B[12]=compose(B[2],B[5]);
    B[13]=compose(B[3],B[4]);
    bit[11]=bit[12]=bit[13]=1;
    for(int h=0;h<14;h++)mass[h]=h<11?trprod(B[h],B[h]):96;
    assert(mass[0]==16&&mass[3]==48&&mass[7]==96);
    // Construct the six actual highest weight vectors, using the opposite bit numbering.
    vector<map<int,int>> F={{{0,1}},{{1,1},{2,-1}},{{4,1},{8,-1}},{{1,1},{2,1},{4,-1},{8,-1}},
        {{5,1},{10,1},{6,-1},{9,-1}},{{5,1},{10,1},{6,1},{9,1},{3,-2},{12,-2}}};
    for(int b=0;b<24;b++){
        Perm g=S[b];
        for(int t=0;t<14;t++){
            Mat Q={},M={};
            for(int i=0;i<16;i++)for(int j=0;j<16;j++){
                Q[order(i,g)][order(j,g)]=B[t][i][j]; M[i][j]=B[t][i][order(j,g)];
            }
            for(int rev=0;rev<=1;rev++){
                if(rev)for(int i=0;i<16;i++)for(int j=0;j<i;j++)swap(Q[i][j],Q[j][i]);
                int count=0;
                for(int a=0;a<14;a++){
                    int v=trprod(B[a],Q);
                    if(abs(v)==trprod(B[a],B[a])){
                        actions[2*b+rev][t]={a,v>0?1:-1};count++;
                    }
                }
                assert(count==1);
            }
            int z=0;for(int i=11;i<14;i++)z+=trprod(B[i],M);
            for(int i=0;i<14;i++){
                int a=trprod(B[i],M)*8-(i>=11?8*z/5:0);
                assert(a%mass[i]==0);
                operatorR[b][i][t]=a/mass[i];
            }
            for(int i=0;i<16;i++)for(int j=0;j<16;j++){
                int x=0;
                for(int a=0;a<14;a++)x+=B[a][i][j]*operatorR[b][a][t];
                assert(x==8*M[i][j]);
            }
            for(int k=0;k<3;k++){
                int r=0,m=(1<<k)-1;
                for(auto startend: {Pair(0,1),Pair(1,4),Pair(4,6)}){
                    auto [l,u]=startend;
                    for(int h=l;h<u;h++)for(int v=l;v<u;v++){
                        int total=0;
                        for(auto [p,x]:F[h])for(auto [q,y]:F[v]){
                            int i=reverse4(p),j=reverse4(q);
                            int d=(~(i^j))&m;
                            total+=x*y*(wt((i^j)&m)%2?-1:1)*M[i^d][j^d];
                        }
                        spectator[k][b][r++][t]=total;
                    }
                }
            }
        }
    }
}
vector<array<int,105>> loc;
vector<Pair> duo;
int which[14][14],use3[105],coef[105];
vector<Sparse> powers[24];
void two(){
    for(int i=0;i<14;i++)for(int j=i;j<14;j++){
        which[i][j]=which[j][i]=duo.size();
        duo.emplace_back(i,j);
    }
    for(int a=0;a<24;a++)for(auto [i,j]:duo){
        map<int,int> h;
        for(int r=0;r<14;r++)for(int s=0;s<14;s++)
            h[which[r][s]]+=operatorR[a][i][r]*operatorR[a][j][s];
        Sparse z;
        for(auto [b,x]:h)if(x)z.emplace_back(b,x);
        powers[a].push_back(z);
    }
    for(int v=0;v<105;v++){
        auto [i,j]=duo[v];
        use3[v]=bit[i]+bit[j];
        coef[v]=use3[v]?-3:1;
        // Swapping slots 2 and 3 interchanges the two support tests.
        if(bit[actions[2][i].first]||bit[actions[2][j].first])coef[v]*=-3;
    }
}

struct Rep{int i,t;long long n,tr;};
vector<Rep> rep;
void allt(Word&w,int pos,int j,int x){
    if(pos==4){
        if(x>=w[3]&&unit[x]){
            w[4]=x;raw[key(w)]=words.size();words.push_back(w);
        }
        return;
    }
    for(int k=j;k<35;k++){w[pos]=alphabet[k];allt(w,pos+1,k,x^w[pos]);}
}
void orbits(){
    for(int i=0;i<128;i++)if(wt(i/16)==wt(i%16)){
        unit[i]=unit[255-i]=U(1)<<(3*alphabet.size());
        alphabet.push_back(i);
    }
    Word w={};allt(w,0,0,0);
    loc.resize(words.size());
    vector<bool> seen(words.size());
    for(int v=0;v<words.size();v++)if(!seen[v]){
        const auto& z=words[v];int x[48],den=1;
        for(int i=0,n=0;i<5;i++){n=(i&&z[i]==z[i-1]?n+1:1);den*=n;}
        for(int i=0;i<48;i++){
            x[i]=raw.at(change(z,S[i/2],S[i/2],i%2));seen[x[i]]=true;
        }
        for(int h=0;h<105;h++){
            if(loc[v][h])continue;
            map<Pair,int> orbit;bool ok=true;
            for(int a=0;a<48;a++){
                auto [b,c]=duo[h];
                auto [l,u]=actions[a][b];auto [r,vv]=actions[a][c];
                int s=u*vv;Pair q={x[a],which[l][r]};
                if(orbit.count(q)&&orbit.at(q)!=s)ok=false;
                orbit[q]=s;
            }
            if(!ok)continue;
            assert(orbit.begin()->first==Pair(v,h));
            auto [l,r]=duo[h];
            long long n=32LL*120*orbit.size()*(1+(l!=r))/den;
            rep.push_back({v,h,n*mass[l]*mass[r],(!h&&all_of(z.begin(),z.end(),[](int g){return g%17==0;}))?256*n:0});
            for(auto [q,a]:orbit)loc[q.first][q.second]=a*int(rep.size());
        }
    }
    cerr<<"spectator and marked orbit counts "<<rep.size()<<" "<<words.size()<<endl;
    assert(words.size()==9102&&rep.size()==23637);
}
map<Sparse,set<int>> kl;
Sparse norm(map<int,int>&r){
    int v=0;Sparse x;
    for(auto [i,t]:r)if(t){v=gcd(v,t);x.emplace_back(i,t);}
    if(!v)return {};
    if(x[0].second<0)v=-v;
    for(auto &q:x)q.second/=v;
    return x;
}
void complete(Word&w,int k){
    vector<Pair> v;
    for(int t=0;t<(1<<(5-k));t++){
        int p=0;Word z;
        for(int i=0;i<5;i++){
            int a=w[i]/16,b=w[i]%16;
            if(wt(a)==wt(b)){if((t>>i)&1)a|=8,b|=8;}
            else if(wt(a)<wt(b))a|=8;
            else b|=8;
            p^=16*a+b;
            z[i]=canon(16*a+b);
        }
        if(p==0)v.emplace_back(t,raw.at(key(z)));
    }
    for(int m=0;m<32;m++)if(k+wt(m)<=2){
        map<int,int> h;
        for(auto [t,i]:v)h[i]+=wt(t&m)%2?-1:1;
        Sparse r=norm(h);
        if(r.empty())continue;
        int size=k+wt(m);
        kl[r].insert(size);
    }
}
void gen(Word&w,int i,int k,int off,int par){
    if(i==5){if(!par)complete(w,k);return;}
    if(i==5-k)off=0;
    for(int a=off;a<32;a++){
        int u=a/8,v=a%8;
        if(abs(wt(u)-wt(v))!=int(i>=5-k))continue;
        w[i]=16*u+v;gen(w,i+1,k,a,par^w[i]);
    }
}
vector<Sparse> eqs;
set<Sparse> seen;
void insert(map<int,int>&row){
    Sparse r=norm(row);if(!r.empty()&&seen.insert(r).second)eqs.push_back(r);
}
void add(map<int,int>&row,int q,int x){if(q)row[abs(q)-1]+=q>0?x:-x;}
void equations(){
    Word w;gen(w,0,0,0,0);gen(w,0,2,0,0);
    assert((S[1]==Perm{0,1,3,2}));
    for(const auto& e:kl)for(int t=0;t<105;t++)if(use3[t]+*e.second.begin()<=2){
        map<int,int> q;
        for(auto [i,v]:e.first){
            int j=raw.at(change(words[i],unity,S[1],false));
            add(q,loc[i][t],-64*v);
            for(auto [b,s]:powers[1][t])add(q,loc[j][b],3*v*s);
        }
        insert(q);
    }
    cerr<<"ordinary equations "<<eqs.size()<<endl;
    for(auto e:rep){
        map<int,int> q;
        for(int a=0;a<24;a++){
            int j=raw.at(change(words[e.i],unity,S[a],false));
            for(auto [b,s]:powers[a][e.t])add(q,loc[j][b],sgn(S[a])*s);
        }
        insert(q);
    }
    cerr<<"with alternating "<<eqs.size()<<endl;
    for(int j=0;j<words.size();j++){
        bool keep=true;
        for(int a:words[j]){
            int x=(a&204);
            if(x!=0&&x!=204)keep=false;
        }
        if(!keep)continue;
        for(int a=0;a<105;a++){
            map<int,int> q;
            add(q,loc[j][a],64*coef[a]);
            for(auto [b,s]:powers[1][a])add(q,loc[j][b],-coef[b]*s);
            insert(q);
        }
    }
    cerr<<"with residual "<<eqs.size()<<endl;
    for(const auto& e:kl)for(int t=0;t<105;t++){
        bool take=false;
        for(int d:e.second)if(d+use3[t]>=1&&d+use3[t]<=2)take=true;
        if(take){
            map<int,int> q;
            for(auto [j,v]:e.first)add(q,loc[j][t],v);
            insert(q);
        }
    }
    cerr<<"all equations "<<eqs.size()<<endl;
}
int X[2][4]={{1,2,4,8},{3,5,6,0}};
struct Tab{
    vector<Vec> rows;
    vector<pair<Vec,int>> sym,alt;
    int charge;
};
struct Partition{
    Vec shape;
    vector<Tab> T;
    void fill(vector<Vec> &rows,int r,int c,int bit) {
        if(r==shape.size()){
            Tab t;t.rows=rows;t.charge=bit;
            Vec in;
            vector<Vec> v=rows;
            permutations(t,v,0);
            T.push_back(std::move(t));return;
        }
        if(c==shape[r]){fill(rows,r+1,0,bit);return;}
        int start=max(c?rows[r][c-1]:0,r?rows[r-1][c]+1:0);
        for(int j=start;j<shape.size();j++){
            rows[r][c]=j;
            fill(rows,r,c+1,bit^X[shape.size()==3][j]);
        }
    }
    Partition(Vec t):shape(t){
        vector<Vec>v;
        for(int n:t)v.emplace_back(n,0);
        fill(v,0,0,0);
    }
    void permutations(Tab& t,vector<Vec>&v,int i){
        if(i<v.size()){
            do{permutations(t,v,i+1);}while(next_permutation(v[i].begin(),v[i].end()));
            return;
        }
        Vec x;
        for(int j=0;j<shape[0];j++){
            int mask=0;
            for(auto &q:v)if(j<q.size()){
                if(mask>>q[j]&1)return;
                x.push_back(q[j]);mask|=1<<q[j];
            }
        }
        t.sym.emplace_back(x,1);alt(t,x,0,0,1);
    }
    void alt(Tab &t,Vec &a,int j,int i,int v){
        if(j==shape[0]){t.alt.emplace_back(a,v);return;}
        int n=0;
        for(int s:shape)n+=s>j;
        if(n==1){t.alt.emplace_back(a,v);return;}
        Vec orig(a.begin()+i,a.begin()+i+n);
        Vec x=orig;
        sort(x.begin(),x.end());
        int z=v*sgn(orig);
        do{
            copy(x.begin(),x.end(),a.begin()+i);
            alt(t,a,j+1,i+n,z*sgn(x));
        }while(next_permutation(x.begin(),x.end()));
        copy(orig.begin(),orig.end(),a.begin()+i);
    }
};
using Poly=vector<pair<U,L>>;
struct Emitter{
    int k,b;
    vector<Vec> shape;
    vector<Partition> p;
    vector<array<int,3>> states;
    map<tuple<int,int,int>,Poly> cache;
    U sym(int a,int c){
        int m=(1<<k)-1;
        int r=((~c)&m)|(a&~m),s=((~a)&m)|(c&~m);
        assert(unit[r*16+s]);return unit[r*16+s];
    }
    Emitter(int n):k(n){
        b=5;
        for(int j=0;j<3;j++){
            Vec z(j?3:4);
            for(int &x:z){cin>>x;b-=x;}
            shape.push_back(z);p.emplace_back(z);
        }
        assert(b>=0);
        for(int i=0;i<p[0].T.size();i++)for(int j=0;j<p[1].T.size();j++)for(int l=0;l<p[2].T.size();l++){
            int a=p[0].T[i].charge^p[1].T[j].charge^p[2].T[l].charge;
            if(a==((1<<k)-1)||a==15-((1<<k)-1))states.push_back({i,j,l});
        }
    }
    const Poly& term(int h,int r,int s){
        auto tag=make_tuple(h,r,s);
        auto it=cache.find(tag);
        if(it!=cache.end())return it->second;
        const auto &T=p[h].T;
        map<U,L> P;
        // The signs on one side may be absorbed by a simultaneous
        // permutation in each column. Equal entries cancel there.
        for(const auto &u:T[r].sym)for(const auto &v:T[s].alt){
            U packed=0;
            for(int j=0;j<u.first.size();j++){
                int c=4*u.first[j]+v.first[j];
                packed+=U(1)<<(3*c);
            }
            P[packed]+=v.second;
        }
        map<U,L> Y;
        for(auto [z,val]:P)if(val){
            Poly a={{0,val}};
            for(int m=0;m<16;m++)for(int t=0;t<int((z>>(3*m))&7);t++){
                int x=X[h!=0][m/4],y=X[h!=0][m%4];
                int l=a.size();
                for(int j=0;j<l;j++){
                    auto [id,c]=a[j];
                    if(h)a.emplace_back(id+sym(x,15-y),c*(h==1?1:-1));
                    a[j].first=id+sym(x,y);
                }
            }
            for(auto [x,u]:a)Y[x]+=u;
        }
        Poly q;
        for(auto [w,a]:Y)if(a)q.emplace_back(w,a);
        return cache.emplace(tag,std::move(q)).first->second;
    }

    void use(vector<array<I,196>>&out,int s,int t){
        int size[3]={1,3,2},off[3]={0,1,10};
        int d=size[s]*size[t];
        int n,r;cin>>n>>r;assert(n==states.size()*d&&r>0);
        vector<vector<L>>V(n,vector<L>(r));
        for(int a=0;a<r;a++)for(auto& row:V)cin>>row[a];
        assert(cin);U base=sym(0,0)*b;
        for(int i=0;i<states.size();i++)for(int j=0;j<states.size();j++){
            const auto&A=term(0,states[i][0],states[j][0]);
            const auto&B=term(1,states[i][1],states[j][1]);
            const auto&C=term(2,states[i][2],states[j][2]);
            vector<pair<int,I>> G;
            for(int h=0;h<d;h++)for(int v=0;v<d;v++){
                I x=0;for(int a=0;a<r;a++)accum(x,mul(V[d*i+h][a],V[d*j+v][a]));
                int u1=off[s]+(h/size[t])*size[s]+v/size[t];
                int u2=off[t]+(h%size[t])*size[t]+v%size[t];
                if(x)G.emplace_back(14*u1+u2,x);
            }
            for(auto [m,x]:A)for(auto [n,y]:B)for(auto [p,z]:C){
                auto f=raw.find(base+m+n+p);
                if(f!=raw.end()){
                    auto &dest=out[f->second];
                    I t=mul(x,mul(y,z));for(auto [idx,a]:G)accum(dest[idx],mul(a,t));
                }
            }
        }
    }
};
int main(int argc,char**argv){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    init();two();orbits();equations();
    if(argc>1&&string(argv[1])=="check"){
        for(auto&x:eqs){
            for(auto [i,t]:x)cout<<i<<","<<t<<" ";
            cout<<"\n";
        }
        return 0;
    }
    vector<I>total(rep.size());
    I neg=number();
    for(int i=0;i<rep.size();i++)accum(total[i],mul(neg,rep[i].tr));
    int n;cin>>n;assert(n==eqs.size());
    for(auto &x:eqs){
        I v=number();
        for(auto [i,t]:x)accum(total[i],mul(v,t));
    }
    for(int j=0;j<6;j++){
        int k,r;cin>>k>>r;
        vector<Pair> acts;
        for(int c=0;c<r;c++){
            Perm g;int w;for(auto &x:g)cin>>x;
            cin>>w;
            int p=find(S.begin(),S.end(),g)-S.begin();assert(p<24);
            acts.emplace_back(p,w);
        }
        int count;cin>>count;
        vector<array<I,196>> terms(words.size());
        for(int c=0;c<count;c++){
            int s,t;cin>>s>>t;assert(0<=s&&s<=t&&t<=2);
            Emitter emit(k);emit.use(terms,s,t);
        }
        for(int a=0;a<words.size();a++){
            auto &z=terms[a];if(all_of(z.begin(),z.end(),[](I a){return !a;}))continue;
            for(auto [h,v]:acts){
                int p=raw.at(change(words[a],unity,S[h],false));
                const auto& M=spectator[k][h];
                I contracted[14][14]={};
                for(int i=0;i<14;i++)for(int x=0;x<14;x++)if(z[14*i+x]){
                    for(int y=0;y<14;y++)if(M[x][y])
                        accum(contracted[i][y],mul(z[14*i+x],M[x][y]));
                }
                for(int i=0;i<14;i++)for(int x=0;x<14;x++)if(contracted[i][x]){
                    for(int y=0;y<14;y++)if(M[i][y]){
                        int l=loc[p][which[x][y]];
                        if(l)accum(total[abs(l)-1],mul(contracted[i][x],(l>0?v:-v)*M[i][y]));
                    }
                }
            }
        }
        cerr<<"form "<<j<<" "<<count<<" blocks"<<endl;
    }
    string q;assert(!(cin>>q));
    for(int i=0;i<rep.size();i++)cout<<str(total[i])<<" "<<rep[i].n<<"\n";
}
