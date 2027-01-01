// Validate graph shapes and a fresh exact uncolourability search on the
// order-28 candidate stream. Emit direct parity contradictions where found.
#include <array>
#include <algorithm>
#include <bitset>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <iostream>
#include <vector>
#include <string>
using namespace std;
#ifdef NDEBUG
#error Assertions required
#endif
using M=uint32_t;
constexpr int n=28;
constexpr int cap=n*(n-1);
int id(M x){assert(x);return __builtin_ctz(x);}
int len(M x){return __builtin_popcount(x);}
M bit(int i){return 1u<<i;}
#define LOOP(v,m) for(M v=(m);v;v&=v-1)
struct Parity{
 int variables[32][32][32],scalar[32][32],used,rank;
 int basis[cap+2];
 struct Line{
    bitset<cap+2> terms,proof;
    M code;
 }row[cap+1];
 int allocate(int& x){
   if(!x)x=++used;
   assert(used<=cap);
   return x;
 }
 int volume(int a,int b,int c,bool& s){
   if(a>b){swap(a,b);s=!s;}
   if(b>c){swap(b,c);s=!s;}
   if(a>b){swap(a,b);s=!s;}
   assert(a<b&&b<c);
   return allocate(variables[a][b][c]);
 }
 void run(const M *g){
    memset(basis,0,sizeof(basis));memset(variables,0,sizeof(variables));
    memset(scalar,0,sizeof(scalar));used=rank=0;
    for(int j=0;j<n;++j)LOOP(kk,g[j]&(bit(j)-1)){
       int k=id(kk);
       LOOP(ii,g[j]^bit(k))LOOP(ll,g[k]^bit(j)){
          int i=id(ii),l=id(ll);if(i==l)continue;
          auto& w=row[rank+1];w.terms.reset();w.proof.reset();
          w.code=(i<<15)|(j<<10)|(k<<5)|l;w.proof[rank+1]=true;
          bool f=false;
          w.terms[volume(i,j,k,f)].flip();w.terms[volume(j,k,l,f)].flip();
          w.terms[allocate(scalar[min(i,l)][max(i,l)])].flip();
          w.terms[0]=f;
          for(int c=used;c>=0;--c){
            if(!w.terms[c])continue;
            if(!c){
               emit(w);
               return;
            }
            int p=basis[c];
            if(!p){basis[c]=++rank;break;}
            w.terms^=row[p].terms;w.proof^=row[p].proof;
          }
       }
    }
    cout<<"0\n";
 }
 void emit(const Line& w)const{
    cout<<w.proof.count();
    for(int i=1;i<=rank+1;++i)if(w.proof[i])cout<<' '<<row[i].code;
    cout<<'\n';
 }
} parity;
M A[n],T[n],inc[n];
int nt=0;
bool mark(M remain,M free){
    if(!remain)return true;
    int best=4;M choice=0;
    LOOP(q,remain){
        M options=T[id(q)]&free;
        if(!options)return false;
        if(len(options)<best){choice=options;best=len(choice);}
    }
    LOOP(z,choice){
        int i=id(z);
        if(mark(remain^inc[i],free&~A[i]))return true;
    }
    return false;
}
int main(int argc,char **argv){
    assert(argc==2);ifstream s(argv[1]);assert(s);
    ios_base::sync_with_stdio(false);
    string line;int count=0;
    int hist[32][32]{},deg[32]{};
    auto start=chrono::steady_clock::now();
    while(getline(s,line)){
        ++count;
        assert(line.size()==64&&line[0]==char(n+63));int p=0;nt=0;
        memset(A,0,sizeof(A));memset(inc,0,sizeof(inc));
        for(int j=0;j<n;++j)for(int i=0;i<j;++i,++p){
            int m=line[1+p/6]-63;assert(m>=0&&m<=63);
            if(m&(32>>(p%6))){A[i]|=bit(j);A[j]|=bit(i);}
        }
        for(int i=0;i<n;++i){
            assert(len(A[i])>=3);
            for(int j=0;j<i;++j){
                M common=A[i]&A[j];assert(len(common)<=1);
                if((A[i]&bit(j))&&common&&id(common)<j){
                    assert(nt<n);
                    T[nt]=bit(i)|bit(j)|common;
                    LOOP(u,T[nt])inc[id(u)]|=bit(nt);
                    ++nt;
                }
            }
        }
        int d=0;
        for(M q:inc){assert(q);d=max(d,len(q));}
        int solo=0;
        for(int j=0;j<nt;++j){
            bool alone=true;
            LOOP(w,T[j])if(len(inc[id(w)])>1)alone=false;
            solo+=alone;
        }
        ++hist[nt][solo];++deg[d];
        if(mark(bit(nt)-1,bit(n)-1)){cerr<<"Colourable "<<count<<'\n';return 3;}
        parity.run(A);
        if(count%5000==0){
            cout.flush();assert(cout);
            cerr<<count<<" checked "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"s\n";
        }
    }
    assert(s.eof()&&!s.bad());cout.flush();assert(cout);
    for(int i=0;i<32;++i)for(int j=0;j<32;++j)if(hist[i][j])
       cerr<<"Bases "<<i<<" isolated "<<j<<" count "<<hist[i][j]<<"\n";
    for(int i=0;i<32;++i)if(deg[i])cerr<<"Maximum incidence "<<i<<" count "<<deg[i]<<'\n';
    cerr<<"END "<<count<<" records, all uncolourable\n";
}
