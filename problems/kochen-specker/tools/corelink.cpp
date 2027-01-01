// Cross-check precisely which verified connected structures have every
// vertex in at least two bases. Recompute the path parity test independently
// using separate sign variables for scalar products and sorted determinants.
#include "bind.hpp"
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstring>
#include <vector>
#include <string>
#include <fstream>
#include <iostream>
using namespace std;
#ifdef NDEBUG
#error Assertions required
#endif
using U=uint64_t;
using M=uint32_t;
static M b(int j){return 1u<<j;}
static int id(M x){return __builtin_ctz(x);}
#define LOOP(t,v) for(M t=(v);t;t&=t-1)
struct Signs{
 // No more than 325 endpoint pairs and 325 distinct fan volumes.
 U rows[652][11];
 int names[26*26*26];
 bool used[652];int fresh;
 int volume(int a,int b,int c,int& sign){
   if(a>b){sign^=1;swap(a,b);}
   if(b>c){sign^=1;swap(b,c);}
   if(a>b){sign^=1;swap(a,b);}
   assert(a<b&&b<c);
   int& k=names[(a*26+b)*26+c];if(k==0)k=++fresh;
   assert(k<=650);return k;
 }
 bool contradiction(int n,const M*g){
    memset(used,0,sizeof used);memset(names,0,sizeof names);fresh=n*(n-1)/2;
    for(int j=0;j<n;++j)LOOP(y,g[j]){
      int k=id(y);if(k<=j)continue;
      LOOP(x,g[j]^b(k))LOOP(z,g[k]^b(j)){
        int i=id(x),l=id(z);
        if(i==l)continue;
        int sign=0;
        int v=volume(i,j,k,sign),w=volume(j,k,l,sign);
        int d=1+min(i,l)+max(i,l)*(max(i,l)-1)/2;
        U r[11]={};r[0]=sign;
        for(int s:{v,w,d})r[s/64]^=U(1)<<(s%64);
        for(int u=fresh/64;u>=0;--u){
          while(r[u]){
            int col=u*64+63-__builtin_clzll(r[u]);
            if(!col)return true;
            if(!used[col]){
              used[col]=true;memcpy(rows[col],r,(u+1)*sizeof(U));u=-1;break;
            }
            for(int h=0;h<=u;++h)r[h]^=rows[col][h];
          }
        }
      }
    }
    return false;
 }
} solver;
string encode(int n,const M* g){
  string s(1,char(n+63));
  string bits;
  for(int j=0;j<n;++j)for(int i=0;i<j;++i)bits+=(g[i]&b(j))?'1':'0';
  while(bits.size()%6)bits+='0';
  for(size_t i=0;i<bits.size();i+=6)s+=char(63+stoi(bits.substr(i,6),nullptr,2));
  return s;
}
int main(int argc,char**argv){
 assert(argc==6);
 int lo=atoi(argv[1]),hi=atoi(argv[2]);assert(lo>=3&&lo<=hi&&hi<=26);
 Inventory input;input.load(argv[4],hi);
 ifstream wanted(argv[5]);assert(wanted);
 int total=0,open=0;string code;
 for(int n=lo;n<=hi;++n)for(int t=(2*n+2)/3;t<=n-1;++t){
    auto file=input.read<uint16_t>(argv[3],n,t);
    int found=0,good=0;
    for(size_t pos=0;pos<file.size();pos+=t){
       M G[26]{};
       for(int r=0;r<t;++r){
          int x=file[pos+r],a=x&31,y=(x>>5)&31,z=x>>10;
          assert(a<y&&y<z&&z<n);
          M B=b(a)|b(y)|b(z);
          G[a]|=B^b(a);G[y]|=B^b(y);G[z]|=B^b(z);
       }
       bool keep=true;
       for(int i=0;i<n;++i)if(__builtin_popcount(G[i])<4){keep=false;break;}
       if(!keep)continue;
       ++total;++found;
       assert(getline(wanted,code)&&code==encode(n,G));
       if(solver.contradiction(n,G))++good;
       else{++open;cout<<code<<'\n';}
    }
    if(found)cerr<<n<<' '<<t<<" cases "<<found<<" parity "<<good<<" residual "<<found-good<<'\n';
 }
 assert(!getline(wanted,code)&&wanted.eof()&&!wanted.bad());
 cout.flush();assert(cout.good());
 cerr<<"END "<<total<<" verified, "<<open<<" need another method\n";
}
