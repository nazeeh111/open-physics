// Complementary SAT experiment for the difficult sparse arrangements.
#include "cadical.hpp"
#include <cstdint>
#include <cstdio>
#include <cassert>
#include <algorithm>
#include <iostream>
#include <fstream>
#include <vector>
#include <array>
#include <chrono>
#include <set>
using namespace std;
using M=uint32_t;
M b(int i){return 1u<<i;}
int fst(M x){assert(x);return __builtin_ctz(x);}
int sizeOf(M x){return __builtin_popcount(x);}
#define LOOP(t,v) for(M t=(v);t;t&=t-1)
using Vec=vector<int>;
using Perm=array<int,31>;
struct Test {
 CaDiCaL::Solver solver;
 vector<Perm> perms;
 int n=0,t=0,num=1,clauses=0,colors=0,syms=0;
 M A[31]{},I[31]{},T[31]{},L[31]{};
 int V[31][31]{},f[31]{},s0[31]{};
 vector<pair<int,int>> edges;
 static constexpr int yes=1;
 void add(const Vec& c){++clauses;for(int v:c)solver.add(v);solver.add(0);}
 bool edge(int i,int j){return A[i]&b(j);}
 int var(int i,int j)const{return V[i][j];}
 void graph(){
    for(int i=0;i<t;++i)LOOP(z,T[i]){
       int j=fst(z);assert(j<n&&!(A[j]&T[i]));
       I[j]|=b(i);A[j]|=T[i]^b(j);
    }
    for(int i=0;i<n;++i){
       f[i]=sizeOf(I[i]);assert(f[i]);
       LOOP(q,I[i])LOOP(z,T[fst(q)]^b(i))s0[i]+=sizeOf(I[fst(z)]);
       s0[i]-=f[i];
       LOOP(q,T[i])L[i]|=I[fst(q)];
    }
    for(int i=0;i<n;++i)for(int j=i+1;j<n;++j){
       int id=-yes;
       if(edge(i,j))id=yes;
       else{
          bool good=!(A[i]&A[j])&&s0[i]+s0[j]<=t-4&&s0[i]+f[j]<=t-5&&s0[j]+f[i]<=t-5;
          LOOP(z,A[i])if(A[fst(z)]&A[j])good=false;
          if(good){id=++num;edges.emplace_back(i,j);}
       }
       V[i][j]=V[j][i]=id;
    }
    add({yes});
 }
 void squares(){
   auto forbid=[&](int i,int j,int k,int l){
      Vec c;
      for(int w:{var(i,j),var(j,k),var(k,l),var(l,i)}){
         if(w==-yes)return;
         if(w!=yes)c.push_back(-w);
      }
      assert(c.size()>=2);add(c);
   };
   for(int i=0;i<n;++i)for(int j=0;j<i;++j)for(int k=0;k<j;++k)for(int l=0;l<k;++l){
      forbid(i,j,k,l);forbid(i,j,l,k);forbid(i,k,j,l);
   }
   for(int i=0;i<n;++i)for(int j=0;j<i;++j)for(int k=0;k<j;++k){
      if(max({var(i,j),var(j,k),var(k,i)})<2)continue;
      Vec c;bool good=true;
      for(int u:{var(i,j),var(j,k),var(k,i)})if(u<0)good=false;else if(u!=yes)c.push_back(-u);
      if(good)add(c);
   }
 }
 Vec levels[31];
 void bounds(){
   for(int i=0;i<n;++i){
      int shared=0;LOOP(v,A[i])shared+=f[fst(v)]>1;
      Vec require;Vec d(t+1,-yes);
      d[0]=yes;
      int cap=t-5-s0[i];if(cap<0){add({});cap=0;}
      for(int j=0;j<n;++j)if(var(i,j)>1){
         int id=var(i,j);require.push_back(id);
         Vec a(cap+2,-yes);a[0]=yes;
         for(int u=1;u<=cap+1;++u){
            int old=d[u],pre=d[max(0,u-f[j])];
            if(pre==-yes)a[u]=old;
            else if(old==-yes&&pre==yes)a[u]=id;
            else{
               int q=++num;
               if(old!=-yes)add({-old,q});
               if(pre==yes)add({-id,q});
               else add({-pre,-id,q});
               a[u]=q;
            }
         }
         d.swap(a);
      }
      if(f[i]==1||shared<=1)add(require);
      add({-d[cap+1]});
      levels[i]=d;
   }
   for(auto [i,j]:edges){
      int bound=t-4+f[i]+f[j]-s0[i]-s0[j];
      for(int a=0;a<int(levels[i].size());++a){
         int q=bound+1-a;
         if(q<0||q>=int(levels[j].size()))continue;
         int u=levels[i][a],v=levels[j][q];
         if(u==-yes||v==-yes)continue;
         add({-u,-v,-var(i,j)});
      }
   }
   for(int i=0;i<n;++i)for(int w=0;w<n;++w)if(i!=w&&f[w]>=2&&!edge(i,w)){
       M around=0;LOOP(k,I[w])around|=T[fst(k)];
       if(around&A[i])continue;
       int q=t-3-s0[i]-f[w];
       if(q>=int(levels[i].size()))continue;
       Vec C{-levels[i][max(q,0)]};
       LOOP(k,around)if(var(i,fst(k))>0)C.push_back(var(i,fst(k)));
       LOOP(k,A[i])if(var(w,fst(k))>0)C.push_back(var(w,fst(k)));
       add(C);
   }
 }
 void color(M need,M mark){
   if(!need){
      Vec row;
      LOOP(u,mark)LOOP(v,u&(u-1)){
         int x=var(fst(u),fst(v));assert(x!=yes);
         if(x!=-yes)row.push_back(x);
      }
      add(row);++colors;return;
   }
   M q=T[fst(need)];
   LOOP(z,q){
      int i=fst(z);
      if(!(A[i]&mark))color(need^I[i],mark|b(i));
   }
 }
 void lex(const Perm& p){
    perms.push_back(p);
    int ok=-yes;
    for(auto e:edges){
       int x=var(e.first,e.second),y=var(p[e.first],p[e.second]);assert(y>1);
       if(x==y)continue;
       if(ok==-yes)add({x,-y});else add({ok,x,-y});
       int next=++num;
       if(ok==-yes){add({-next,x});add({-next,-y});}
       else{add({-next,x,ok});add({-next,-y,ok});}
       ok=next;
    }
    if(ok!=-yes)++syms;
 }
 void auto1(Perm pi,M done,M taken){
    if(syms>80)return;
    if(sizeOf(done)==t){
       Perm p{};M assigned=0;
       for(int i=0;i<n;++i){
          M x=0;LOOP(j,I[i])x|=b(pi[fst(j)]);
          int v=0;while(v<n&&(I[v]!=x||(assigned&b(v))))++v;
          if(v==n)return;assigned|=b(v);p[i]=v;
       }
       lex(p);return;
    }
    int i=-1,minimum=t+1;M D=0;
    LOOP(q,(b(t)-1)^done){
       int j=fst(q);M c=0;
       LOOP(k,(b(t)-1)^taken){
          int h=fst(k);
          if(sizeOf(L[h])!=sizeOf(L[j]))continue;
          bool ok=true;
          LOOP(m,done)if(bool(L[j]&(m&-m))!=bool(L[h]&b(pi[fst(m)])))ok=false;
          if(ok)c|=b(h);
       }
       if(sizeOf(c)<minimum){minimum=sizeOf(c);i=j;D=c;if(!c)return;}
    }
    LOOP(m,D){
       int v=fst(m);pi[i]=v;auto1(pi,done|b(i),taken|b(v));
    }
 }
 void automorphisms(){
    for(int i=0;i<n;++i)for(int j=0;j<i;++j)if(I[i]==I[j]){
       Perm p{};for(int k=0;k<n;++k)p[k]=k;
       swap(p[i],p[j]);lex(p);
    }
#ifdef TRIM
    Perm pi{};for(int i=0;i<n;++i)pi[i]=i;
    M isolated=0;
    for(int i=0;i<t;++i)if(L[i]==b(i))isolated|=b(i);
    LOOP(a,isolated)LOOP(c,a&(a-1)){
       Perm p=pi;M right=T[fst(c)];
       LOOP(left,T[fst(a)]){
          swap(p[fst(left)],p[fst(right)]);right&=right-1;
       }
       lex(p);
    }
    auto1(pi,isolated,isolated);
#else
    auto1(Perm{},0,0);
#endif
 }
 int run(int conflicts,const char *trace){
    solver.set("quiet",1);
    if(trace)assert(solver.trace_proof(trace));
    graph();squares();bounds();automorphisms();color(b(t)-1,0);
    cerr<<"encode "<<num<<" "<<clauses<<" edges "<<edges.size()<<" marks "<<colors<<" sym "<<syms<<endl;
    if(conflicts>0)solver.limit("conflicts",conflicts);
    int rc=solver.solve();
    if(rc==10){
        cout<<"MODEL ";
        for(auto [i,j]:edges)if(solver.val(var(i,j))>0)cout<<i<<"-"<<j<<" ";
        cout<<endl;
    }
    if(trace)solver.close_proof_trace();
    return rc;
 }
};
int main(int argc,char**argv){
 assert(argc>=4);
 ifstream f(argv[1]);assert(f);
 int which=atoi(argv[2]);
 int j;
 Test a;
 while(f>>j>>a.n>>a.t){
   for(int u=0;u<a.t;++u)f>>a.T[u];
   if(j!=which)continue;
   auto now=chrono::steady_clock::now();
   int rc=a.run(atoi(argv[3]),argc>4?argv[4]:nullptr);
   cerr<<"case "<<j<<" result "<<rc<<" time "<<chrono::duration<double>(chrono::steady_clock::now()-now).count()<<endl;
   return 0;
 }
 return 2;
}
