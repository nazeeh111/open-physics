// Two bases crossing at p. Seek completions in which neither of two
// specified diagonal choices can ever be made. No KS-specific cuts.
#define main ordinary_main
#include "complete.cpp"
#undef main
#include <iostream>
struct Tie: Solve {
 M diag[2],outer;
 void visit(State s){
   ++visited;++countlog.nodes;
   Clause best;
   for(M use:diag){
      int i=id(use),j=id(use^bit(i));
      assert(!(g[i]&bit(j)));
      mark(s,low(t)&~(inc[i]|inc[j]),low(n)&~(use|g[i]|g[j]),use,0,best);
      if(!best.k)break;
   }
   for(int i=0;i<n&&best.k;++i)if(!(outer&bit(i))&&len(g[i])<3&&len(s.allowed[i])<best.k){
      best={len(s.allowed[i]),s.allowed[i],i,0x40000000u+M(i)};
   }
   if(best.k==1000){token(FINAL);++countlog.candidates;output();return;}
   token(best.proof);
   if(!best.k){++countlog.trivial;return;}
   auto next=[&](int i,int j){
     auto past=a.record();
     if(a.more(i,j,g)){
         State branch=s;
         attach(branch,i,j);
         visit(branch);
         g[i]^=bit(j);g[j]^=bit(i);
     }else{token(0);++countlog.phase;}
     a.undo(past);
     erase(s,i,bit(j));
   };
   if(best.degree>=0){
     EACH(v,best.marks)next(best.degree,id(v));
   }else EACH(u,best.marks)EACH(v,s.allowed[id(u)]&(u&(u-1)))next(id(u),id(v));
 }
 void one(int nn,int tt,const uint16_t *data){
    setup(nn,tt,data);
    for(int r=0;r<t;++r)for(int z=r+1;z<t;++z)if(tri[r]&tri[z]){
      M m=tri[r]&tri[z],f=tri[r]^m,h=tri[z]^m;
      outer=f|h|m;
      EACH(x,h){
         ++indexcase;
         diag[0]=bit(id(f))|bit(id(x));
         diag[1]=(f|h)^diag[0];
         State s{};
         for(int j=0;j<n;++j)s.allowed[j]=low(n)&~close(j);
         if(a.root(n,g))visit(s);else{token(0);++countlog.phase;}
         finish(false);
      }
    }
    ++countlog.n;
 }
} tied;
int main(int argc,char**argv){
  assert(argc==2);
  dump=gzopen(argv[1],"wb2");assert(dump);
  int n,t;
  while(cin>>n>>t){
    assert(5<=n&&n<=20&&1<=t&&t<n);
    for(int i=0;i<t;++i)assert(cin>>tmp[i]);
    tied.one(n,t,tmp);
    if(countlog.n%50==1)countlog.show(n);
  }
  assert(cin.eof());assert(!fflush(stdout));
  assert(gzclose(dump)==Z_OK);countlog.show(0);
  cerr<<"END "<<indexcase<<" diagonals\n";
  return 0;
}
