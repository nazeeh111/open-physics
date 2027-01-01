// Independent proof checker for the two forbidden diagonal choices.
// No geometric leaf is trusted without a contradiction in determinant signs.
#define main ordinary_cover_main
#include "cover.cpp"
#undef main
#include <iostream>
struct Tied:Verify {
   M corners,one,two;
   U degree=0,colour=0,rows=0;
   void replay(Fixed seen,int i=-1,int j=-1){
      M instruction=proof.read();
      bool valid=i<0?signs.init(g,B):signs.extend(g,i,j);
      if(!instruction){assert(!valid);++parities;return;}
      assert(valid);
      auto branch=[&](int p,int q){
         // Check distance >= 4 from the beginning each time.
         if((g[p]|seen.excluded[p])&b(q))return;
         if(g[p]&g[q])return;
         LOOP(v,g[p])if(g[pick(v)]&g[q])return;
         int past=signs.top;
         g[p]|=b(q);g[q]|=b(p);
         replay(seen,p,q);
         signs.pop(past);g[p]^=b(q);g[q]^=b(p);
         seen.excluded[p]|=b(q);seen.excluded[q]|=b(p);
      };
      if(instruction<0x40000000u){
         M on=instruction;
         assert(!(on&~leftof(ord)));
         assert((on&corners)==one||(on&corners)==two);
         for(int k=0;k<layer;++k)assert(wt(on&B[k])==1);
         LOOP(a,on){
            assert(!(g[pick(a)]&on));
            LOOP(c,a&(a-1))branch(pick(a),pick(c));
         }
         ++colour;
      }else{
         assert(instruction>=0x40000000u&&instruction<0x40000000u+M(ord));
         int p=instruction&31;
         assert(!(b(p)&corners)&&wt(g[p])<3);
         for(int q=0;q<ord;++q)if(q!=p)branch(p,q);
         ++degree;
      }
   }
   void check(){
      ++rows;
      memset(g,0,sizeof(g));
      for(int r=0;r<layer;++r){
         M m=bases[r];assert(wt(m)==3&&m<b(ord));B[r]=m;
         LOOP(x,m){
            int i=pick(x);
            assert(!(g[i]&m));g[i]|=m^b(i);
         }
      }
      for(int i=0;i<ord;++i){
         assert(g[i]);
         for(int j=0;j<i;++j)assert(wt(g[i]&g[j])<=1);
      }
      for(int r=0;r<layer;++r)for(int s=r+1;s<layer;++s){
         M p=B[r]&B[s];if(!p)continue;
         assert(wt(p)==1);
         corners=B[r]|B[s];
         M left=B[r]^p,right=B[s]^p;
         for(int v=0;v<ord;++v)if(b(v)&right){
            one=b(pick(left))|b(v);two=left^right^one;
            assert(!signs.top);
            ++checks;replay(Fixed{});signs.pop(0);
         }
      }
   }
} checker;
void combine(int n,int t,int lo=0,size_t prior=0){
   if(!n||!t){
      if(!n&&!t)checker.check();
      return;
   }
   for(int i=lo;i<int(files.size());++i){
      auto& q=files[i];
      if(q.n>n||q.t>t)continue;
      for(size_t k=i==lo?prior:0;k<q.count();++k){
         for(int j=0;j<q.t;++j){
            M w=q.rows[k*q.t+j];int off=ord-n;
            bases[layer-t+j]=b(off+(w&31))|b(off+((w>>5)&31))|b(off+(w>>10));
         }
         combine(n-q.n,t-q.t,i,k);
      }
   }
}
int main(int argc,char**argv){
   assert(argc==2);
   const uint16_t test=1;assert(*reinterpret_cast<const unsigned char*>(&test)==1);
   Inventory data;data.load("cert/basis26.sha256",16);
   for(int n=3;n<=16;++n)for(int t=1;t<n;++t){
      auto v=data.read<uint16_t>("scratch/basis26",n,t);
      if(!v.empty())files.push_back({n,t,std::move(v)});
   }
   stream=gzopen(argv[1],"rb");assert(stream);
   for(ord=5;ord<=16;++ord){
      for(layer=2;layer<ord;++layer)combine(ord,layer);
      cerr<<"Through "<<ord<<" rows "<<checker.rows<<" cases "<<checks<<" steps "<<steps<<endl;
   }
   proof.end();
   assert(steps==checker.degree+checker.colour+parities);
   cout<<"Passed "<<checker.rows<<" lists "<<checks<<" choices "<<steps<<" instructions "<<parities<<" signs "<<checker.colour<<" markings "<<checker.degree<<" degree"<<endl;
   assert(cout);return 0;
}
