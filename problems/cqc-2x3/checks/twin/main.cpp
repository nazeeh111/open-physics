#include "fixed.hpp"

struct Count{
 long long visited=0,proved=0,empty=0,tries=0,fail=0,splits=0;
 int depth=0;
};
Count count0;
double starttime;
void stats(int m,int j,const Cell&b){
 auto C=count0;
 printf("%d %d visit %lld proved %lld empty %lld tries %lld fails %lld splits %lld depth %d z %.7f p %.5f u %.5f tangent %zu cpu %.3f\n",
 m,j,C.visited,C.proved,C.empty,C.tries,C.fail,C.splits,C.depth,
 double(b.z.mid())/one,double(b.p.mid())/one,double(b.u.mid())/one,tangents.size(),clock()/double(CLOCKS_PER_SEC)-starttime);
 fflush(stdout);
}
int maxdepth=54;
long long budget=1000000000;
bool prove(Cell b,Vec v={}){
 auto &C=count0;C.visited++;C.depth=max(C.depth,b.level);
 if(C.visited>budget)return false;
 if(tangents.size()>340000)tangents.clear();
 if(C.visited%400000==0)stats(b.mode,b.first,b);
 if(skip(b)){C.empty++;return true;}
 Vec fac={double(b.z.rad())/(one-b.z.mid()),.18*b.p.rad()/one,.51*b.u.rad()/one};
 int k=max_element(fac.begin(),fac.end())-fac.begin();
 double size=fac[k];
 int rc=9;
 Point best;
 bool subdiv=false;
 if(size<.065||b.level>=maxdepth){
    try{
      auto M=model(b);
      rc=test(M,b,v);
      if(!rc){C.proved++;return true;}
      auto m=centers(M);
      if(m.r>0&&size<.060){
         sLeft=double(b.first)/parts;sRight=double(b.last)/parts;
         Num g{m,.00001};
         Point r=g.choose(1,v,58);C.tries++;best=r;
         rc=test(M,b,r.p);if(!rc){C.proved++;return true;}
         if(r.v<.0001||size<.0013||b.level>maxdepth-4){
            if(!test(M,b,{.03125,0.,0.})){C.proved++;return true;}
            g.reg=.000005;
            Point d=g.choose(3,{},98);C.tries+=3;
            rc=test(M,b,d.p);if(!rc){C.proved++;return true;}
            best=min(d,best);
         }
         if(size<.0005&&b.level>30){
            g.reg=0.; Point e=g.choose(6,{},116);C.tries+=6;
            if(!test(M,b,e.p)){C.proved++;return true;}
         }
         if(best.v>-.5)v=best.p;
         subdiv=b.last-b.first>1&&(size<.0006||(size<.004&&best.v<=0));
      }
    }catch(Wide){}
 }
 if(b.level>=maxdepth){
    C.fail++;
    if(C.fail<=5){
      stats(b.mode,b.first,b);
      printf("unproved m%d [%d,%d] rc=%d obj %.8g z %.12g p %.12g u %.12g d %.7g %.7g %.7g\n",
        b.mode,b.first,b.last,rc,best.v,double(b.z.mid())/one,double(b.p.mid())/one,
        double(b.u.mid())/one,v[0],v[1],v[2]);fflush(stdout);
    }
    return false;
 }
 if(subdiv){
    C.splits++;int q=(b.first+b.last)/2;
    return prove(b.restrict(b.first,q),v)&&prove(b.restrict(q,b.last),v);
 }
 return prove(b.half(k,0),v)&&prove(b.half(k,1),v);
}
int main(int argc,char**argv){
 int i=argc>1?atoi(argv[1]):-1;
 if(i< -1||i>=9)return 1;
 if(argc>2)budget=atoll(argv[2]);
 int f=argc>3?atoi(argv[3]):0,h=argc>4?atoi(argv[4]):64;
 if(f<0||f>=h||h>64||f%16||h%16)return 1;
 for(int j=(i<0?0:i);j<=(i<0?8:i);j++){
   count0=Count{};starttime=clock()/double(CLOCKS_PER_SEC);
   for(int s=f;s<h;s+=16){
     auto b=start(j,s,s+16);
     if(!prove(b)||count0.fail){
        stats(j,s,b);printf("INCOMPLETE %d\n",j);return 2;
     }
     stats(j,s,b);
     tangents.clear();
   }
   if(count0.visited!=2*(count0.proved+count0.empty)-(h-f)/16)return 3;
   printf("verified mode %d pieces [%d,%d] of %d\n", j,f,h,parts);fflush(stdout);
 }
 return 0;
}
