// Find minimal systems in which a distinguished ray cannot be marked.
// The input lists just the bases off that ray. No full KS contradiction assumed.
#define main ordinary_main
#include "complete.cpp"
#undef main
#include <iostream>
using namespace std;
struct Forced:Solve {
    #include "seedcut.hpp"


    vector<pair<int,int>> orderPairs;
    void begin(int family,int common,int freeCount){
        n=family==1?21:22;t=7;hard=false;visited=0;ntwin=0;
        memset(g,0,sizeof(g));memset(inc,0,sizeof(inc));
        M blocked=0;int first=1,p=0;
        if(family==1){
            tri[p++]=14;tri[p++]=50;first=6;
            if(common)blocked|=bit(common);
        }
        int at=0;
        for(int r=first;r<n;r+=3,++at){
           tri[p++]=7u<<r;
           if(at<freeCount)blocked|=bit(r);
        }
        assert(p==t&&len(blocked)>=2);
        for(int j=0;j<t;++j)EACH(x,tri[j]){
            int i=id(x);inc[i]|=bit(j);g[i]|=tri[j]^bit(i);
        }
        for(int j=0;j<n;++j){
            base[j]=g[j];freq[j]=len(inc[j]);
            if(freq[j]==1)EACH(y,base[j]&low(j))if(inc[id(y)]==inc[j]&&!(blocked&(bit(j)|bit(id(y)))))twin[ntwin++]={id(y),j};
        }
        g[0]=blocked;EACH(x,blocked)g[id(x)]|=1;
        orderPairs.clear();
        for(int i=first;i<n;i+=3)for(int j=i+3;j<n;j+=3){
            int shift=bool(blocked&bit(i));
            if(shift==int(bool(blocked&bit(j))))orderPairs.push_back({i+shift,j+shift});
        }
        isolate=0;
        M enabled=low(n)&~(blocked|1u);
        State s{};
        EACH(i,enabled)s.allowed[id(i)]=enabled&~close(id(i));
        if(!a.root(n,g)){token(0);++countlog.phase;return;}
        turn(-1,-1,s);
    }
    void turn(int x,int y,const State& source){
       ++countlog.nodes;
       if(++visited>cap){hard=true;return;}
       State s=source;
       if(x<0){extend(s);return;}
       if(x>y)swap(x,y);
       auto past=a.record();
       if(!a.more(x,y,g)){token(0);++countlog.phase;}
       else{
          attach(s,x,y);
          if(!x)erase(s,y,~M(0));
          else erase(s,0,bit(x)|bit(y));
          extend(s);
          g[x]^=bit(y);g[y]^=bit(x);
       }
       a.undo(past);
    }
    void extend(State& s){
       bool again;
       do{
          again=false;
          for(int k=0;k<ntwin;++k){
             auto [i,j]=twin[k];
             M prev=(g[i]^base[i])|s.allowed[i];
             if(!prev)continue;
             M m=low(id(prev)+1);
             if(m&s.allowed[j]){erase(s,j,m);again=true;}
          }
          for(auto [i,j]:orderPairs){
             M prev=(g[i]^base[i])|s.allowed[i];
             if(!prev)continue;
             M m=low(min(i,id(prev)));
             if(m&s.allowed[j]){erase(s,j,m);again=true;}
          }
       }while(again);
       Clause c;
       for(int i=0;i<n;++i)if(len(g[i])<(i?3:2)){
          int cost=len(s.allowed[i]);
          if(cost<c.k)c={cost,s.allowed[i],i,0x40000000u+M(i)};
       }
       for(int k=0;k<ntwin&&c.k;++k){
          auto [i,j]=twin[k];M found=g[j]^base[j];
          if(!found)continue;
          M m=low(id(found));
          if(m&(g[i]^base[i]))continue;
          M w=m&s.allowed[i];
          if(len(w)<c.k)c={len(w),w,i,0x60000000u+M(i*32+j)};
       }
       for(auto [i,j]:orderPairs){
          M found=(g[j]^base[j])&low(i);
          if(!found)continue;
          M m=low(id(found)+1);
          if(m&(g[i]^base[i]))continue;
          M w=m&s.allowed[i];
          if(len(w)<c.k)c={len(w),w,i,0x70000000u+M(i*32+j)};
       }
       if(c.k>1)mark(s,low(t),low(n)&~(g[0]|1u),1,0,c);
       if(c.k==1000){
          if(anglecut()){token(0xfffffffau);++countlog.tri;return;}
          token(FINAL);
          ++countlog.candidates;
          output();return;
       }
       token(c.proof);
       if(!c.k){
          if(c.proof<0x40000000u)++countlog.trivial;else ++countlog.weak;
          return;
       }
       ++countlog.step;
       if(c.degree>=0){
          int i=c.degree;
          EACH(z,c.marks){
             int j=id(z);
             turn(i,j,s);if(hard)return;
             erase(s,i,bit(j));
          }
       }else EACH(x,c.marks){
          int i=id(x);
          EACH(y,s.allowed[i]&c.marks&~low(i)){
             int j=id(y);turn(i,j,s);if(hard)return;
             erase(s,i,bit(j));
          }
       }
    }
} forced;
int main(int argc,char **argv){
  assert(argc>=3);cap=atoi(argv[1]);int rule=atoi(argv[2]);
  if(argc>=4){dump=gzopen(argv[3],"wb2");assert(dump);gzbuffer(dump,262144);}
  for(int shape:{1,2})for(int c=0;c<=(shape==1?2:0);++c)for(int k=0;k<=(shape==1?5:7);++k){
     if(int(c!=0)+k<2)continue;
     ++indexcase;
     if(rule>0&&rule!=int(indexcase))continue;
     ++countlog.n;
     forced.begin(shape,c,k);finish(forced.hard);
     if(forced.hard)++countlog.over;
     cerr<<indexcase<<" type "<<shape<<" blocker "<<c<<" extra "<<k<<" calls "<<forced.visited<<" hard "<<int(forced.hard)<<" total "<<countlog.nodes<<" leaves "<<countlog.candidates<<" time "<<elapsed()<<endl;
  }
  if(dump)assert(gzclose(dump)==Z_OK);
  assert(!fflush(stdout));
  countlog.show(7);
  return countlog.over?2:0;
}
