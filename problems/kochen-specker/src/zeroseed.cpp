// Find minimal systems in which a distinguished ray cannot be marked.
// The input lists just the bases off that ray. No full KS contradiction assumed.
#define main ordinary_main
#include "complete.cpp"
#undef main
#include <iostream>
using namespace std;
struct Forced:Solve {
    #include "seedcut.hpp"

    void input(int nn,int tt,const uint16_t* list){
       n=nn+1;t=tt;
       visited=0;hard=false;ntwin=0;
       memset(g,0,sizeof(g));memset(inc,0,sizeof(inc));
       int end=0;
       for(int r=0;r<t;++r){
          int x=list[r]&31,y=(list[r]>>5)&31,z=list[r]>>10;
          assert(x<y&&y<z&&z<n-1);
          tri[r]=bit(x)|bit(y)|bit(z);
       }
       for(int r=0;r<t;++r){
          bool free=true;
          for(int h=0;h<t;++h)if(r!=h&&(tri[r]&tri[h]))free=false;
          if(free){assert(tri[r]==(7u<<end));end+=3;}
       }
       isolate=end;
       for(int r=0;r<t;++r){
          M q=tri[r];
          tri[r]=(q<bit(end)?q<<(n-end):(q>>end)<<1);
          EACH(v,tri[r]){
             int i=id(v);assert(i>0&&i<n&&!(g[i]&tri[r]));
             g[i]|=tri[r]^bit(i);inc[i]|=bit(r);
          }
       }
       for(int i=0;i<n;++i){
          freq[i]=len(inc[i]);base[i]=g[i];
          if(i)assert(freq[i]>0);
          if(freq[i]==1)EACH(v,g[i]&low(i))if(inc[id(v)]==inc[i])twin[ntwin++]={id(v),i};
       }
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
          for(int i=n-isolate;i<n-3;i+=3){
             M prev=(g[i]^base[i])|s.allowed[i];
             if(!prev)continue;
             M m=low(min(i,id(prev)));
             for(int j=i+3;j<n;j+=3)if(m&s.allowed[j]){erase(s,j,m);again=true;}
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
       for(int i=n-isolate;i<n-3&&c.k;i+=3)for(int j=i+3;j<n;j+=3){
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
    void run(int nn,int tt,const uint16_t* list){
       ++countlog.n;
       input(nn,tt,list);
       State s{};for(int i=0;i<n;++i)s.allowed[i]=low(n)&~close(i);
       if(!a.root(n,g)){token(0);++countlog.phase;return;}
       turn(-1,-1,s);
       if(hard)++countlog.over;
    }
} forced;
int main(int argc,char**argv){
    assert(argc>=5);
    cap=atoi(argv[1]);sh=atoi(argv[2]);divisor=atoi(argv[3]);
    assert(sh>=0&&divisor>sh);
    if(strcmp(argv[4],"-")){
        dump=gzopen(argv[4],"wb2");assert(dump);gzbuffer(dump,1<<18);
    }
    int nn,tt;U tot=0;
    while(cin>>nn>>tt){
        ++indexcase;
        assert(nn>=3&&nn<=23&&tt>=1&&tt<nn);
        for(int i=0;i<tt;++i){int x;cin>>x;assert(x>=0&&x<32768);tmp[i]=x;}
        assert(cin);
        if((indexcase-1)%divisor!=U(sh))continue;
        forced.run(nn,tt,tmp);
        tot+=forced.visited;
        finish(forced.hard);
        if(forced.hard||indexcase%50==1||getenv("EVERY"))
           cerr<<indexcase<<" n "<<nn+1<<" b "<<tt<<" last "<<forced.visited<<" full "<<tot<<" defer "<<countlog.over<<" exposed "<<countlog.candidates<<" wall "<<elapsed()<<endl;
    }
    assert(cin.eof());
    if(dump)assert(gzclose(dump)==Z_OK);
    assert(!fflush(stdout));
    countlog.show(0);
    cerr<<"END "<<indexcase<<endl;
    return countlog.over?2:0;
}
