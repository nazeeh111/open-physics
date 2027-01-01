// Finite case trees for four coplanar ends and two diagonal nonchoices.
// Private twin ordering excludes the four ends and their pole.
#define main cover_main
#define ORDER
#include "complete.cpp"
#undef main
#include <iostream>
struct T: Solve{
    M first,second,pins;
    int steps=0;
    vector<pair<int,int>> pairs,groups;
    bool shortProof(M on,M off,int left)const{
        if(left<=0)return false;
        M forced=0;
        for(int r=0;r<t;++r)if(!(on&tri[r])){
           M v=tri[r]&~off;
           if(!v)return true;
           if(len(v)==1)forced|=v;
        }
        EACH(k,forced)if(shortProof(on|bit(id(k)),off|g[id(k)],left-1))return true;
        return false;
    }
    void visit(State s){
        ++countlog.nodes;
        Clause best;
        for(bool change=true;change;){
            change=false;
            auto order=[&](int i,int j,bool diff){
                M available=(g[i]^base[i])|s.allowed[i];
                if(!available)return;
                M ban=diff?low(min(i,id(available))):low(id(available)+1);
                if(ban&s.allowed[j]){erase(s,j,ban);change=true;}
            };
            for(auto [i,j]:pairs)order(i,j,false);
            for(auto [i,j]:groups)order(i,j,true);
        }
        for(int i=0;i<n;++i)if(!(pins&bit(i))&&len(g[i])<3&&len(s.allowed[i])<best.k)
            best={len(s.allowed[i]),s.allowed[i],i,0x40000000u+M(i)};
        auto check=[&](int i,int j,bool diff){
           M found=g[j]^base[j];
           if(!found||(diff&&id(found)>=i))return;
           M need=low(id(found)+int(diff));
           if((g[i]^base[i])&need)return;
           M opts=s.allowed[i]&need;
           if(len(opts)<best.k)best={len(opts),opts,i,(diff?0x70000000u:0x60000000u)+M(32*i+j)};
        };
        for(auto [i,j]:pairs)check(i,j,false);
        for(auto [i,j]:groups)check(i,j,true);
        if(best.k)for(M choice:{first,second}){
           int i=id(choice),j=id(choice^bit(i));
           M off=g[i]|g[j];
           if(steps&&shortProof(choice,off,steps)){token(0xfffffffau);++countlog.tri;return;}
           if(best.k>1)mark(s,low(t)&~(inc[i]|inc[j]),low(n)&~(choice|off),choice,0,best);
        }
        if(best.k==1000){
           token(FINAL);
           ++countlog.candidates;
           printf("D %x %x ",first,second);output();return;
        }
        token(best.proof);
        if(!best.k){++countlog.trivial;return;}
        auto next=[&](int i,int j){
           ++countlog.step;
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
    void row(int nn,int tt,const uint16_t *roots){
       setup(nn,tt,roots);++countlog.n;
       for(int i=0;i<t;++i)for(int j=i+1;j<t;++j)if(tri[i]&tri[j]){
           pins=tri[i]|tri[j];
           pairs.clear();groups.clear();
           for(int k=0;k<ntwin;++k){
              auto [p,q]=twin[k];
              if(!(pins&(bit(p)|bit(q))))pairs.push_back({p,q});
           }
           for(int r=n-isolate;r<n;r+=3)for(int h=r+3;h<n;h+=3)groups.push_back({r,h});
           M f=tri[i]&~tri[j],h=tri[j]&~tri[i];
           EACH(p,h){
              ++indexcase;
              first=bit(id(f))|bit(id(p));second=f^h^first;
              State s{};for(int v=0;v<n;++v)s.allowed[v]=low(n)&~close(v);
              if(!a.root(n,g)){token(0);++countlog.phase;}else visit(s);
              finish(false);
           }
       }
    }
} engine;
int main(int argc,char**argv){
    assert(argc==3);
    engine.steps=atoi(argv[1]);assert(engine.steps>=0&&engine.steps<=5);
    dump=gzopen(argv[2],"wb2");assert(dump);
    int n,t;
    while(cin>>n>>t){
       assert(n>=5&&n<=22&&t>=2&&t<n);
       for(int i=0;i<t;++i)assert(cin>>tmp[i]);
       engine.row(n,t,tmp);
       if(countlog.n%50==1)countlog.show(n);
    }
    assert(cin.eof()&&!fflush(stdout)&&gzclose(dump)==Z_OK);
    countlog.show(0);cerr<<"END "<<indexcase<<" choices"<<endl;
    return 0;
}
