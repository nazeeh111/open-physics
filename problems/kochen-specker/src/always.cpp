// Enumerate a first set in which a specified ray is always marked.
// No pair incident to the central ray outside its bases need be retained.
#define main ordinary_main
#define ORDER
#include "complete.cpp"
#undef main
#include <iostream>
struct Always: Solve {
    int p=0;
#ifdef PRICE
    M reserves[MAX]{};
#endif
    vector<pair<int,int>> twins,tailpair;
    int local(M on,M off,int depth)const{
        M next=0;
        for(int j=0;j<t;++j)if(!(tri[j]&on)){
           M r=tri[j]&~off;if(!r)return 1;
           if(len(r)==1)next|=r;
        }
        if(depth<2)return 7;
        int m=7;
        EACH(q,next){
            int a=id(q);
            m=min(m,1+local(on|bit(a),off|g[a],min(m-1,depth)-1));
            if(m==2)break;
        }
        return m;
    }
    bool angle(int i)const{
       int lo[32]{},hi[32]{};
       int scale=90000;
       lo[i]=hi[i]=scale;
       for(int j=0;j<n;++j)if(j!=i&&!(g[i]&bit(j))){
           int k=local(bit(i)|bit(j),g[i]|g[j],5);
           hi[j]=k<2?0:k==2?10000:k==3?18000:k==4?28017:k==5?44100:scale;
       }
       for(int r=0;r<15;++r){
          bool change=false;
          for(int q=0;q<t;++q){
              int a=scale,b=scale;
              EACH(x,tri[q]){a-=hi[id(x)];b-=lo[id(x)];}
              if(a>0||b<0)return true;
              EACH(x,tri[q]){
                 int v=id(x);int l=lo[v],h=hi[v];
                 if(h+a>l){lo[v]=h+a;change=true;}
                 if(l+b<h){hi[v]=l+b;change=true;}
              }
          }
          for(int v=0;v<n;++v)if(lo[v]>0)EACH(x,g[v]){
             int u=id(x);
             if(lo[v]+lo[u]>scale)return true;
             if(lo[v]+hi[u]>scale){hi[u]=scale-lo[v];change=true;}
          }
          if(!change)break;
       }
       return false;
    }
    bool structural()const{
        // At a forced zero q every other ray needs an off-q basis in
        // order to count towards its lower bound of twenty.
        if(t<9)return false;
        EACH(q,g[p]){
            int v=id(q);
            if(t-freq[v]<8)return false;
            int lose=len(base[v]&~large);
            if(n-lose<20)return false;
#ifdef PRICE
            if(n-lose==20&&t-freq[v]!=11)return false;
#endif
        }
        return true;
    }
    void visit(State s){
        ++countlog.nodes;
        if(++visited>cap){hard=true;return;}
        Clause best;
        for(bool change=true;change;){
           change=false;
           auto prune=[&](int i,int j,bool diff){
              M found=(g[i]^base[i])|s.allowed[i];
              if(!found)return;
              M m=diff?low(min(id(found),i)):low(id(found)+1);
              if(m&s.allowed[j]){erase(s,j,m);change=true;}
           };
           for(auto [i,j]:twins)prune(i,j,false);
           for(auto [i,j]:tailpair)prune(i,j,true);
        }
        for(int v=0;v<n;++v)if(v!=p&&len(g[v])<3&&len(s.allowed[v])<best.k)
           best={len(s.allowed[v]),s.allowed[v],v,0x40000000u+M(v)};
        auto check=[&](int i,int j,bool diff){
            M m=g[j]^base[j];
            if(!m||(diff&&id(m)>=i))return;
            M earlier=low(id(m)+int(diff));
            if((g[i]^base[i])&earlier)return;
            M avail=s.allowed[i]&earlier;
            if(len(avail)<best.k)best={len(avail),avail,i,(diff?0x70000000u:0x60000000u)+M(32*i+j)};
        };
        for(auto [i,j]:twins)check(i,j,false);
        for(auto [i,j]:tailpair)check(i,j,true);
#ifdef PRICE
        if(best.k)EACH(q,base[p]){
            int u=id(q);
            EACH(x,reserves[u]&~g[u]){
                int i=id(x);M allowed=~g[u];
                if((g[i]^base[i])&allowed)continue;
                M opts=s.allowed[i]&allowed;
                if(len(opts)<best.k)best={len(opts),opts,i,0x90000000u+M(u*32+i)};
            }
        }
#endif
        if(best.k>1)mark(s,low(t),low(n)^bit(p),0,0,best);
        if(best.k==1000){
            EACH(q,g[p])if(angle(id(q))){
                token(0x80000000u+id(q));++countlog.tri;return;
            }
            token(FINAL);++countlog.candidates;
            printf("A %d ",p);output();return;
        }
        token(best.proof);
        if(!best.k){++countlog.trivial;return;}
        auto next=[&](int i,int j){
            ++countlog.step;
            auto saved=a.record();
            if(a.more(i,j,g)){
               State branch=s;
               attach(branch,i,j);visit(branch);
               g[i]^=bit(j);g[j]^=bit(i);
            }else{token(0);++countlog.phase;}
            a.undo(saved);
            erase(s,i,bit(j));
        };
        if(best.degree>=0){
            EACH(x,best.marks){next(best.degree,id(x));if(hard)return;}
        }else EACH(x,best.marks)EACH(y,(x&(x-1))&s.allowed[id(x)]){
            next(id(x),id(y));if(hard)return;
        }
    }
    void one(int nn,int tt,const uint16_t* data){
        setup(nn,tt,data);++countlog.n;
        for(p=0;p<n;++p){
           bool earlier=false;
           if(freq[p]==1)EACH(v,base[p]&low(p))if(inc[id(v)]==inc[p])earlier=true;
           if(p>=n-isolate+3)earlier=true;
           if(earlier)continue;
           ++indexcase;
           if((indexcase-1)%divisor!=U(sh))continue;
           hard=false;visited=0;
           if(!structural()){token(0xfffffffcu);++countlog.weak;finish(false);continue;}
           if(!a.root(n,g)){token(0);++countlog.phase;finish(false);continue;}
           twins.clear();tailpair.clear();
           for(int h=0;h<ntwin;++h)if(p!=twin[h].first&&p!=twin[h].second)twins.push_back(twin[h]);
           int first=n-isolate+(p>=n-isolate?3:0);
           for(int i=first;i<n;i+=3)for(int j=i+3;j<n;j+=3)tailpair.push_back({i,j});
#ifdef PRICE
           vector<pair<int,int>> leaves;
           for(int h=0;h<t;++h){
              M m=tri[h]&large;
              if(len(m)==1&&!(tri[h]&~m&bit(p)))leaves.emplace_back(id(m),id(tri[h]^m));
           }
           sort(leaves.begin(),leaves.end());
           for(auto [a,i]:leaves)for(auto [b,j]:leaves)if(a==b&&i<j)tailpair.push_back({i,j});
           EACH(q,base[p]){
               int v=id(q);reserves[v]=0;
               for(int i=0;i<n;++i)if(i!=p&&i!=v&&freq[i]==1&&!(base[v]&bit(i))){
                   M absent=base[v]&~large;
                   M missing=absent|bit(i)|(base[i]&~large);
                   // Even a shared partner can disappear if its only other
                   // occurrence is a basis containing the attempted mark.
                   EACH(z,base[i]&large){
                       int j=id(z);
                       if(!(inc[j]&~(inc[i]|inc[v])))missing|=bit(j);
                   }
                   int sz=n-len(missing),b=t-freq[v]-1;
                   if(b<8||sz<20||(sz==20&&b!=11))reserves[v]|=bit(i);
               }
           }
#endif
           State s{};
           for(int i=0;i<n;++i)if(i!=p)s.allowed[i]=low(n)&~(bit(p)|close(i));
           visit(s);finish(hard);
           if(hard){
               ++countlog.over;
               printf("H %d %d %llu %d ",n,t,(unsigned long long)indexcase,p);
               for(int h=0;h<t;++h)printf(" %x",tri[h]);puts("");
           }
        }
    }
} trial;
void arrange(int off,int b,int xn,int xt,int at){
    if(n==off){
        if(b==tHi)trial.one(n,b,tmp);
        return;
    }
    for(int j=xn;j+off<=n;++j){
        if(j+off<n&&2*j+off>n)continue;
        for(int k=j==xn?xt:1;k<min(j,tHi-b+1);++k){
            if((j+off==n)!=(b+k==tHi))continue;
            const auto& L=store.L[j][k];
            for(int a=(j==xn&&k==xt)?at:0;a<int(L.size());++a){
                for(int i=0;i<k;++i)tmp[b+i]=L[a].t[i]+1057*off;
                arrange(off+j,b+k,j,k,a);
            }
        }
    }
}
int main(int argc,char**argv){
    assert(argc==8);
    n=atoi(argv[1]);tLo=atoi(argv[2]);tHi=atoi(argv[3]);
    cap=atoi(argv[4]);sh=atoi(argv[5]);divisor=atoi(argv[6]);
    assert(5<=n&&n<=25&&tLo>=1&&tLo<=tHi&&tHi<n&&0<=sh&&sh<divisor);
    store.dir="scratch/basis26";store.load(n,tLo,tHi);
    if(strcmp(argv[7],"-")){dump=gzopen(argv[7],"wb2");assert(dump);gzbuffer(dump,1<<18);}
    int last=tHi;
    for(tHi=tLo;tHi<=last;++tHi){
        arrange(0,0,3,1,0);countlog.show(tHi);
    }
    if(dump)assert(gzclose(dump)==Z_OK);
    assert(!fflush(stdout));
    cerr<<"END "<<indexcase<<endl;return countlog.over?2:0;
}
