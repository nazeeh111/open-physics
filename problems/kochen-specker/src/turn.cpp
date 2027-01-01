// Search across the horizontal projection order at a private pole with five
// outside bases. Test whether omitting the pole alone yields a colouring.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <cassert>
#include <vector>
#include <chrono>
#include <cstdlib>
using namespace std;
#define main completion_main
#include "complete.cpp"
#undef main
using N=uint64_t;
int pop(M m){return __builtin_popcount(m);}

#define LOOP(q,m) for(M q=(m);q;q&=q-1)
struct Shape{int ang[15],list[15];};
struct Plan{int m,k,p[5],pure[2],count[2],x[2][5],y[2][5];};
struct Branch{int width=1000;M chosen=0;};
struct Board{M may[30];};
N roots=0,tested=0,visits=0,solved=0,bad=0,remain=0,excess=0,arms=0;
int period=1,part=0,limit=30;
auto epoch=chrono::steady_clock::now();
Mat signs;
struct Trial{
    int s,dup,pos[5],n,t,code[30],slot[15];
    int owner[30];
    M g[30],inc[30],B[30],H,up[30],down[30],negative[30],positive[30],sky,stars;
    N reached=0;bool interrupted=false;
    Plan plan;Shape shape;int ref;
    int fresh(int a,bool level=false){
        int i=n++;assert(i<30);g[i]=inc[i]=0;code[i]=(a%400+400)%400;owner[i]=-1;
        if(!level)sky|=bit(i);return i;
    }
    void edge(int x,int y){
        assert(x!=y);
        g[x]|=bit(y);g[y]|=bit(x);
    }
    void base(int x,int y,int z){
        edge(x,y);edge(y,z);edge(z,x);
        B[t]=bit(x)|bit(y)|bit(z);inc[x]|=bit(t);inc[y]|=bit(t);inc[z]|=bit(t);++t;
    }
    void arrange(){
        n=t=0;sky=stars=0;
        fresh(0,true);fresh(0,true);fresh(100,true);base(0,1,2);
        for(int i=0;i<15;++i){
            slot[i]=dup&&i==4?slot[0]:fresh(shape.ang[i]);
            if(i<s)edge(slot[i],2-i%2);
        }
        for(int j=0;j<15;j+=3)base(slot[shape.list[j]],slot[shape.list[j+1]],slot[shape.list[j+2]]);
        for(int j=0;j<2;++j){
            int u=2-j;
            for(int k=0;k<plan.count[j];++k){
                int x=plan.x[j][k],y=plan.y[j][k];
                int other=y<0?fresh(shape.ang[x]+200):slot[y];
                base(u,slot[x],other);
            }
            for(int k=0;k<plan.pure[j];++k){
                int a=fresh(j*100),b=fresh(j*100+200);base(u,a,b);
            }
        }
        for(int j=0;j<plan.k;++j){
            int x=pos[j],a=shape.ang[x];
            int h=fresh(a+100,true);
            edge(h,0);edge(h,slot[x]);owner[h]=slot[x];stars|=bit(h);
            for(int k=0;k<plan.p[j];++k){
                int e=fresh(a),f=fresh(a+200);
                base(h,e,f);
            }
        }
        assert(n==plan.m);
        H=low(n)&~sky;assert((H&7)==7);
    }
    int sep(int i,int j)const{return (400+code[j]-code[i])%400;}
    bool setup(Board& r){
        for(int i=0;i<n;++i){
            up[i]=down[i]=negative[i]=positive[i]=0;
            M cand=0;
            for(int j=1;j<n;++j){
                if(!i)continue;
                int d=sep(i,j);
                if(d&&d<200)up[i]|=bit(j);
                if(d>200)down[i]|=bit(j);
                d=min(d,400-d);
                bool both=sky&bit(i)&&sky&bit(j);
                if(d<100||(both&&d==100))positive[i]|=bit(j);
                if(!both&&d>100)negative[i]|=bit(j);
                if(both&&100<d&&d<200)cand|=bit(j);
            }
            M close=g[i]|bit(i);
            LOOP(q,g[i])close|=g[id(q)];
            M far=close;
            LOOP(q,close&~g[i]&~bit(i))far|=g[id(q)];
            r.may[i]=cand&~far;
            M seen=0;
            LOOP(q,g[i]){
                M k=g[id(q)]&~bit(i);
                if(seen&k)return false;
                seen|=k;
                if(pop(g[i]&g[id(q)])!=pop(inc[i]&inc[id(q)]))return false;
            }
        }
        LOOP(x,sky){
            int i=id(x);
            LOOP(y,g[i]&sky&low(i)){
                int j=id(y);
                if(!path(i,j,g[i]^bit(j),g[j]^bit(i)))return false;
            }
        }
        if(!signs.root(n,g))return false;
#ifdef PINS
        ref=2*(++signs.var);
        if(!signs.impose(0,0,ref,ref))return false;
        for(int i=0;i<n;++i){
            for(int j=0;j<i;++j){
                if(g[i]&bit(j))continue;
                if(!j||(positive[i]&bit(j))){
                    if(!signs.impose(i,j,ref,ref))return false;
                }else if((negative[i]&bit(j))&&!signs.impose(i,j,ref,ref^1))return false;
            }
            if(sky&bit(i))if(!fix(i,g[i]))return false;
        }
#endif
        return true;
    }
    bool fix(int i,M m)const{
        LOOP(q,m){
            int x=id(q);
            LOOP(r,g[i]&~bit(x)){
                int y=id(r);
                if(!((up[y]|down[y])&bit(x)))return false;
                if(!signs.impose(0,0,signs.angle[x][y],ref^int(!(up[y]&bit(x)))))return false;
            }
        }
        return true;
    }
    // For a-x-y-b with x,y above the equator, the signs of the two
    // determinants are those of (y cross a).v and (b cross x).v.
    bool path(int x,int y,M A,M C)const{
        if((A&~(up[y]|down[y]))||(C&~(up[x]|down[x])))return false;
        LOOP(r,A){
            int a=id(r);M fail;
            if(up[y]&bit(a))fail=(negative[a]&down[x])|(positive[a]&up[x]);
            else fail=(positive[a]&down[x])|(negative[a]&up[x]);
            if(C&fail&~bit(a))return false;
        }
        return true;
    }
    bool viable(int i,int j)const{
        if(!path(i,j,g[i],g[j]))return false;
        for(int k=0;k<2;++k){
            LOOP(q,g[i]&sky){
                int x=id(q);
                if(!path(i,x,bit(j),g[x]^bit(i)))return false;
            }
            swap(i,j);
        }
        return true;
    }
    void choose(const Board& q,M tasks,M opts,M got,int price,Branch& best)const{
        if(!tasks){best={price,got};return;}
        int min=4;M small=0;
        LOOP(u,tasks){
            M w=opts&B[id(u)];int h=pop(w);
            if(!h)return;
            if(h<min){small=w;min=h;if(h==1)break;}
        }
        LOOP(v,small){
            int i=id(v);int next=price+pop(q.may[i]&got);
            if(next>=best.width)continue;
            M avail=opts&~g[i];
            if(next+1==best.width)avail&=~q.may[i];
            choose(q,tasks&~inc[i],avail,got|bit(i),next,best);
            if(!best.width)return;
        }
    }
    void erase(Board& w,int i,M z){
        M gone=z&w.may[i];
        LOOP(q,gone)w.may[id(q)]&=~bit(i);
        w.may[i]&=~gone;
    }
    void attach(Board& w,int i,int j){
        for(int c=0;c<2;++c){
            M s=g[j]|bit(j);
            LOOP(q,g[i])erase(w,id(q),s);
            LOOP(q,g[j])s|=g[id(q)];
            erase(w,i,s);swap(i,j);
        }
        edge(i,j);
    }
    void walk(Board& q){
        if(++reached>cap){interrupted=true;return;}
        Branch win;
        choose(q,low(t),low(n)^1,0,0,win);
        if(win.width==1000){
            token(FINAL);++remain;
            {
                cout<<"R "<<roots<<' '<<n<<' '<<t;
                for(int i=0;i<n;++i)cout<<' '<<g[i];
                cout<<'\n';
            }
            return;
        }
        token(win.chosen);
        if(!win.width){++solved;return;}
        LOOP(u,win.chosen){
            int i=id(u);
            LOOP(v,(u&(u-1))&q.may[i]){
                int j=id(v);++arms;
                auto old=signs.record();
                if(viable(i,j)&&signs.more(i,j,g)
#ifdef PINS
                    &&fix(i,bit(j))&&fix(j,bit(i))
#endif
                ){
                    Board r=q;attach(r,i,j);walk(r);
                    g[i]^=bit(j);g[j]^=bit(i);
                    if(interrupted)return;
                }else{token(0);++bad;}
                signs.undo(old);erase(q,i,bit(j));
            }
        }
    }
    void root(){
        if(plan.m>limit)return;
        if(roots++%period!=N(part))return;
        ++tested;arrange();Board q{};if(!setup(q)){token(BAD);finish(false);return;}
        reached=0;interrupted=false;
        walk(q);visits+=reached;finish(interrupted);
        if(interrupted){
            ++excess;cout<<"H "<<roots<<" "<<s<<" "<<n<<" "<<t<<endl;
        }
    }
    void put(int k,M occupied){
        if(k==plan.k){root();return;}
        int first=k&&plan.p[k]==plan.p[k-1]?pos[k-1]+1:s;
        for(int i=first;i<15;++i)if(!(occupied&bit(i))){
            pos[k]=i;put(k+1,occupied|bit(i));
        }
    }
};
void status(const char *kind,int s,int dup){
    cerr<<kind<<" s "<<s<<" dup "<<dup<<" universe "<<roots<<" checked "<<tested<<" nodes "<<visits<<" arms "<<arms
        <<" sign "<<bad<<" colour "<<solved<<" remaining "<<remain<<" excess "<<excess<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-epoch).count()<<endl;
}
int main(int argc,char**argv){
    assert(argc==5||argc==6);
    const uint16_t one=1;assert(*reinterpret_cast<const unsigned char*>(&one)==1);
    if(argc==6){dump=gzopen(argv[5],"wb2");assert(dump);gzbuffer(dump,1<<18);}
    limit=atoi(argv[1]);part=atoi(argv[2]);period=atoi(argv[3]);cap=atoll(argv[4]);
    int s,d,r,k;
    while(cin>>s>>d>>r>>k){
        vector<Shape> cases(r);
        for(auto& C:cases){for(int& v:C.ang)assert(cin>>v);for(int& v:C.list)assert(cin>>v);}
        for(int j=0;j<k;++j){
            Trial tr;tr.s=s;tr.dup=d;
            Plan& P=tr.plan;
            assert(cin>>P.m>>P.k);
            for(int i=0;i<P.k;++i)assert(cin>>P.p[i]);
            for(int i=0;i<2;++i){
                assert(cin>>P.pure[i]>>P.count[i]);
                for(int l=0;l<P.count[i];++l)assert(cin>>P.x[i][l]>>P.y[i][l]);
            }
            for(auto& C:cases){tr.shape=C;tr.put(0,0);}
            if(j%200==199)status("Partial",s,d);
        }
        status("Done",s,d);
    }
    if(dump)assert(gzclose(dump)==Z_OK);
    cout.flush();assert(cout&&cin.eof());status("END",0,0);return excess?2:0;
}
