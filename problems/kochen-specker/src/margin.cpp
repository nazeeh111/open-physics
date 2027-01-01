// Extend a common cover on the old 49 rays. For a fixed small supplement
// every chosen old set must still satisfy all the original cover clauses.
#define main original_program
#include "antichain.cpp"
#undef main
#include <array>
#include <map>
#include <string>
#include <utility>
using V=array<int,3>;
const int BASE=49;
M OLD=bit(BASE)-1;
struct Trial:Host {
    map<M,M> base;
    int q0=0;
    void graph(vector<V> v,int target){
        n=int(v.size());assert(n<64&&target>=n-BASE);
        limit=target-n+BASE;
        auto orth=[&](int i,int j){long long d=0;for(int k=0;k<3;++k)d+=1ll*v[i][k]*v[j][k];return d==0;};
        U=bit(n)-1;tri.clear();fill(adj,adj+64,0);
        for(int i=0;i<n;++i){
            if(i==BASE)q0=tri.size();
            for(int j=0;j<i;++j)if(orth(i,j)){
                adj[i]|=bit(j);adj[j]|=bit(i);
                EACH(q,adj[i]&adj[j])tri.push_back(bit(i)|bit(j)|bit(pick(q)));
            }
        }
        t=tri.size();assert(q0==26&&t<64);
    }
    bool extend(M q,M on){
        M off=OLD,missing=0;
        for(int j=BASE;j<n;++j)if(adj[j]&on)off|=bit(j);
        for(int j=q0;j<t;++j)if(!(tri[j]&(q|on)))missing|=bit(j);
        return colour(off,missing,on);
    }
    bool prove(ostream& out,int index,int& nb,int& nw){
        vector<M> waiting,ready;
        for(auto [q,m]:base)waiting.push_back(q);
        out<<"G "<<index<<'\n';nb=nw=0;
        while(!waiting.empty()){
            M q=waiting.back();waiting.pop_back();
            assert(!(q&~OLD));
            auto it=base.find(q);
            if(it!=base.end()&&extend(q,it->second)){
               ready.push_back(q);continue;
            }
            if(works(q)){
               ready.push_back(q);
               out<<"W "<<q<<" "<<choice<<'\n';++nw;continue;
            }
            M C=OLD^q;
            EACH(p,C)if(!works((OLD^C)|bit(pick(p))))C^=bit(pick(p));
            if(wt(C)<=limit){
               out<<"FOUND "<<C<<endl;cerr<<"FOUND "<<index<<" core "<<C<<" old "<<wt(C)<<endl;return false;
            }
            out<<"B "<<C<<'\n';++nb;
            waiting.push_back(q);
            vector<M> remain;
            for(M a:waiting)if(a&C)remain.push_back(a);
            vector<M> test=ready;
            test.insert(test.end(),remain.begin(),remain.end());
            for(M a:waiting)if(!(C&a)){
               M add=C;
               for(M b:test){
                  M d=b&~a;
                  if(wt(d)==1)add&=~d;
               }
               EACH(k,add)remain.push_back(a|bit(pick(k)));
            }
            waiting.swap(remain);
            if(waiting.size()+ready.size()>50000||nb>5000){cerr<<"Interrupted for size at "<<index<<endl;return false;}
        }
        out<<"E "<<nb<<" "<<nw<<" "<<ready.size()<<'\n';
        return true;
    }
};
int main(int argc,char**argv){
    assert(argc==7);
    int k=atoi(argv[1]),first=atoi(argv[2]),last=atoi(argv[3]);
    ifstream h(argv[4]),f(argv[5]);assert(k>=1&&k<=10&&first>=1&&h&&f);
    ofstream out(argv[6]);assert(out);
    Trial work;vector<V> v(BASE+k);
    for(int i=0;i<BASE;++i)for(auto& x:v[i])assert(h>>x);
    M omitted,marked;
    while(h>>omitted>>marked)assert(work.base.emplace(omitted,marked).second);
    assert(h.eof()&&work.base.size()==529);
    auto start=chrono::steady_clock::now();
    int index=0,b=0,w=0,units=0;
    while(f>>v[BASE][0]){
        for(int i=BASE;i<BASE+k;++i)for(int j=0;j<3;++j)if(i!=BASE||j)assert(f>>v[i][j]);
        ++index;if(index<first||index>last)continue;
        work.graph(v,30);
        int a,c;
        if(!work.prove(out,index,a,c))return 2;
        ++units;b+=a;w+=c;
        if(index%100==0||index==first){
            out.flush();assert(out);
            cerr<<index<<" units "<<units<<" blockers "<<b<<" alternative "<<w<<" time "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
        }
    }
    assert(f.eof()&&units>0&&units==min(last,index)+1-first);
    out.flush();assert(out);
    cerr<<"END patterns "<<index<<" checked "<<units<<" blockers "<<b<<" alternative "<<w<<endl;
    return 0;
}
