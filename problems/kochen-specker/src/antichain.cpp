// Prove a fixed finite host has no small KS subset. On the complement
// side maintain the minimal hitting sets for a growing family of large sets.
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
using M=uint64_t;
M bit(int x){return M(1)<<x;}
int pick(M x){assert(x);return __builtin_ctzll(x);}
int wt(M x){return __builtin_popcountll(x);}
#define EACH(k,m) for(M k=(m);k;k&=k-1)
struct Host{
    M U,adj[64]{},choice=0;
    vector<M> tri;
    int n,e,t,limit;
    void read(istream& f){
        assert(f>>n>>e>>t>>limit&&n>0&&n<64&&t<=64&&limit<=n);
        U=bit(n)-1;
        for(int i=0;i<e;++i){
            int a,b;assert(f>>a>>b&&a>=0&&a<b&&b<n);
            adj[a]|=bit(b);adj[b]|=bit(a);
        }
        for(int i=0;i<t;++i){
            int a,b,c;assert(f>>a>>b>>c&&a>=0&&a<b&&b<c&&c<n);
            tri.push_back(bit(a)|bit(b)|bit(c));
        }
    }
    bool colour(M off,M need,M on){
        if(!need){choice=on;return true;}
        int best=4;M opts=0;
        EACH(v,need){
            M q=tri[pick(v)]&~off;
            if(!q)return false;
            if(wt(q)<best){opts=q;best=wt(q);}
        }
        EACH(w,opts){
            int i=pick(w);M left=need;
            EACH(a,need)if(tri[pick(a)]&bit(i))left^=bit(pick(a));
            if(colour(off|adj[i],left,on|bit(i)))return true;
        }
        return false;
    }
    bool works(M omitted){
        M need=0;
        for(int i=0;i<t;++i)if(!(tri[i]&omitted))need|=bit(i);
        return colour(omitted,need,0);
    }
    bool cover(ostream& out){
        vector<M> task{0},ok;
        int saved=0,k=0;
        while(!task.empty()){
            M q=task.back();task.pop_back();
            if(works(q)){
                out<<"W "<<q<<" "<<choice<<"\n";
                ++saved;ok.push_back(q);continue;
            }
            M C=U^q;
            EACH(v,C)if(!works((U^C)|bit(pick(v))))C^=bit(pick(v));
            if(wt(C)<=limit){out<<"FAIL "<<C<<endl;return false;}
            out<<"B "<<C<<"\n";++k;
            task.push_back(q);
            vector<M> next;
            for(M p:task)if(p&C)next.push_back(p);
            vector<M> tests=ok;tests.insert(tests.end(),next.begin(),next.end());
            for(M p:task)if(!(p&C)){
                M add=C;
                for(M h:tests){
                    M d=h&~p;
                    if(wt(d)==1)add&=~d;
                }
                EACH(v,add)next.push_back(p|bit(pick(v)));
            }
            task.swap(next);
            if(k%10==0)cerr<<"step "<<k<<" pool "<<task.size()<<" checked "<<saved<<endl;
            if(task.size()+ok.size()>200000||k>2000)return false;
        }
        out<<"E "<<k<<" "<<saved<<endl;
        cerr<<"verified "<<k<<" blockers "<<saved<<" colourings"<<endl;
        return true;
    }
};
int main(int argc,char**argv){
    for(int i=1;i<argc;++i){
        Host H;
        string path=argv[i];
        ifstream f(path);assert(f);H.read(f);
        ofstream o(path+".cover");assert(o);
        cerr<<path<<endl;
        if(!H.cover(o))return 2;
    }
    return 0;
}
