// Generate rational coordinate split trees, using squared direction cosines.
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <sstream>
#include <algorithm>
#include <array>
#include <string>
using namespace std;
#ifndef MAXORDER
#define MAXORDER 22
#endif
constexpr int M=MAXORDER, W=90000000;
using L=long long;
using U=unsigned;
int id(U a){return __builtin_ctz(a);}
U bit(int p){return 1u<<p;}
#define FOR(a,u) for(U a=u;a;a&=a-1)
int key(int i,int j){return min(i,j)*M+max(i,j);}
struct Limits{int a[M*M]{},b[M*M]{};};
struct Failure{};
struct Search {
    U adj[M];vector<U> triples;
    vector<array<int,3>> add,mult;
    vector<pair<int,int>> pairtest;
    int calls=0,budget=0,n=0;
    int shortest(U on,U off,int lim){
        U possible=0;
        for(U t:triples)if(!(t&on)){
            U a=t&~off;
            if(!a)return 1;
            if(!(a&(a-1)))possible|=a;
        }
        if(lim<=1)return 7;
        int best=7;
        FOR(m,possible){
            int i=id(m);
            best=min(best,1+shortest(on|bit(i),off|adj[i],min(best-1,lim)-1));
            if(best==2)break;
        }
        return best;
    }
    void init(Limits& s){
        for(int i=0;i<n;++i){
            s.a[key(i,i)]=s.b[key(i,i)]=W;
            FOR(w,adj[i]&(bit(i)-1)){
                int j=id(w);
                FOR(m,adj[j]&adj[i]&(bit(j)-1)){
                    int k=id(m);triples.push_back(bit(i)|bit(j)|bit(k));
                    for(int p=0;p<n;++p)add.push_back({key(p,i),key(p,j),key(p,k)});
                }
                for(int p=0;p<n;++p)pairtest.emplace_back(key(p,i),key(p,j));
                FOR(a,adj[i]^bit(j))FOR(b,adj[j]^bit(i))if(id(a)!=id(b))
                  mult.push_back({key(id(a),id(b)),key(j,id(a)),key(i,id(b))});
            }
        }
        for(int i=0;i<n;++i)for(int j=0;j<i;++j){
            int u=key(i,j);
            if(!(adj[i]&bit(j))){
                int k=shortest(bit(i)|bit(j),adj[i]|adj[j],5);
                constexpr int cap[]={0,0,W/9,W/5,W/10000*3113,W/100*49,W,W};
                s.b[u]=cap[k];
            }
        }
    }
    bool close(Limits& s){
        auto& a=s.a;auto& b=s.b;
        bool change=false;
        auto impose=[&](int i,L l,L h){
            if(l>b[i]||h<a[i]||l>h||(l>=W&&i/M!=i%M))throw Failure{};
            if(l>a[i]){a[i]=int(l);change=true;}
            if(h<b[i]){b[i]=int(h);change=true;}
        };
        auto inv=[&](int x,int i,int j){
            if(a[j]>=W)throw Failure{};
            L lo=b[j]==W?0:W-(L(W)*b[x]+W-1-b[j])/(W-b[j]);
            L hi=W-L(W)*a[x]/(W-a[j]);
            impose(i,lo,hi);
        };
        try{
            for(int pass=0;pass<48;++pass){
                change=false;
                for(auto [i,j,k]:add){
                    int lo=W-b[i]-b[j]-b[k], hi=W-a[i]-a[j]-a[k];
                    if(lo>0||hi<0)throw Failure{};
                    for(int p:{i,j,k})impose(p,b[p]+lo,a[p]+hi);
                }
                for(auto [i,j]:pairtest){
                    impose(i,0,W-a[j]);impose(j,0,W-a[i]);
                }
                for(auto [x,i,j]:mult){
                    impose(x,L(W-b[i])*(W-b[j])/W,(L(W-a[i])*(W-a[j])+W-1)/W);
                    if(!b[x])throw Failure{};
                    inv(x,i,j);inv(x,j,i);
                }
                if(!change)break;
            }
            return true;
        }catch(Failure){return false;}
    }
    bool solve(Limits s,string& proof,int depth,int rule){
        if(++calls>budget)return false;
        if(!close(s)){proof="[]";return true;}
        if(!depth)return false;
        int v=-1;L top=1;
        for(auto [x,i,j]:mult)for(int u:{i,j}){
            L score=s.b[u]-s.a[u];
            if(rule==1&&u<M)score*=3;
            if(rule==2){
                int q=__builtin_popcount(adj[u/M])+__builtin_popcount(adj[u%M]);
                score*=q*q;
            }
            if(rule==3)score=score*(2*W-s.b[u]-s.a[u])/W;
            if(score>top&&s.b[u]-s.a[u]>=2){v=u;top=score;}
        }
        if(v<0)return false;
        int mid=(s.a[v]+s.b[v])/2;
        string left,right;
        Limits small=s;small.b[v]=mid;
        if(!solve(small,left,depth-1,rule))return false;
        s.a[v]=mid;if(!solve(s,right,depth-1,rule))return false;
        proof="["+to_string(v/M)+","+to_string(v%M)+","+to_string(mid)+","+left+","+right+"]";
        return true;
    }
};
int main(int argc,char**argv){
    assert(argc==3);
    int d=atoi(argv[1]),budget=atoi(argv[2]);
    int row,n,idx=0,ok=0,open=0,total=0;
    while(cin>>row>>n){
        Search g;g.n=n;assert(3<=n&&n<=M);
        for(int i=0;i<n;++i)assert(cin>>g.adj[i]);
        Limits s;g.init(s);
        string proof;int best=1000000,sum=0;
        for(int rule:{0,1,2,3}){
            g.calls=0;g.budget=min(budget,best-1);
            string t;
            if(g.solve(s,t,d,rule)){proof=t;best=g.calls;}
            sum+=g.calls;
            if(best<=7)break;
        }
        ++idx;total+=sum;
        if(proof.empty()){
            ++open;cout<<"["<<row<<",\"?\",null]\n";
        }else{++ok;cout<<"["<<row<<",\"I\","<<proof<<"]\n";}
        if(idx%100==0||idx==1){cout.flush();cerr<<idx<<" proved "<<ok<<" open "<<open<<" calls "<<total<<endl;}
    }
    assert(cin.eof());cout.flush();assert(cout);
    cerr<<"END "<<idx<<" proved "<<ok<<" open "<<open<<" calls "<<total<<endl;
}
