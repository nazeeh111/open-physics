// Check a finite set cover on omission masks. Order of certificate rows
// is immaterial. Reconstruct perpendicular pairs and triples over Z.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
#include <unordered_map>
#ifdef NDEBUG
#error Assertions required
#endif
using namespace std;
using U=uint64_t;using V=array<long long,3>;
int pop(U x){return __builtin_popcountll(x);}
U bit(int i){return U(1)<<i;}
long long inner(const V& x,const V& y){return x[0]*y[0]+x[1]*y[1]+x[2]*y[2];}
long long totalB=0,totalW=0;
int peak=0;
void run(int ix,int n,int bound,int pole){
#ifdef PINS
    U demand,exclude;
    assert(cin>>demand>>exclude);
#endif
    assert(3<=n&&n<64&&1<=bound&&bound<=n&&pole>=-1&&pole<n);
#ifdef PINS
    assert(demand<bit(n)&&exclude<bit(n)&&!(demand&exclude));
#endif
    vector<V> A(n);
    vector<U> E,T;
    for(auto& v:A){
        for(auto& i:v)assert(cin>>i&&-12000<=i&&i<=12000);
        assert(inner(v,v)>0);
    }
    for(int i=0;i<n;++i)for(int j=0;j<i;++j){
        auto q=inner(A[i],A[j]);
        assert(q*q<inner(A[i],A[i])*inner(A[j],A[j]));
        if(!q){
            E.push_back(bit(i)|bit(j));
            for(int k=0;k<j;++k)if(!inner(A[i],A[k])&&!inner(A[j],A[k]))
                T.push_back(bit(i)|bit(j)|bit(k));
        }
    }
#ifdef GROUPS
    char tag;int row;
    assert(n==53&&bound==23&&pole==-1);
    assert(cin>>tag>>row&&tag=='G'&&row==ix);
#endif
    vector<U> B;
    set<U> covers;
    char c;
    while(cin>>c){
        if(c=='E')break;
        U a;assert(cin>>a&&a<bit(n));
#ifdef GROUPS
        assert(a<bit(49));
#endif
        if(c=='B'){
            assert(a);B.push_back(a);
            if(pop(a)<=bound)cout<<"SMALL "<<ix<<' '<<a<<'\n';
        }else{
#ifdef GROUPS
            int size;assert(cin>>size&&size>=1&&size<=53);
            U common=bit(n)-1;
            for(int j=0;j<size;++j){
#endif
            U chosen;assert(c=='W'&&cin>>chosen&&chosen<bit(n)&&!(a&chosen));
            assert(pole<0||!(chosen&bit(pole)));
#ifdef PINS
            assert(!(chosen&exclude)&&!(demand&~(chosen|a)));
#endif
            for(U x:E)assert((x&chosen)!=x);
            for(U x:T)assert(x&(chosen|a));
#ifdef GROUPS
            common&=chosen;
            }
            assert(pop(common)<=1);
#endif
            assert(covers.insert(a).second);
        }
    }
    size_t nb,nw;assert(c=='E'&&cin>>nb>>nw&&nb==B.size()&&nw==covers.size());
    // Every complement of an admissible set contains a transversal of
    // the large blocks, unless the set contains a reported small block.
    // The minimum transversals are formed using only the blocks.
    vector<U> F{0};
    for(U b:B){
        unordered_map<U,U> omit;
        vector<U> G;
        for(U f:F)if(U x=f&b){
            G.push_back(f);
            if(pop(x)==1)omit[f^x]|=x;
        }
        for(U f:F)if(!(f&b)){
            U left=b;
            for(U sub=f;;sub=(sub-1)&f){
                auto t=omit.find(sub);
                if(t!=omit.end())left&=~t->second;
                if(!sub||!left)break;
            }
            while(left){
                G.push_back(f|(left&-left));left&=left-1;
            }
        }
        F.swap(G);
        peak=max(peak,int(F.size()));
    }
    assert(F.size()==covers.size());
    for(U f:F)assert(covers.erase(f)==1);
    assert(covers.empty());
    totalW+=nw;totalB+=nb;
}
int main(){
    int n,cap,p,id=0;
    while(cin>>n){
#ifdef PINS
        assert(cin>>cap);p=-1;
#else
        assert(cin>>cap>>p);
#endif
        run(++id,n,cap,p);
        if(id%100==0)cerr<<id<<" families verified"<<endl;
    }
    assert(cin.eof()&&!cin.bad()&&id>0);
    cout<<"END "<<id<<" sets "<<totalB<<" blocks "<<totalW
#ifdef GROUPS
    <<" lists "
#else
    <<" colourings "
#endif
    <<peak<<" peak"<<endl;
    assert(cout);return 0;
}
