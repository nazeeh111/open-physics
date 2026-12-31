// Hermitian lower comparison with rigorous integer round-down.
// Proposal by a floating quotient, acceptance by signed 128-bit arithmetic.
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <vector>
#ifdef NDEBUG
#error Assertions are required
#endif
using namespace std;
using I = int64_t;
using wide = __int128;
constexpr I cap = I(1)<<60;
I mag(I a){assert(a>-cap && a<cap); return a<0?-a:a;}
struct V{
    I x=0,y=0;
    V adj() const{return {x,-y};}
    bool active() const{return x||y;}
    void check() const{mag(x);mag(y);}
};
I divide(wide b,I p,double a) {
    assert(isfinite(a)&&abs(a)<double(cap));
    I m=I(a);
    wide err=b-wide(m)*p;
    if(err<=-mag(p)||err>=mag(p)){
        wide t=b/p;
        assert(t>-cap&&t<cap);
        m=I(t);err=b-t*p;
    }
    assert(-mag(p)<err&&err<mag(p));
    if((m>0 && ((p>0 && err<0)||(p<0 && err>0))) ||
       (m<0 && ((p>0 && err>0)||(p<0 && err<0))))m+=m<0?1:-1;
    err=b-wide(m)*p;
    assert(-mag(p)<err&&err<mag(p)&&(!err||!m||((err>0)==((m>0)==(p>0)))));
    return m;
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    int n,m;
    while(cin>>n>>m){
        assert(n>0&&n<2500&&m>=0);
        vector<vector<V>> H(n,vector<V>(n));
        vector<int> d(n,0),pool(n);for(int i=0;i<n;i++)pool[i]=i;
        for(int t=0;t<m;t++){
            int i,j;I a,b;
            cin>>i>>j>>a>>b;
            assert(cin&&i>=0&&i<=j&&j<n&&!H[i][j].active()&&(i!=j||!b));
            V h{a,b};h.check();assert(h.active());
            H[i][j]=h;H[j][i]=h.adj();
            if(i!=j){d[i]++;d[j]++;}
        }
        int neg=0; I work=0,low=cap;
        vector<int> nb; nb.reserve(n);
        while(!pool.empty()){
            int pos=-1,key=n*3;
            for(int u=0;u<int(pool.size());u++){
                int i=pool[u];
                if(!H[i][i].x)continue;
                int q=d[i]+(mag(H[i][i].x)<(I(1)<<40)?n:0);
                if(key>q){pos=u;key=q;}
            }
            assert(pos>=0);
            int i=pool[pos];
            I peak=0;
            for(int b:pool) if(b!=i)peak=max(peak,max(mag(H[i][b].x),mag(H[i][b].y)));
            if(wide(peak)*peak*8>wide(mag(H[i][i].x))*cap){
                for(int u=0;u<int(pool.size());u++)
                    if(mag(H[pool[u]][pool[u]].x)>mag(H[i][i].x)){pos=u;i=pool[u];}
            }
            pool[pos]=pool.back();pool.pop_back();
            I p=H[i][i].x;
            assert(!H[i][i].y);
            neg+=p<0;low=min(low,mag(p));
            nb.clear();for(int j:pool)if(H[i][j].active())nb.push_back(j);
            int count=int(nb.size());assert(count==d[i]);
            work+=I(count)*(count+1)/2;
            for(int l=0;l<count;l++){
                int j=nb[l];V a=H[j][i];double x=double(a.x)/double(p),y=double(a.y)/double(p);
                for(int k=0;k<=l;k++){
                    int b=nb[k];V h=H[i][b],v=H[j][b];
                    wide re=wide(a.x)*h.x-wide(a.y)*h.y, im=wide(a.x)*h.y+wide(a.y)*h.x;
                    V e{v.x-divide(re,p,x*h.x-y*h.y)-(j==b?2*count:0),
                        v.y-divide(im,p,x*h.y+y*h.x)};
                    e.check();
                    if(j!=b&&e.active()!=v.active()){
                        int delta=e.active()?1:-1;
                        d[j]+=delta;d[b]+=delta;
                    }
                    H[j][b]=e;H[b][j]=e.adj();
                }
            }
            for(int j:nb){H[j][i]=H[i][j]=V{};d[j]--;}
        }
        cout<<neg<<" "<<low<<" "<<work<<"\n";cout.flush();
    }
    assert(cin.eof());
}

