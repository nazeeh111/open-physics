// Discover exact small covers by column generation. Floating pivot decisions
// are hints only. The exported weights and coverage checks are integral.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <iostream>
#include <string>
#include <numeric>
#include <vector>
#include <chrono>
#include <cstdint>
#ifdef NDEBUG
#error Enable assertions
#endif
using namespace std;
using M=uint32_t;
using L=int64_t;
int first(M z){assert(z);return __builtin_ctz(z);}
int countM(M x){return __builtin_popcount(x);}
M b(int i){return M(1)<<i;}
#define FOR(t,q) for(M t=(q);t;t&=t-1)
struct Event{M basis,required;int cost;};
struct Problem{
    int n=0;
    M adj[31]{};
    vector<M> tri;
    explicit Problem(string s){
        n=s[0]-63;assert(n>=3&&n<=30);
        int z=0;
        for(int j=0;j<n;++j)for(int i=0;i<j;++i,++z)if((s[1+z/6]-63)&(32>>(z%6))){
            adj[i]|=b(j);adj[j]|=b(i);
        }
        for(int k=0;k<n;++k)FOR(v,adj[k]&(b(k)-1)){
            int j=first(v);
            FOR(u,adj[j]&adj[k]&(b(j)-1))tri.push_back(b(first(u))|b(j)|b(k));
        }
    }
    void sets(vector<M>& out,M on,M available){
        out.push_back(on);
        FOR(v,available){
            int i=first(v);
            sets(out,on|b(i),(v&(v-1))&~adj[i]);
        }
    }
    vector<Event> terms(int p){
        vector<Event> E;
        for(M u:tri)if(!(u&b(p))){
            M H=0;FOR(x,u)H|=adj[first(x)];
            H&=~(adj[p]|u);
            E.push_back({u,0,121321});
            FOR(v,H){
                int i=first(v);
                E.push_back({u,b(i),50715});
                FOR(w,(v&(v-1))&~adj[i]){
                    int j=first(w);
                    if(countM((adj[i]|adj[j])&u)>=2)E.push_back({u,b(i)|b(j),22378});
                }
            }
        }
        return E;
    }
    // The basis of the LP is an m by m matrix of columns. Rows for
    // independent sets enter only if the current prices do not cover them.
    bool solve(int pole,int no){
        vector<Event> E=terms(pole);int m=E.size();
        vector<M> S;sets(S,b(pole),(b(n)-1)&~(b(pole)|adj[pole]));
        vector<vector<double>> D(m,vector<double>(m,0.0));
        vector<double> r(m),w(m),price(m);
        vector<int> basic(m);
        for(int i=0;i<m;++i){
            D[i][i]=1;r[i]=E[i].cost;basic[i]=-1;
        }
        for(int step=0;step<2500;++step){
            fill(price.begin(),price.end(),0);
            double opt=0;
            for(int i=0;i<m;++i)if(basic[i]>=0){
                opt+=r[i];for(int j=0;j<m;++j)price[j]+=D[i][j];
            }
            if(opt>=292893-1e-4)return false;
            vector<int> used;
            for(int i=0;i<m;++i)if(abs(price[i])>1e-8)used.push_back(i);
            int col=-1;double gain=1.e-8;vector<int> hits;
            for(int i=0;i<m;++i)if(-price[i]>gain){gain=-price[i];col=-2-i;}
            for(int k=0;k<int(S.size());++k){
                M a=S[k];double z=1;
                for(int i:used)if(!(E[i].basis&a)&&!(E[i].required&~a))z-=price[i];
                if(z>gain+1.e-8){gain=z;col=k;}
                if(gain>.99999999)break;
            }
            if(col==-1){
                // Try small denominators first. Accept only an exact strict win.
                for(L scale:{1,2,3,4,5,6,8,10,12,20,30,60,120,360,2520,1000000}){
                    vector<L> a(m);L obj=0;
                    for(int i:used){a[i]=max<L>(0,llround(price[i]*scale));obj+=a[i]*E[i].cost;}
                    if(obj>=scale*292893)continue;
                    bool good=true;
                    for(M q:S){
                        L total=0;
                        for(int i:used)if(!(q&E[i].basis)&&!(E[i].required&~q))total+=a[i];
                        if(total<scale){good=false;break;}
                    }
                    if(!good)continue;
                    cout<<"["<<no<<","<<pole<<","<<scale<<",[";
                    bool comma=false;
                    for(int i:used)if(a[i]){
                        if(comma)cout<<',';
                        comma=true;
                        cout<<'['<<E[i].basis<<','<<E[i].required<<','<<a[i]<<']';
                    }
                    cout<<"]]"<<endl;
                    cerr<<no<<" n "<<n<<" bases "<<tri.size()<<" pole "<<pole<<" weight "<<obj<<"/"<<scale<<" terms "<<used.size()<<" sets "<<S.size()<<" steps "<<step<<endl;
                    return true;
                }
                return false;
            }
            if(col<0)hits.push_back(-2-col);
            else for(int j=0;j<m;++j)if(!(E[j].basis&S[col])&&!(E[j].required&~S[col]))hits.push_back(j);
            fill(w.begin(),w.end(),0);
            int leave=-1;double best=1.e50;
            for(int i=0;i<m;++i){
                for(int j:hits)w[i]+=D[i][j];
                if(w[i]>1e-8){
                    double dist=r[i]/w[i];
                    if(dist<best-1e-6){best=dist;leave=i;}
                }
            }
            if(leave<0)return false;
            auto& y=D[leave];
            double delta=w[leave];r[leave]/=delta;
            for(double& x:y)x/=delta;
            for(int i=0;i<m;++i)if(i!=leave&&abs(w[i])>1e-10){
                r[i]-=w[i]*r[leave];
                for(int j=0;j<m;++j)D[i][j]-=w[i]*y[j];
            }
            basic[leave]=col;
        }
        return false;
    }
};
int main(int argc,char**argv){
    int h=0,done=0;string row;
    while(cin>>row){
        Problem p(row);vector<int> order(p.n);iota(order.begin(),order.end(),0);
        stable_sort(order.begin(),order.end(),[&](int i,int j){return countM(p.adj[i])>countM(p.adj[j]);});
        ++h;bool found=false;
        for(int v:order){
            if(argc==2&&v!=atoi(argv[1]))continue;
            if(p.solve(v,h)){++done;found=true;break;}
        }
        if(!found)cerr<<"Open "<<h<<endl;
    }
    cerr<<"END "<<done<<" of "<<h<<endl;
    return 0;
}
