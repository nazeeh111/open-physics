// Rejection-free single-sector heat bath for uniform binary CSS check costs.
// Training uses just the measured check bits. Test paths never update the table.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <random>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
static void require(bool x) { if(!x) throw runtime_error("invariant failed"); }
struct Bath {
    int n,m,r,d;
    vector<vector<int>> around, touch, flags;
    vector<int> logical;
    vector<double> rate;
    vector<vector<int>> bucket;
    vector<int> slot, cnt;
    string syndrome, initial;
    int parity;
    mt19937_64 gen;
    Bath(int n_,int m_,int r_,double beta,uint64_t seed):n(n_),m(m_),r(r_),around(n),touch(m),
        flags(n),logical(n),slot(n),cnt(n),syndrome((m+r+7)/8,0),initial(syndrome),gen(seed){
        for(int i=0;i<n;i++) {
            int w,h;
            cin>>logical[i]>>w;
            if(i==0) d=w;
            require(d==w);
            while(w--) { int j;cin>>j; require(j>=0&&j<m);around[i].push_back(j);touch[j].push_back(i); }
            cin>>h;
            while(h--) {int j;cin>>j;require(j>=m&&j<m+r);flags[i].push_back(j);}
        }
        require(bool(cin)&&d>0);
        bucket.resize(d+1);
        for(int k=0;k<=d;++k) rate.push_back(1/(1+exp(beta*(d-2*k))));
    }
    inline double unit(){return ((gen()>>12)+0.5)*0x1p-52;}
    inline bool bit(int j) const {return (static_cast<unsigned char>(syndrome[j/8])>>(j%8))&1;}
    inline void flip(int j){syndrome[j/8]^=char(1<<(j%8));}
    void reset(){
        for(auto& b:bucket)b.clear();
        for(int i=0;i<n;i++){slot[i]=i;cnt[i]=0;bucket[0].push_back(i);}
        syndrome=initial; parity=0;
    }
    void move(int q,int step){
        auto &b=bucket[cnt[q]];
        int j=b.back();
        b[slot[q]]=j; slot[j]=slot[q];
        b.pop_back(); cnt[q]+=step;
        auto &t=bucket[cnt[q]];
        slot[q]=int(t.size());t.push_back(q);
    }
    double total() const {
        double out=0;
        for(int j=0;j<=d;j++) out+=rate[j]*double(bucket[j].size());
        return out;
    }
    int event(double mass){
        double u=unit()*mass;
        int k=0;
        for(;k<d;k++){
            double w=rate[k]*bucket[k].size();
            if(u<w) break;
            u-=w;
        }
        while(bucket[k].empty()){require(k>0);--k;}
        const int i=bucket[k][size_t(unit()*bucket[k].size())];
        for(int j:around[i]){
            int step=bit(j)?-1:1;
            flip(j);
            for(int q:touch[j]) move(q,step);
        }
        for(int j:flags[i])flip(j);
        parity^=logical[i];
        return i;
    }
    void audit(const vector<int>& e) const {
        vector<int> exact(m+r,0);
        int y=0;
        for(int q=0;q<n;++q) if(e[q]){
            y^=logical[q];
            for(auto j:around[q])exact[j]^=1;
            for(auto j:flags[q])exact[j]^=1;
        }
        require(y==parity);
        for(int j=0;j<m+r;j++)require(bit(j)==exact[j]);
        double mass=0;
        for(int q=0;q<n;++q){
            int w=0; for(int j:around[q])w+=exact[j];
            require(cnt[q]==w && bucket[w][slot[q]]==q);
            mass+=rate[w];
        }
        require(abs(total()-mass)<1e-9*(1+mass));
    }
    // Greedy parity using only final syndrome. Any unresolved component
    // uses the fixed right inverse with target parity zero.
    int greedy(){
        string before=syndrome;
        int label=0;
        for(;;){
            int best=d/2, q=-1;
            for(int i=0;i<n;++i){
                int u=0;for(int j:around[i])u+=bit(j);
                if(u>best){best=u;q=i;if(u==d)break;}
            }
            if(q<0)break;
            for(int j:around[q])flip(j);
            label^=logical[q];
        }
        syndrome=before;
        return label;
    }
};
int main(){
    int tasks;
    if(!(cin>>tasks))return 2;
    while(tasks--){
        int n,m,r,train,test,nt;
        uint64_t seed;
        double beta;
        cin>>n>>m>>r>>beta>>seed>>train>>test>>nt;
        require(n>0&&test>0&&nt>0);
        vector<double> times(nt);
        for(double &t:times)cin>>t;
        Bath b(n,m,r,beta,seed);
        vector<unordered_map<string,int>> vote(nt);
        vector<int> hits(nt),correct(nt),raw(nt),fallback(nt);
        uint64_t events=0,checked=0;
        vector<int> error(n);
        for(int path=0;path<train+test;path++){
            b.reset();
            const bool audit=path<8||path==train;
            if(audit)fill(error.begin(),error.end(),0);
            double now=0;
            double mass=b.total(), next=-log(b.unit())/mass;
            for(int i=0;i<nt;i++){
                while(next<=times[i]){
                    now=next;
                    int q=b.event(mass);
                    ++events;
                    if(audit){error[q]^=1; b.audit(error);++checked;}
                    mass=b.total(); next=now-log(b.unit())/mass;
                }
                if(path<train){vote[i][b.syndrome]+=1-2*b.parity;continue;}
                auto it=vote[i].find(b.syndrome);
                int base=b.greedy(),guess=base;
                if(it!=vote[i].end() && it->second!=0) {
                    guess=it->second<0;
                    hits[i]++;
                }
                correct[i]+=guess==b.parity;
                raw[i]+=!b.parity;
                fallback[i]+=base==b.parity;
            }
        }
        cout<<events<<" "<<checked;
        for(int i=0;i<nt;i++)
            cout<<" "<<correct[i]<<" "<<hits[i]<<" "<<raw[i]<<" "<<fallback[i]<<" "<<vote[i].size();
        cout<<"\n"<<flush;
    }
    return 0;
}
