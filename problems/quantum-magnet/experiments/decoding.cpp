// Exact continuous-time jump simulation of a commuting CSS check list.
// The input rows give the syndrome and the two families of parity readouts.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

using namespace std;
struct Rng {
    uint64_t v;
    uint64_t next(){
        uint64_t z=(v+=0x9e3779b97f4a7c15ULL);
        z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;
        z=(z^(z>>27))*0x94d049bb133111ebULL;
        return z^(z>>31);
    }
    double unit(){return ((next()>>12)+0.5)*0x1.0p-52;}
};
struct Model {
    int n,m,h;
    vector<vector<int>> touch, incident;
    vector<vector<int>> parity;
    Model(){
        cin>>n>>m>>h;
        assert(n>0 && m>0 && h>0 && h%2);
        touch.resize(3*n);
        incident.resize(m);
        parity.resize(3*n);
        for(int i=0;i<m+2*h;i++){
            int p,w;
            cin>>p>>w;
            assert(p==1 || p==2);
            for(int j=0;j<w;j++){
                int q;cin>>q;
                assert(q>=0 && q<n);
                for(int axis=1;axis<=3;axis++) if(axis!=p){
                    int a=3*q+axis-1;
                    if(i<m){
                        touch[a].push_back(i);
                        incident[i].push_back(a);
                    }else parity[a].push_back(i-m);
                }
            }
        }
    }
};
struct State {
    const Model& model;
    vector<int> de,pos;
    array<vector<int>,13> indices;
    vector<unsigned char> syn,votes;
    int cost=0;
    State(const Model& a):model(a),de(a.n*3),pos(a.n*3),syn(a.m),votes(2*a.h){
        for(int i=0;i<model.n*3;i++){
            de[i]=int(model.touch[i].size());
            insert(i);
        }
    }
    void insert(int i){
        assert(-6<=de[i] && de[i]<=6);
        auto &group=indices[de[i]+6];
        pos[i]=int(group.size());
        group.push_back(i);
    }
    void flip(int a){
        int old=cost+de[a];
        for(int b:model.parity[a]) votes[b]^=1;
        for(int v:model.touch[a]){
            int sign=syn[v]? -1:1;
            syn[v]^=1;
            cost+=sign;
            for(int i:model.incident[v]){
                auto &group=indices[de[i]+6];
                int k=pos[i],j=group.back();
                assert(group[k]==i);
                group[k]=j;
                group.pop_back();
                pos[j]=k;
                de[i]-=2*sign;
                insert(i);
            }
        }
        assert(old==cost);
    }
    int read() const {
        auto mid=votes.begin()+model.h;
        int px=accumulate(mid,votes.end(),0)>model.h/2;
        int pz=accumulate(votes.begin(),mid,0)>model.h/2;
        return px+2*pz;
    }
    int corrected() const {
        // Use measured signs only to choose moves. Never consult the trajectory.
        // Repeat a fixed ordered sweep until no single move lowers energy.
        auto live=syn, v=votes;
        bool more=true;
        int remaining=cost;
        while(more && remaining){
            more=false;
            for(int i=0;i<3*model.n && remaining;i++){
                int change=0;
                for(int j:model.touch[i]) change+=live[j]?-1:1;
                if(change>=0) continue;
                remaining+=change;
                for(int j:model.touch[i]) live[j]^=1;
                for(int j:model.parity[i]) v[j]^=1;
                more=true;
            }
        }
        assert(remaining>=0);
        auto mid=v.begin()+model.h;
        return int(accumulate(mid,v.end(),0)>model.h/2)
             + 2*int(accumulate(v.begin(),mid,0)>model.h/2);
    }
    void verify() const {
        assert(cost==accumulate(syn.begin(),syn.end(),0));
        for(int i=0;i<3*model.n;i++){
            int d=0;
            for(int j:model.touch[i]) d+=syn[j]?-1:1;
            assert(d==de[i] && indices[d+6][pos[i]]==i);
        }
    }
};

int main(){
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    Model model;
    int ncases=0;
    cin>>ncases;
    for(int c=0;c<ncases;c++){
        double beta;
        int trials,nt;
        uint64_t seed;
        cin>>beta>>trials>>seed>>nt;
        vector<double> times(nt);
        for(auto &x:times) cin>>x;
        assert(cin && trials>0 && nt>0);
        array<double,13> rate{};
        for(int i=0;i<13;i++) rate[i]=exp2(-beta*max(i-6,0));
        State initial(model);
        for(int r=0;r<trials;r++){
            Rng rng{seed+0xd8df075a862a2fc7ULL*uint64_t(r)};
            State st=initial;
            double t=0;
            int j=0, hits=0;
            while(j<nt){
                double sum=0;
                for(int u=0;u<13;u++) sum+=rate[u]*st.indices[u].size();
                t-=log(rng.unit())/sum;
                while(j<nt && times[j]<t){
                    cout<<st.read()<<' '<<st.corrected()<<' '<<st.cost<<' '<<hits<<' ';
                    j++;
                }
                if(j==nt) break;
                double u=rng.unit()*sum;
                int b=0;
                while(b<13 && u>=st.indices[b].size()*rate[b]){
                    u-=st.indices[b].size()*rate[b]; b++;
                }
                assert(b<13 && !st.indices[b].empty());
                int idx=min(int(st.indices[b].size())-1,int(u/rate[b]));
                st.flip(st.indices[b][idx]);
                hits++;
                if(r==0 && (hits%2048)==1) st.verify();
            }
            if(r%32==0) st.verify();
            cout<<'\n';
        }
        cout.flush();
    }
}
