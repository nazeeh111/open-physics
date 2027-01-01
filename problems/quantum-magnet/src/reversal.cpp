// Continuous single-bit heat bath on the 46-bit selector.
// Exact marginal on x=L/2 by connected components of the realized clock list.
// Every bit is live, including every flag and auxiliary sheet.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <set>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;
using V=array<int,3>;
constexpr V ex[3]={{1,0,0},{0,1,0},{0,0,1}};
V add(V x,V y,int k=1){for(int i=0;i<3;i++)x[i]+=k*y[i];return x;}
int dot(V a,V b){return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];}
int bit(U x,int i){return int((x>>i)&1u);}
struct RNG{
    U key;
    U integer(){
        U x=(key+=0x9e3779b97f4a7c15ULL);
        x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
        x=(x^(x>>27))*0x94d049bb133111ebULL;
        return x^(x>>31);
    }
    double unif(){return (double(integer()>>12)+0.5)*0x1p-52;}
    double wait(double rate){return -log(unif())/rate;}
    int letter(){
        // Exact uniform choice from 46 by rejection.
        for(;;){int k=integer()&63;if(k<46)return k;}
    }
};
struct PairRead {
    int a,b,s,d,e;
    int compare(U f,int &bad) const{
        int u=bit(f,a),v=bit(f,b);
        if(u!=v)return bit(f,s)==u?-1:1;
        bool left=bit(f,d)!=u,right=bit(f,e)!=v;
        if(left && right){bad++;return 0;}
        return right-left;
    }
};
struct Rule{
    int i,j,k;
    PairRead xy,sc,dc;
    int r4,r8,r12;
};
struct Model {
    vector<V> forms;
    map<V,int> id;
    vector<Rule> rules;
    int prim[3],axis[46],reach[46];
    V step[46][2];
    vector<array<int,3>> anchors;
    int X;
    Model(){
        set<V> words;
        for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i!=j){
            int k=3-i-j;
            V a=ex[i],b=ex[j],c=ex[k];
            auto record=[&](V u,V v){
                for(V t:{u,v,add(u,v),add(v,u,2),add(u,v,2)})words.insert(t);
            };
            record(a,b);record(add(a,b),c);record(add(a,b,2),c);
            for(int h:{4,8,12})words.insert(add(a,b,h));
        }
        assert(words.size()==43);
        for(auto a:words){id[a]=int(forms.size());forms.push_back(a);}
        for(int i=0;i<3;i++)prim[i]=id.at(ex[i]);
        X=prim[0];
        for(int u=0;u<46;u++){
            V w=u<43?forms[u]:ex[u-43];
            int piv=0;
            while(piv<3 && w[piv]!=1)piv++;
            assert(piv<3);
            int n=0,mask=0;
            for(int a=0;a<3;a++)if(a!=piv){
                step[u][n++]=add(ex[a],ex[piv],-w[a]);
                if(w[a])mask|=1<<a;
            }
            axis[u]=piv;
            reach[u]=u>=43?2:(u==prim[piv]?7:0);
            if(u<43 && mask){
                anchors.push_back({u,prim[piv],mask});
                if(w[0]+w[1]+w[2]==2)
                    for(int i=0;i<3;i++)if(i!=piv && w[i])
                        anchors.push_back({u,prim[i],1<<piv});
            }
        }
        for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i!=j){
            int k=3-i-j;
            V a=ex[i],b=ex[j],c=ex[k];
            auto read=[&](V u,V v){
                return PairRead{id.at(u),id.at(v),id.at(add(u,v)),
                                id.at(add(v,u,2)),id.at(add(u,v,2))};
            };
            rules.push_back({i,j,k,read(a,b),read(add(a,b),c),read(add(a,b,2),c),
                             id.at(add(a,b,4)),id.at(add(a,b,8)),id.at(add(a,b,12))});
        }
    }
    int at(U f,int flags,int odd) const{
        int bad=0;
        for(int i=0;i<3;i++){
            bad+=bit(flags,i)*bit(f,prim[i]);
            bad+=bit(odd,i)*bit(f,prim[i]);
        }
        for(auto &a:anchors)if((flags&a[2])==a[2])bad+=bit(f,a[0])!=bit(f,a[1]);
        int cmp[3][3]={};
        for(auto &r:rules)cmp[r.i][r.j]=r.xy.compare(f,bad);
        for(auto &r:rules){
            int i=r.i,j=r.j,k=r.k;
            int a=bit(f,prim[i]),b=bit(f,prim[j]),c=bit(f,prim[k]);
            if(bit(flags,j)&&!bit(flags,i))bad+=bit(f,r.xy.d)==a;
            int ab=cmp[i][j],ac=cmp[i][k],bc=cmp[j][k];
            bad+=(ab>0 && bit(odd,i));
            bad+=(ab>=0 && bc>=0 && ac<0);
            int sc=r.sc.compare(f,bad),dc=r.dc.compare(f,bad);
            bad+=((ac>0)+(bc>0)+(sc>0)==2);
            bad+=((ac>=0)+(bc>=0)+(sc>=0)==2);
            bad+=(bc>=0 && dc!=ac);
            bad+=(ac>0 && ((dc>0)!=(bc>=0)));
            bad+=(ac>0 && dc==0 && c==b);
            bool same=(bit(f,r.r4)==a && bit(f,r.r8)==a && bit(f,r.r12)==a);
            bool diff=bit(f,r.xy.e)!=a;
            bad+=(ab<=0 && (!same||diff));
            bad+=(!bit(flags,i) && same && diff && a==b);
        }
        return bad;
    }
};
struct Event{double t,coin;V v;int u;};
struct Sets{
    vector<int> par;
    explicit Sets(int n):par(n,-1){}
    int root(int i){return par[i]<0?i:par[i]=root(par[i]);}
    void link(int i,int j){
        i=root(i);j=root(j);if(i==j)return;
        if(par[i]>par[j])swap(i,j);
        par[i]+=par[j];par[j]=i;
    }
};
struct Field {
    const Model &M;
    int L,P,target,F,mask,area;
    double beta,field,slow;
    vector<vector<uint8_t>> spin;
    vector<vector<int16_t>> bias;
    vector<int> total;
    unordered_map<U,U> flipped;
    vector<int> v2,mark;
    vector<double> probs;
    U target_events=0,all_events=0,slow_tried=0,slow_changed=0,hash=0,direct_checks=0;
    Field(const Model& m,int L0,int P0,double b,double h,double r):
        M(m),L(L0),P(P0),target(L/2),F(L/P),mask(L-1),area(L*L),beta(b),field(h),slow(r),
        spin(F),bias(F),total(F),v2(L),mark(L),probs(2049){
        assert(L>=16&&L%P==0&&(P&(P-1))==0&&P>=16&&(L&(L-1))==0&&r>0);
        for(int a=0;a<L;a++){
            v2[a]=__builtin_ctz(a?a:L)&1;
            mark[a]=(a>0 && a%3==0);
        }
        assert(__builtin_ctz(L)%2==0 && v2[target]==1);
        for(int i=0;i<=2048;i++)probs[i]=1./(1.+exp(beta*(i-1024+field)));
    }
    V shifted(V s,V u,int k=1)const{
        for(int i=0;i<3;i++)s[i]=(s[i]+k*u[i])&mask;
        return s;
    }
    U loc(V s)const{return (U(s[0])*L+s[1])*L+s[2];}
    int fastplane(int x)const{return ((x-target)&(P-1))==0?x/P:-1;}
    int position(int p)const{return p*P+(target&(P-1));}
    int ideal(V s,int u)const{return u<43?v2[dot(s,M.forms[u])&mask]:mark[s[u-43]];}
    U background(V s)const{
        U f=0;
        for(int j=0;j<43;j++)f|=U(v2[dot(s,M.forms[j])&mask])<<j;
        return f;
    }
    U flipmask(V s)const{
        auto i=flipped.find(loc(s));return i==flipped.end()?0:i->second;
    }
    int get(V s,int u)const{
        int p=fastplane(s[0]);
        if(u==M.X && p>=0 && !spin[p].empty())return spin[p][s[1]*L+s[2]];
        return ideal(s,u)^bit(flipmask(s),u);
    }
    int local(V s)const{
        U f=background(s)^flipmask(s);int p=fastplane(s[0]);
        if(p>=0&&!spin[p].empty() && bit(f,M.X)!=get(s,M.X))f^=U(1)<<M.X;
        int flags=0,odd=0,cost=0;
        for(int i=0;i<3;i++){
            int k=0;
            for(int a=0;a<3;a++)k+=get(shifted(s,ex[i],a),43+i);
            cost+=k==1?0:k==0?1:2;
            if(!k)flags|=1<<i;
            int a[8],d[4];
            for(int j=0;j<8;j++)a[j]=get(shifted(s,ex[i],j),M.prim[i]);
            int count=0;
            for(int j=0;j<4;j++){d[j]=a[j+2]*(1-a[j]*a[j+4]);count+=d[j];}
            cost+=count!=1;
            if(!d[0]&&!d[2])odd|=1<<i;
        }
        return cost+M.at(f,flags,odd);
    }
    int affected(V s,int u,bool bonds)const{
        int cost=0;
        for(int a=0;a<=M.reach[u];a++)cost+=local(shifted(s,ex[M.axis[u]],-a));
        if(bonds){
            int v=get(s,u);
            for(auto &d:M.step[u])for(int m:{-1,1})
                cost+=get(shifted(s,d,m),u)!=v;
        }
        return cost;
    }
    void init(int p){
        int x=position(p);
        spin[p].assign(area,v2[x]);
        total[p]=area*v2[x];
        bias[p].resize(area);
        for(int i=0;i<area;i++){
            V s={x,i/L,i%L};
            if(L<64 || (x&15)){recalc(s);continue;}
            // Changing the bit at a multiple of 16 preserves each derived d.
            int flags=(x==0)+2*(s[1]==0)+4*(s[2]==0);
            int odd=(x&1)+2*(s[1]&1)+4*(s[2]&1);
            U f=background(s);
            assert(M.at(f,flags,odd)==0);
            bias[p][i]=int16_t((v2[x]?-1:1)*M.at(f^(U(1)<<M.X),flags,odd));
        }
    }
    void recalc(V s){
        int p=fastplane(s[0]);if(p<0||spin[p].empty())return;
        int j=s[1]*L+s[2];
        auto saved=spin[p][j];
        spin[p][j]=0;int a=affected(s,M.X,false);
        spin[p][j]=1;int b=affected(s,M.X,false);
        spin[p][j]=saved;
        assert(abs(b-a)<1000);
        bias[p][j]=int16_t(b-a);
    }

    // A slow event and a fast sheet can interact via a common local anchor.
    // Fast F_X sheet bonds stay inside their own plane.
    template<class Func> void touches(V s,Func visit) const{
        const int dx=(target-s[0])&(P-1);
        if(dx<=7)visit(shifted(s,ex[0],dx));
    }
    void slow_update(const Event &event){
        V s=event.v;int u=event.u;
        int old=get(s,u);
        int before=affected(s,u,true);
        U key=loc(s),value=U(1)<<u;
        flipped[key]^=value;
        int delta=(1-2*old)*(affected(s,u,true)-before);
        double prob=1./(1.+exp(beta*(delta+(u==M.X?field:0.))));
        slow_tried++;
        if(int(event.coin<prob)==old){flipped[key]^=value;return;}
        slow_changed++;
        for(int i=0;i<=M.reach[u];i++)
            touches(shifted(s,ex[M.axis[u]],-i),[&](V v){recalc(v);});
    }
    void fast_update(int p,RNG &rng,bool verify_all){
        auto &a=spin[p];
        int j=rng.integer()&(area-1);
        int y=j/L,z=j&mask;
        int ones=a[(j+L)&(area-1)]+a[(j-L)&(area-1)]+
                 a[y*L+((z+1)&mask)]+a[y*L+((z-1)&mask)];
        int delta=(4-2*ones)+bias[p][j];
        if(verify_all || !(all_events&131071)){
            V s={position(p),y,z};
            int v=a[j];a[j]=0;
            int zero=affected(s,M.X,true);
            a[j]=1;int one=affected(s,M.X,true);a[j]=v;
            assert(delta==one-zero);
            direct_checks++;
        }
        int val=rng.unif()<probs[1024+delta];
        total[p]+=val-int(a[j]);a[j]=uint8_t(val);
        if(position(p)==target){
            hash=hash*0x9e3779b97f4a7c15ULL+U(j*2+val);
            target_events++;
        }
        all_events++;
    }
    // Verify that local differences agree with all microscopic terms, including
    // duplicate checks and flag triples, on small tori.
    long long energy()const{
        long long val=0;
        for(int x=0;x<L;x++)for(int y=0;y<L;y++)for(int z=0;z<L;z++){
            V s={x,y,z};val+=local(s);
            for(int u=0;u<46;u++)
                for(auto d:M.step[u])val+=(get(s,u)!=get(shifted(s,d),u));
        }
        return val;
    }
    void check(U seed){
        RNG rand{seed};
        auto E=energy();assert(E==3LL*area);
        for(int trial=0;trial<24;trial++){
            V v={int(rand.integer()&mask),int(rand.integer()&mask),int(rand.integer()&mask)};
            int u=trial<3?M.prim[trial]:(trial<6?trial+40:rand.letter());
            int old=affected(v,u,true);
            flipped[loc(v)]^=U(1)<<u;
            int now=affected(v,u,true);
            auto E2=energy();
            assert(E2-E==now-old);
            E=E2;
        }
        flipped.clear();
    }
    void run(double T,U seed,bool prune,bool verify_all){
        RNG source{seed};
        vector<Event> slowlist;
        const double rate=slow*46.0*L*area;
        for(double t=source.wait(rate);t<T;t+=source.wait(rate)){
            V s={int(source.integer()&mask),int(source.integer()&mask),int(source.integer()&mask)};
            int u=source.letter();
            // Thin away proposals corresponding to fast spins.
            if(u==M.X && fastplane(s[0])>=0)continue;
            slowlist.push_back({t,source.unif(),s,u});
        }
        const int n=int(slowlist.size()),ch=fastplane(target);
        Sets graph(n+F);
        if(prune){
            unordered_map<U,int> tests,edges;
            for(int i=0;i<n;i++){
                const V s=slowlist[i].v;const int u=slowlist[i].u;
                for(int k=0;k<=M.reach[u];k++){
                    V w=shifted(s,ex[M.axis[u]],-k);
                    auto key=loc(w);
                    auto a=tests.emplace(key,i);
                    if(!a.second)graph.link(i,a.first->second);
                    touches(w,[&](V q){graph.link(i,n+fastplane(q[0]));});
                }
                U key=loc(s)*46+u;
                auto a=edges.emplace(key,i);
                if(!a.second)graph.link(i,a.first->second);
                for(auto &v:M.step[u])for(int k:{-1,1}){
                    auto b=edges.find(loc(shifted(s,v,k))*46+u);
                    if(b!=edges.end())graph.link(i,b->second);
                }
            }
        }
        auto keep=[&](int i){return !prune||graph.root(i)==graph.root(n+ch);};
        vector<RNG> random;
        vector<double> clock;
        vector<int> active;
        for(int p=0;p<F;p++){
            random.push_back(RNG{source.integer()});
            clock.push_back(random[p].wait(area));
            if(keep(n+p)){init(p);active.push_back(p);}
        }
        int pins=0;long long pinnedCost=0;
        for(auto x:bias[ch]){assert(x<=0);pins+=(x!=0);pinnedCost-=x;}
        int cursor=0;
        auto advance=[&](){while(cursor<n&&!keep(cursor))cursor++;};
        advance();
        vector<double> samples{0,.5,1,2,4,8,12,16,24,32,48,64,96,128,160,192,256};
        samples.erase(remove_if(samples.begin(),samples.end(),[&](double x){return x>=T;}),samples.end());
        samples.push_back(T);
        cout<<setprecision(14)<<"{\"L\":"<<L<<",\"P\":"<<P<<",\"beta\":"<<beta<<",\"h\":"<<field
            <<",\"slow_rate\":"<<slow<<",\"seed\":"<<seed<<",\"rare_sites\":"<<pins
            <<",\"pin_cost\":"<<pinnedCost<<",\"pruned\":"<<int(prune)<<",\"samples\":[";
        for(double stop:samples){
            for(;;){
                int p=active[0];
                for(int j:active)if(clock[j]<clock[p])p=j;
                double tick=cursor<n?slowlist[cursor].t:1.e100;
                if(min(tick,clock[p])>=stop)break;
                if(tick<clock[p]){slow_update(slowlist[cursor++]);advance();}
                else{
                    fast_update(p,random[p],verify_all);
                    clock[p]+=random[p].wait(area);
                }
            }
            if(stop>0.)cout<<",";
            cout<<"["<<stop<<","<<total[ch]<<"]";
        }
        assert(total[ch]==accumulate(spin[ch].begin(),spin[ch].end(),0));
        cout<<"],\"fast_planes\":"<<active.size()<<",\"slow_total\":"<<n<<",\"slow_events\":"<<slow_tried
            <<",\"slow_changes\":"<<slow_changed<<",\"fast_events\":"<<all_events
            <<",\"target_events\":"<<target_events<<",\"target_hash\":\""<<hash
            <<"\",\"direct_checks\":"<<direct_checks<<"}"<<endl;
    }
};
int main(){
    Model model;
    int L,P,prune,audit;
    double beta,h,slow,T;
    U seed;
    while(cin>>L>>P>>beta>>h>>slow>>T>>seed>>prune>>audit){
        Field f(model,L,P,beta,h,slow);
        if(audit==2)f.check(seed^91);
        f.run(T,seed,prune!=0,audit>0);
    }
}
