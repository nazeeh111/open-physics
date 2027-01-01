// A second, standalone verifier for the extra pair of equatorial directions.
// Binary parameters: a closed unit interval, (0,1], and (0,1). We use
// barycentric coordinates, raw Taylor coefficients and a reachability test
// on resource vectors. Build with signed integer overflow trapping.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
#include <numeric>
using namespace std;
#ifdef NDEBUG
#error This checker needs assertions.
#endif
using Int=__int128_t;
static_assert((Int(-3)>>1)==-2,"arithmetic right shift required");
using Power=array<int,3>;
using Term=pair<Power,Int>;
Int absolute(Int v){return v>=0?v:-v;}
Int divisor(Int a,Int b){return b?divisor(b,a%b):a;}
struct Poly:map<Power,Int>{
    void put(Power t,Int a){
       if(!a)return;
       if(!(operator[](t)+=a))erase(t);
    }
    Poly()=default;
    Poly(Int a){put({0,0,0},a);}
    static Poly variable(int i){
        Power p{};p[i]=1;Poly res;res.put(p,1);return res;
    }
    Poly operator+(const Poly& p)const{
        Poly t=*this;for(auto& a:p)t.put(a.first,a.second);return t;
    }
    Poly operator-(const Poly& p)const{
        Poly t=*this;for(auto& a:p)t.put(a.first,-a.second);return t;
    }
    Poly operator*(const Poly& q)const{
        Poly t;
        for(auto& a:*this)for(auto& b:q){
            Power v;for(int j=0;j<3;++j)v[j]=a.first[j]+b.first[j];
            t.put(v,a.second*b.second);
        }
        return t;
    }
    Poly simplified()const{
        if(empty())return {};
        Poly y=*this;
        for(int i:{1,2}){
            int d=100;
            for(auto& a:y)d=min(d,a.first[i]);
            assert(d<100);
            if(!d)continue;
            Poly z;
            for(auto& a:y){
                Power p=a.first;p[i]-=d;z.put(p,a.second);
            }
            y=z;
        }
        const Poly x=variable(2)-Poly(1);
        for(;;){
            Poly rest,h;
            for(auto& a:y){
               Power p=a.first;int d=p[2];p[2]=0;
               rest.put(p,a.second);
               for(p[2]=0;p[2]<d;++p[2])h.put(p,a.second);
            }
            if(!rest.empty())break;
            assert(!h.empty()&&h*x==y);
            y=h;
        }
        Int g=0;
        for(auto& a:y)g=divisor(g,absolute(a.second));
        if(y.begin()->second<0)g=-g;
        for(auto& a:y)a.second/=g;
        return y;
    }
};
struct Ratio{
    Poly n,d;
    Ratio inv()const{return {d,n};}
    Ratio other()const{return {d-n,d};}
    Ratio operator*(const Ratio& q)const{return {n*q.n,d*q.d};}
    Poly equal(const Ratio& q)const{return (n*q.d-q.n*d).simplified();}
    Poly one()const{return (n-d).simplified();}
};
int binom[28][28];
struct Bounds{
    Int lo=0,hi=0;
    void add(Int l,Int h){lo+=l;hi+=h;}
    void addscaled(Bounds p,int n,int k){
        assert(n<=24);
        const Int mask=(Int(1)<<n)-1;
        add((p.lo*binom[n][k])>>n,(p.hi*binom[n][k]+mask)>>n);
    }
};
struct Test{
    int id;
    array<int,3> dim{};
    vector<Bounds> c;
    int size()const{return dim[0]*dim[1]*dim[2];}
    int address(Power m)const{return (m[0]*dim[1]+m[1])*dim[2]+m[2];}
    void setup(const Poly& p,int which){
        id=which;
        Int norm=0;
        for(auto& a:p){
            norm+=absolute(a.second);
            for(int i=0;i<3;++i)dim[i]=max(dim[i],a.first[i]+1);
        }
        for(int i:dim)assert(i<=25);
        assert(norm>0&&norm<(Int(1)<<94));
        Int k=1;while(norm*k<(Int(1)<<92))k*=2;
        c.resize(size());
        for(auto& a:p){
            Int w=k*a.second;
            c[address(a.first)]={w,w};
        }
    }
    bool useful()const{
        Int pos=c[0].hi,neg=c[0].lo;
        for(int i=1;i<size();++i){
            pos+=max(Int(0),c[i].hi);neg+=min(Int(0),c[i].lo);
            if(pos>=0&&neg<=0)return true;
        }
        return pos>=0&&neg<=0;
    }
    Test child(int var,bool upper)const{
        Test h;h.id=id;h.dim=dim;h.c.resize(size());
        int step=1;for(int i=var+1;i<3;++i)step*=dim[i];
        for(int i=0;i<size();++i){
            int d=(i/step)%dim[var];
            h.c[i].addscaled(c[i],d,d);
            if(upper)for(int j=0;j<d;++j)h.c[i-(d-j)*step].addscaled(c[i],d,j);
        }
        return h;
    }
};
using Cost=array<int,4>;
struct Rule{
    int a,b,p;
    Cost charge;
    int payA=-1,payB=-1;
};
struct Event{
    int k;
    vector<Rule> links;
};
using Budget=array<int,8>;
vector<Budget> budgets;
void choose(int i,int left,Budget b){
    if(i==8){if(!left)budgets.push_back(b);return;}
    for(int q=i<6?0:2;q<=left;q+=i<6?1:2){
        b[i]=q;choose(i+1,left-q,b);
    }
}
const Ratio one={Poly(1),Poly(1)};
bool fits(const Cost& a,const Cost& b){
    for(int i=0;i<4;++i)if(a[i]>b[i])return false;
    return true;
}
struct Domain {
    map<Poly,int> ids;
    int registerPoly(const Poly& p){
        auto t=ids.emplace(p,int(ids.size()));
        return t.first->second;
    }
    array<Ratio,3> height,dotE;
    int same[3];
    array<int,7> checks;
    Event rule[4];
    const int major[4]={2,2,1,0};
    const int tilt[4]={0,1,0,1};
    void make(int cut){
        int k=major[cut],turn=tilt[cut];
        auto& e=rule[cut];e.k=k;
        Ratio angle[4][4];
        for(int a=0;a<3;++a){
           for(int b=0;b<a;++b){
              Ratio q=height[a]*height[b];
              angle[a][b]=angle[b][a]=(a==k||b==k)?q.other():q;
           }
           angle[3][a]=angle[a][3]=((a==k)!=turn)?dotE[a].other():dotE[a];
        }
        auto slope=[&](int u){return u%2?height[u/2].inv():height[u/2];};
        for(int a=0;a<6;++a){
            int i=a/2;
            e.links.push_back({a,a^1,same[i],{}});
            if(i!=k)e.links.push_back({a,2*(3-k-i)+1-(a%2),0,{}});
            auto path=[&](auto&& rec,int j,Ratio f,int count,Cost toll)->void{
                if(j!=3&&count){
                    for(int b=2*j;b<=2*j+1;++b){
                        if(b==a||((a&1)&&!(b&1)))continue;
                        int key=registerPoly(slope(a).equal(f*slope(b)));
                        e.links.push_back({a,b,key,toll,(a&1)?i:-1,(b&1)?-1:j});
                    }
                }
                if(count==3)return;
                if(count)toll[j]+=2;
                for(int m=0;m<4;++m)if(m!=j)rec(rec,m,f*angle[j][m],count+1,toll);
            };
            path(path,i,one,0,{});
        }
    }
    void setup(Power perm){
        assert(registerPoly(Poly())==0);
        Poly x=Poly::variable(0),y=Poly::variable(1),r=Poly::variable(2);
        // 12 times p, interpolating (6,6,0), (6,3,3) and (4,4,4).
        Poly nums[3]={Poly(6)-Poly(2)*x*y,Poly(6)-Poly(3)*y+x*y,Poly(3)*y+x*y};
        for(int i=0;i<3;++i){
            Poly a=nums[perm[i]];
            height[i]={a,Poly(12)-a};
            same[i]=registerPoly(height[i].one());
        }
        Poly a=nums[perm[0]],b=nums[perm[1]],c=nums[perm[2]];
        // gap slope r*sqrt(p0*p1/p2). No trigonometric rounding.
        dotE[0]={Poly(12)*c,Poly(12)*c+r*r*a*b};
        dotE[1]=dotE[0]*height[0]*height[1]*Ratio{(Poly(1)-r)*(Poly(1)-r),Poly(1)};
        dotE[2]=dotE[0]*height[0]*height[2]*Ratio{(c+r*b)*(c+r*b),c*c};
        for(int k=0;k<4;++k)make(k);
        Ratio g=dotE[2]*height[2].inv(),h=dotE[2].other()*height[2].inv();
        checks[0]=same[2];
        checks[1]=registerPoly(g.equal(h));
        checks[2]=registerPoly(g.one());
        checks[3]=registerPoly(h.one());
        checks[4]=registerPoly((g*h).one());
        for(int i=0;i<2;++i){
            Ratio w=height[i]*height[2];
            checks[5+i]=registerPoly(w.equal(w.other()));
        }
    }
    // Reachability in a graph of variables and payment vectors.
    vector<Cost> obtain(const Event& e,const vector<bool>& possible)const{
        vector<Cost> result[6];
        struct State{int t;Cost c;};
        vector<State> queue{{2*e.k,{}}};
        result[2*e.k].push_back({});
        while(!queue.empty()){
           auto u=queue.back();queue.pop_back();
           for(auto& r:e.links){
             if(r.a!=u.t||!possible[r.p])continue;
             Cost v=u.c;
             for(int t=0;t<4;++t)v[t]+=r.charge[t];
             for(int i:{r.payA,r.payB})if(i>=0&&!possible[same[i]])++v[i];
             if(v[0]+v[1]+v[2]+max(2,v[3])>5)continue;
             bool newrow=true;
             for(auto& prev:result[r.b])if(fits(prev,v)){newrow=false;break;}
             if(!newrow)continue;
             result[r.b].push_back(v);queue.push_back({r.b,v});
           }
        }
        return result[2*e.k+1];
    }
    bool reject(const vector<Test>& H,bool corner)const{
        vector<bool> possible(ids.size());possible[0]=true;
        for(auto& v:H)possible[v.id]=true;
        bool exception=false;
        if(!corner)for(int c:checks)if(possible[c])exception=true;
        vector<int> alive;
        for(int j=0;j<int(budgets.size());++j)
           if(exception||budgets[j][6]!=4||budgets[j][7]!=4)alive.push_back(j);
        for(int s=0;s<4;++s){
            auto options=obtain(rule[s],possible);
            if(options.empty())return true;
            for(int t=0;t<2;++t){
                vector<int> next;
                for(int b:alive){
                    Cost v;
                    for(int i=0;i<4;++i)
                        v[i]=budgets[b][2*i+(t^(i==3?tilt[s]:int(i==major[s])))];
                    if(accumulate(v.begin(),v.end(),0)>5){next.push_back(b);continue;}
                    for(auto& q:options)if(fits(q,v)){next.push_back(b);break;}
                }
                if(next.empty())return true;
                alive.swap(next);
            }
        }
        return false;
    }
    int count=0,unresolved=0,maximum=0;
    void visit(const vector<Test>& H,int round,Power low,Power denominator,bool isThird){
        bool small=isThird&&(low[1]+1)*4<=denominator[1];
        // y<=1/4 implies p_2<=1/12, Z_2<=1/11<1/10.
        if(reject(H,small)){++count;maximum=max(maximum,round);return;}
        if(round>=45){
            ++unresolved;
            if(unresolved<=12)cout<<"Open "<<low[0]<<' '<<low[1]<<' '<<low[2]<<" factors "<<H.size()<<endl;
            return;
        }
        int k=round%3;
        denominator[k]*=2;low[k]*=2;
        for(int part:{0,1}){
            vector<Test> next;
            for(auto& h:H){
                Test v=h.child(k,part);
                if(v.useful())next.push_back(std::move(v));
            }
            visit(next,round+1,low,denominator,isThird);
            ++low[k];
        }
    }
    int run(Power perm){
        setup(perm);
        vector<Test> root;
        for(auto& h:ids)if(h.second){
            Test t;t.setup(h.first,h.second);
            if(t.useful())root.push_back(std::move(t));
        }
        cout<<perm[0]<<perm[1]<<perm[2]<<" initial "<<ids.size()<<" active "<<root.size()<<endl;
        visit(root,0,{},{1,1,1},perm[2]==2);
        cout<<"Closed "<<count<<" boxes, maximum depth "<<maximum<<", unresolved "<<unresolved<<endl;
        return count;
    }
};
int main(){
    for(int i=0;i<28;++i){
        binom[i][0]=binom[i][i]=1;
        for(int j=1;j<i;++j)binom[i][j]=binom[i-1][j-1]+binom[i-1][j];
    }
    choose(0,9,{});assert(budgets.size()==382);
    Power order={0,1,2};int total=0;
    do{
        Domain D;total+=D.run(order);
        if(D.unresolved)return 1;
    }while(next_permutation(order.begin(),order.end()));
    cout<<"END "<<total<<" boxes. All six orders and 382 budgets verified."<<endl;
}
