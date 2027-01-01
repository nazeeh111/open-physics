// Explore the extra-pair case by testing a necessary cost for every
// arrangement of the four surviving lines. Input from pexport.py.
#include <iostream>
#include <fstream>
#include <vector>
#include <cmath>
#include <cstdint>
#include <string>
#include <algorithm>
#include <array>
#include <cassert>
#include <bitset>
#include <chrono>
using namespace std;
#ifdef NDEBUG
#error assertions
#endif
#ifdef EXACT
using I=__int128_t;
static_assert((I(-3)>>1)==-2,"arithmetic right shift required");
struct V{
  I low,high;
  V()=default;
  V(long long c,long long den){
      assert(den>0);
      I value=I(c)*(I(1)<<59);
      low=value/den-(value%den<0);high=value/den+(value%den>0);
  }
  V mid(const V& v)const{
      V z;z.low=(low+v.low)>>1;z.high=(high+v.high+1)>>1;
      return z;
  }
  bool nonneg()const{return low>=0;}
  bool nonpos()const{return high<=0;}
  bool strict()const{return low>0||high<0;}
};
#else
struct V{
 double x;
 V()=default;
 V(long long c,long long den):x(double(c)/den){}
 V mid(V a)const{V z;z.x=(x+a.x)/2;return z;}
 bool nonneg()const{return x>=0;}
 bool nonpos()const{return x<=0;}
 bool strict()const{return x!=0;}
};
#endif
long long bin[24][24];
constexpr int limit=512;
using B=bitset<limit>;
struct Box{int l[3]{},p[3]{};
    Box kid(int k,int j)const{
       Box z=*this;
       z.l[k]=2*z.l[k]+j;
       z.p[k]++;
       return z;
    }
};
struct Factor{
 int id,a[3];
 vector<V> c;
 int size()const{return a[0]*a[1]*a[2];}
 int pos(int i,int j,int k)const{return (i*a[1]+j)*a[2]+k;}
 void init(istream& f,int expected){
    int n;f>>id>>a[0]>>a[1]>>a[2]>>n;
    assert(id==expected&&n>0);
    for(int& i:a){assert(i>=0&&i<15);++i;}
    c.assign(size(),V(0,1));
    for(int u=0;u<n;++u){
       int x,y,z;long long q;
       f>>x>>y>>z>>q;assert(f&&q);
       c[pos(x,y,z)]=V(q,bin[a[0]-1][x]*bin[a[1]-1][y]*bin[a[2]-1][z]);
    }
 }
 bool keep(const Box& p)const{
   bool canp=true,cann=true;
   for(const auto& v:c){
     canp&=v.nonneg();cann&=v.nonpos();
     if(!canp&&!cann)return true;
   }
   for(int i:{0,a[0]-1})for(int j:{0,a[1]-1}){
     if(!j&&p.l[1]==0&&a[1]>1)continue; // second parameter >0
     if(!p.p[2]){
        bool any=false;
        for(int k=0;k<a[2];++k)any|=c[pos(i,j,k)].strict();
        if(!any)return true;
     }else{
        if(p.l[2]!=0&&!c[pos(i,j,0)].strict())return true;
        if(p.l[2]+1!=(1<<p.p[2])&&!c[pos(i,j,a[2]-1)].strict())return true;
     }
   }
   return false;
 }
 pair<Factor,Factor> split(int r)const{
    pair<Factor,Factor> w;
    for(auto *v:{&w.first,&w.second}){
       v->id=id;copy_n(a,3,v->a);v->c.resize(c.size());
    }
    int stride=r==2?1:r==1?a[2]:a[1]*a[2],length=a[r];
    for(int j=0;j<size();j+=stride*length){
        for(int k=0;k<stride;++k){
           V values[16];
           for(int i=0;i<length;++i)values[i]=c[j+k+stride*i];
           for(int m=length-1;m>=0;--m){
              w.first.c[j+k+(length-1-m)*stride]=values[0];
              w.second.c[j+k+m*stride]=values[m];
              for(int h=0;h<m;++h)values[h]=values[h].mid(values[h+1]);
           }
        }
    }
    return w;
 }
};
constexpr int all=384;
using Mask=bitset<all>;
struct Edge{int a,b,f,d[4],e[3];};
vector<Edge> arcs[4];int unit[3],specialCase[7];
int singleton[]={0,1,2,2},special[]={1,0,0,1};
using Cost=array<int,4>;
using Counts=array<int,8>;
vector<Counts> cases;
bool leq(Cost a,Cost b){for(int k=0;k<4;++k)if(a[k]>b[k])return false;return true;}
struct Universe{
 Mask covered;
 vector<pair<Cost,Mask>> types;
 void init(int k,int s,int side){
    for(int j=0;j<int(cases.size());++j){
        auto C=cases[j];
        Cost w{};
        int sum=0;
        for(int i=0;i<4;++i){
           int rot=(i==3?s:(i==k))^side;
           w[i]=C[2*i+rot];sum+=w[i];
        }
        if(sum>5){covered.set(j);continue;}
        auto it=find_if(types.begin(),types.end(),[&](auto& p){return p.first==w;});
        if(it==types.end()){types.emplace_back(w,Mask{});it=types.end()-1;}
        it->second.set(j);
    }
 }
} choices[4][2];
void budgets(){
 for(int e=2;e<=6;e+=2)for(int f=2;f+e<=9;f+=2){
   Counts c{};c[6]=e;c[7]=f;
   auto gen=[&](auto&& next,int k,int t)->void{
       if(k==5){c[k]=t;cases.push_back(c);return;}
       for(int i=0;i<=t;++i){c[k]=i;next(next,k+1,t-i);}
   };
   gen(gen,0,9-e-f);
 }
 assert(cases.size()<=all);
 for(int i=0;i<4;++i)for(int s=0;s<2;++s)choices[i][s].init(singleton[i],special[i],s);
}
struct Graph{
 struct Step{int b;Cost c;};
 vector<Step> links[6];
 vector<Cost> goals;
 void paths(int rank,int t,int used,Cost spent){
    if(rank==t){
       spent[3]=max(2,spent[3]);
       for(auto c:goals)if(leq(c,spent))return;
       goals.push_back(spent);
       return;
    }
    for(auto& e:links[rank]){
       if(used&(1<<e.b))continue;
       Cost n=spent;
       for(int i=0;i<4;++i)n[i]+=e.c[i];
       if(n[0]+n[1]+n[2]+max(2,n[3])>5)continue;
       bool stop=false;
       for(auto c:goals)if(leq(c,n)){stop=true;break;}
       if(!stop)paths(e.b,t,used|(1<<e.b),n);
    }
 }
 Mask filter(int r,B can,Mask valid){
   for(auto& u:links)u.clear();
   goals.clear();
   int k=singleton[r];
   for(const Edge& e:arcs[r])if(can[e.f]){
      Cost c={e.d[0],e.d[1],e.d[2],e.d[3]};
      for(int i=0;i<3;++i)if(!can[unit[i]])c[i]+=e.e[i];
      links[e.a].push_back({e.b,c});
   }
   paths(k,k+3,1<<k,{});
   if(goals.empty())return {};
   for(auto& u:choices[r]){
      Mask good=u.covered;
      for(auto& q:u.types){
         if((q.second&valid).none())continue;
         for(auto& c:goals)if(leq(c,q.first)){good|=q.second;break;}
      }
      valid&=good;
      if(valid.none())return {};
   }
   return valid;
 }
} graph;
int maxlevel;
bool thirdSmall=false;
long long nsplit,nopen,nclosed;
void search(const vector<Factor>& pool,const Box& box,int l){
    B can;can.set(0);
    for(auto& f:pool)can.set(f.id);
    Mask valid;valid.set();
    for(int i=cases.size();i<all;i++)valid.reset(i);
    for(int r=0;r<4;++r){
      valid=graph.filter(r,can,valid);
      if(valid.none()){++nclosed;return;}
    }
    bool may=false;
    for(int i:specialCase)may|=can[i];
    if(!may||(thirdSmall && (box.l[1]+1)*16<=(1<<box.p[1]))){
       for(int i=0;i<int(cases.size());++i)if(cases[i][6]==4&&cases[i][7]==4)valid.reset(i);
       if(valid.none()){++nclosed;return;}
    }
    if(l==maxlevel){
       ++nopen;
       if(nopen<=24){
         cout<<"live";for(auto x:box.l)cout<<' '<<x;
         cout<<" polys "<<pool.size()<<" budgets "<<valid.count();
         int j=0;while(!valid[j])++j;
         cout<<" e.g.";for(int x:cases[j])cout<<x;
         cout<<'\n';
       }
       return;
    }
    int r=l%3;
    ++nsplit;
    Box sides[2]={box.kid(r,0),box.kid(r,1)};
    vector<Factor> kids[2];
    for(auto& f:pool){
       auto p=f.split(r);
       if(p.first.keep(sides[0]))kids[0].push_back(std::move(p.first));
       if(p.second.keep(sides[1]))kids[1].push_back(std::move(p.second));
    }
    for(int i=0;i<2;++i)search(kids[i],sides[i],l+1);
}
int main(int argc,char**argv){
 assert(argc>2);
 for(int i=0;i<24;++i){
    bin[i][0]=bin[i][i]=1;
    for(int j=1;j<i;++j)bin[i][j]=bin[i-1][j-1]+bin[i-1][j];
 }
 budgets();
 maxlevel=3*atoi(argv[1]);assert(maxlevel>0&&maxlevel<=75);
 bool incomplete=false;
 for(int p=2;p<argc;++p){
    auto start=chrono::steady_clock::now();
    ifstream f(argv[p]);assert(f);int n;f>>n;assert(n>0&&n<limit);
    vector<Factor> roots;
    for(int i=1;i<=n;++i){
       Factor q;q.init(f,i);
       if(q.keep(Box{}))roots.push_back(std::move(q));
    }
    for(int& u:unit){f>>u;assert(u>0&&u<=n);}
    for(int& x:specialCase){f>>x;assert(x>0&&x<=n);}
    for(auto& a:arcs){
       int k;f>>k;assert(k>0);a.resize(k);
       for(Edge& e:a){
          f>>e.a>>e.b>>e.f;
          for(int& v:e.d)f>>v;
          for(int& v:e.e)f>>v;
       }
    }
    assert(f);
    string name=argv[p];
    thirdSmall=name.size()>=5&&name.substr(name.size()-5)=="2.txt";
    nsplit=nopen=nclosed=0;
    search(roots,Box{},0);
    incomplete|=nopen!=0;
    cout<<argv[p]<<" roots "<<roots.size()<<" split "<<nsplit<<" closed "<<nclosed<<" unresolved "<<nopen<<" time "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 }
 return incomplete?1:0;
}
