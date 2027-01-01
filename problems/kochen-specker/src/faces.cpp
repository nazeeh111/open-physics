// Conditional projection paths when some all-full triples occur.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
#ifdef NDEBUG
#error Assertions required
#endif
using namespace std;
using V=array<int,3>;
// Every cross product below has a pole as its first argument.
// The second argument is already normalized and bounded by red().
using Pair=array<V,2>;
using Set=set<V>;
V red(V v){
  int d=0,first=0;
  for(int x:v){if(x&&!first)first=x;d=gcd(d,x);assert(abs(x)<1000000);}
  if(d){if(first<0)d=-d;for(int& x:v)x/=d;}
  return v;
}
int64_t dot(V a,V b){return int64_t(a[0])*b[0]+int64_t(a[1])*b[1]+int64_t(a[2])*b[2];}
V cross(V a,V b){
   for(int e:a)assert(abs(e)<=1);
   V w;for(int i=0;i<3;i++){
      int j=(i+1)%3,k=(i+2)%3;
      w[i]=a[j]*b[k]-a[k]*b[j];
   }
   return red(w);
}
V plane(V u,int i,bool flip){
   u[i]=0;if(flip)u[(i+1)%3]*=-1;return red(u);
}
V axis(int i){V p{};p[i]=1;return p;}
V face(V u,int i){for(int j=0;j<3;++j)if(i!=j)u[j]*=-2;return red(u);}
V single(V u,int i,int k){u[i]*=k;return red(u);}
vector<V> signs{{1,1,1},{1,1,-1},{1,-1,1},{1,-1,-1}};
Set fixedRays,triples;
bool generic(V v){
   if(triples.count(v))return false;
   for(int& x:v)x=abs(x);
   sort(v.begin(),v.end());
   return v[2]>1&&!(v[0]==1&&v[1]==1&&v[2]==2);
}
vector<V> poles,source;
vector<Set> initial;
V path[16];
vector<Pair> used;
vector<V> normals;
set<Set> S;
int64_t calls=0;
int cap;
void put(V v,Set req){
   source.push_back(v);
   for(auto r:fixedRays)req.erase(r);
   initial.push_back(req);
}
void record(int root,int other){
    Set out=initial[root];out.insert(initial[other].begin(),initial[other].end());
    if(out.size()+2*used.size()>size_t(cap))return;
    for(V p:normals)if(!fixedRays.count(p))out.insert(p);
    for(auto q:used){out.insert(q[0]);out.insert(q[1]);}
    if(out.size()<=size_t(cap))S.insert(out);
}
void walk(int root,int d){
   ++calls;
   if(int(initial[root].size())+2*(d+1)>cap)return;
   V v=path[d];
   for(V p:poles){
      V blocked=cross(p,v);
      if(!generic(blocked))continue;
      V earn=cross(p,blocked);
      if(!generic(earn))continue;
      Pair q={min(earn,blocked),max(earn,blocked)};
      if(find(used.begin(),used.end(),q)!=used.end())continue;
      used.push_back(q);normals.push_back(p);
      bool dead=false;
      for(int i=0;i<=d;++i)if(!dot(earn,path[i])){dead=true;break;}
      if(dead)record(root,root);
      else{
        for(int k=0;k<int(source.size());++k)if(!dot(earn,source[k]))record(root,k);
        path[d+1]=earn;walk(root,d+1);
      }
      used.pop_back();normals.pop_back();
   }
}
void show(V x){for(int i:x)cout<<' '<<i;}
int main(int argc,char**argv){
  assert(argc==2);int k=atoi(argv[1]);assert(0<=k&&k<=4);
  for(int j=0;j<4;++j){
      V s=signs[j];
      for(int i=0;i<3;++i){
          if(j>=k){fixedRays.insert(axis(i));fixedRays.insert(plane(s,i,false));}
          else{triples.insert(face(s,i));fixedRays.insert(face(s,i));}
      }
  }
  cap=30-int(fixedRays.size());
  cout<<fixedRays.size();for(auto v:fixedRays)show(v);cout<<'\n';
  for(int i=0;i<3;++i)for(V a:signs){
    poles.clear();source.clear();initial.clear();S.clear();calls=0;
    for(int j=0;j<3;++j){
       if(i!=j)poles.push_back(axis(j));
       poles.push_back(plane(a,j,true));
       if(i==j)poles.push_back(plane(a,j,false));
    }
    assert(poles.size()==6);
    for(int j=0;j<4;++j){
        V s=signs[j];
        if(j<k)put(face(s,i),{});
        for(int t=0;t<3;++t){
            V p=plane(s,t,true);
            if(find(poles.begin(),poles.end(),p)==poles.end())continue;
            if(s!=a){V w=single(s,t,-2);put(w,{p,s,w});}
            if(j<k&&t!=i){V w=single(s,t,4);put(w,{p,w});}
        }
    }
    for(int j=0;j<int(source.size());++j){
       for(int t=0;t<j;++t)assert(dot(source[t],source[j]));
       path[0]=source[j];walk(j,0);
    }
    int low=100;
    cout<<"G "<<i;show(a);cout<<' '<<S.size()<<'\n';
    for(auto& r:S){
        low=min(low,int(r.size()));
        cout<<r.size();for(auto v:r)show(v);cout<<'\n';
    }
    cerr<<k<<' '<<i;for(int v:a)cerr<<' '<<v;
    cerr<<" fixed "<<fixedRays.size()<<" sources "<<source.size()<<" paths "<<calls<<" conflicts "<<S.size()<<" min "<<low<<endl;
  }
}
