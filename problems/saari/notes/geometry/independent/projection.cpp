#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <cstdlib>
#include <vector>
#include <numeric>
using namespace std;
constexpr int P=1000003;
int red(long long a){int r=a%P;return r<0?r+P:r;}
int powp(int x,int n){int y=1;while(n){if(n&1)y=red(1ll*y*x);n>>=1;x=red(1ll*x*x);}return y;}
int inv(int x){assert(x);return powp(x,P-2);}
using V=vector<int>;
using T=vector<V>;
V trim(V a){while(a.size()&&!a.back())a.pop_back();return a;}
V read(){int n;cin>>n;assert(cin&&n>=0);V a(n);for(int& x:a){cin>>x;assert(cin&&x>=0&&x<P);}return trim(a);}
T table(){int n;cin>>n;T a(n);for(auto &r:a)r=read();return a;}
V scale(V a,int x){for(auto &z:a)z=red(1ll*z*x);return trim(a);}
V monic(V a){assert(a.size());return scale(a,inv(a.back()));}
V diff(V a){for(int i=1;i<(int)a.size();i++)a[i-1]=red(1ll*i*a[i]);a.pop_back();return trim(a);}
V add(V a,const V &b,int k=1){if(a.size()<b.size())a.resize(b.size());for(int i=0;i<int(b.size());i++)a[i]=red(a[i]+1ll*k*b[i]);return trim(a);}
V mul(const V&a,const V&b){
 if(!a.size()||!b.size())return {};
 vector<long long> z(a.size()+b.size()-1);V c(z.size());
 for(int j=0;j<(int)a.size();j++)for(int i=0;i<(int)b.size();i++)z[i+j]+=1ll*a[j]*b[i];
 for(int j=0;j<int(z.size());j++)c[j]=red(z[j]);
 return trim(c);
}
pair<V,V> divrem(V a,const V&b){
 assert(b.size());
 if(a.size()<b.size())return {{},a};
 int k=int(a.size())-int(b.size()),iv=inv(b.back());V q(k+1);
 vector<long long> z(a.begin(),a.end());
 for(int i=k;i>=0;i--){
  int c=red(1ll*red(z[i+b.size()-1])*iv);q[i]=c;
  if(c)for(int j=0;j<int(b.size());j++)z[i+j]-=1ll*c*b[j];
  assert(red(z[i+b.size()-1])==0);
 }
 a.resize(b.size()-1);
 for(int j=0;j<int(a.size());j++)a[j]=red(z[j]);
 return {trim(q),trim(a)};
}
V gcdpoly(V a,V b){while(b.size()){V c=divrem(a,b).second;a=b;b=c;}return monic(a);}
bool unit(const V&a,const V&f){return gcdpoly(a,f).size()==1;}
V modmul(const V&a,const V&b,const V&f){return divrem(mul(a,b),f).second;}
V invert(V a,V f){
 V g=f,b=f,x={1},y;
 while(b.size()){
   auto [q,r]=divrem(a,b);V z=add(x,mul(q,y),-1);
   a=b;b=r;x=y;y=z;
 }
 assert(a.size()==1);
 return divrem(scale(x,inv(a[0])),g).second;
}
int at(const V&a,int x){int r=0;for(int i=int(a.size())-1;i>=0;i--)r=red(1ll*x*r+a[i]);return r;}
V at(const T&t,const V&v,const V&f){
 V a;for(int j=t.size()-1;j>=0;j--)a=divrem(add(mul(a,v),t[j]),f).second;return a;
}
int weight(const T&t){int w=0;for(int j=0;j<int(t.size());j++)if(t[j].size())w=max(w,3*j+2*int(t[j].size()-1));return w;}
V interp(const V&x,V d,const V&iv){
 int n=x.size();
 for(int j=1;j<n;j++)for(int i=n-1;i>=j;i--)d[i]=red(1ll*(d[i]-d[i-1])*iv[x[i]-x[i-j]]);
 V out;
 for(int i=n-1;i>=0;i--)out=add(mul(out,{red(-x[i]),1}),{d[i]});
 return out;
}
int det(T a){
 int n=a.size(),v=1;
 for(int j=0;j<n;j++){
  int i=j;while(i<n&&!a[i][j])i++;
  if(i==n)return 0;
  if(i!=j){swap(a[i],a[j]);v=red(-v);}
  v=red(1ll*v*a[j][j]);int c=inv(a[j][j]);
  for(i=j+1;i<n;i++){
   int k=red(1ll*a[i][j]*c);
   for(int l=j+1;l<n;l++)a[i][l]=red(a[i][l]-1ll*k*a[j][l]);
  }
 }
 return v;
}
struct Projection{V f, vn, vd;vector<V> minors;};
Projection proj(const T&g,const T&l,const V&ks){
 int n=g.size()-1,m=l.size()-1,N=n+m,B=(m*weight(g)+n*weight(l)-3*m*n)/2;
 V nodes,ds,numer;T ts(ks.size());
 for(int x=0;int(nodes.size())<=B;x++){
  assert(x<P);T a(N,V(N));V piv(N+1,1);
  for(int j=0;j<=n;j++){int c=at(g[n-j],x);for(int s=0;s<m;s++)a[s][j+s]=c;}
  for(int j=0;j<=m;j++){int c=at(l[m-j],x);for(int s=0;s<n;s++)a[N-1-s][j+s]=c;}
  bool ok=true;
  for(int j=0;j<N;j++){
   if(!a[j][j]){ok=false;break;}
   int c=inv(a[j][j]);piv[j+1]=red(1ll*piv[j]*a[j][j]);
   for(int i=j+1;i<N;i++)if(a[i][j]){
    int k=red(1ll*c*a[i][j]);
    for(int r=j+1;r<N;r++)a[i][r]=red(a[i][r]-1ll*k*a[j][r]);
   }
  }
  if(!ok)continue;
  nodes.push_back(x);ds.push_back(piv[N]);numer.push_back(red(-1ll*a[N-2][N-1]*piv[N-2]));
  for(int i=0;i<int(ks.size());i++)ts[i].push_back(piv[N-ks[i]]);
 }
 V iv(nodes.back()+1);for(int j=1;j<=nodes.back();j++)iv[j]=inv(j);
 Projection q;
 q.f=monic(interp(nodes,ds,iv));q.vn=interp(nodes,numer,iv);
 for(auto &t:ts)q.minors.push_back(interp(nodes,t,iv));
 q.vd=q.minors[0];
 cout<<"nodes "<<nodes.size()<<" degree "<<q.f.size()-1<<flush;
 return q;
}
void separate(const V&f,const V&vn,const V&vd,const T&g,const T&l,const T&N,const T&h,const T&M2){
 assert(unit(diff(f),f)&&unit(g.back(),f)&&unit(vd,f));
 V v=modmul(vn,invert(vd,f),f);
 assert(at(g,v,f).empty()&&at(l,v,f).empty());
 V a=at(N,v,f);assert(unit(a,f));V b=invert(a,f);
 auto product=[&](const V&a,const V&b){return modmul(a,b,f);};
 auto sq=[&](const V&a){return product(a,a);};
 auto cube=[&](const V&a){return product(sq(a),a);};
 V e2=product(product(cube(v),at(M2,v,f)),sq(b));
 V e3=product(product(sq(cube(v)),at(h,v,f)),cube(b));
 V dis=add(add(add(add(sq(e2),cube(e2),-4),e3,-4),sq(e3),-27),product(e2,e3),18);
 assert(unit(dis,f));
 int n=f.size()-1;T powers;V z={1};
 for(int i=0;i<n;i++){V y=z;y.resize(n);powers.push_back(y);z=product(z,e3);}
 int value=det(powers);
 assert(value);
 cout<<" residual "<<n<<" powers determinant "<<value<<endl;
}
int main(){
 for(int j=2;j*j<=P;j++)assert(P%j);
 T E=table(),N=table(),h=table(),M2=table();
 V ks={1,2,4,6,8};T base;
 for(int i=0;i<6;i++)base.push_back(read());
 for(int j=0;j<4;j++){
  int d,d0;cin>>d>>d0;T l=table();
  auto r=proj(E,l,{1});
  assert(int(r.f.size()-1)==d0);
  V f=r.f;
  for(int b=0;b<6;b++){
   V a=base[b];int k=0;
   while(!divrem(f,a).second.size()){f=divrem(f,a).first;k++;}
   if(k&&b>1)assert(unit(r.vd,a)&&unit(E.back(),a));
   cout<<" "<<k;
  }
  assert(int(f.size()-1)==d&&unit(f,divrem(r.f,f).first));
  separate(monic(f),r.vn,r.vd,E,l,N,h,M2);
 }
 T G=table(),L=table();V full=read(),res=read();auto r=proj(G,L,ks);
 assert(r.f==monic(full));
 V f=r.f;
 for(int i=0;i<7;i++){
  int m,k;cin>>m>>k;V b=read();
  auto pos=find(ks.begin(),ks.end(),k)-ks.begin();
  assert(unit(G.back(),b)&&unit(r.minors.at(pos),b));
  for(int j=0;j<m;j++){auto [q,t]=divrem(f,b);assert(t.empty());f=q;}
  assert(unit(f,b));cout<<" "<<m;
 }
 assert(monic(f)==monic(res)&&unit(f,divrem(r.f,f).first));
 separate(monic(f),r.vn,r.vd,G,L,N,h,M2);
 cout<<"PASS determinant cross-checks at "<<P<<endl;
}
