// Independent check of the Gram contractions. Explicit axis permutations except for a common relabelling of products. No use of
// relative-axis correlations, moment-table reduction or solver utilities.
#include <array>
#include <vector>
#include <map>
#include <cassert>
#include <iostream>
#include <unordered_map>
#include <string>
#include <algorithm>
#include <cstdint>
using namespace std;
using I=__int128;
using L=long long;
using U=uint64_t;
struct Word {
  int n=0,p[8]={};
  int take(bool reverse,int pos) const {return p[reverse?n-1-pos:pos];}
};
struct Row {
  int x;
  Word a,b;
};
struct Key {
  int x,y;
  Word a,b;
};
int phase[16][16];
int phase1(int p,int q){
  // P = i^b X^c Z^d, b=1 on Y; X^c and Z^d sorted directly
  return (p==2)+(q==2)-((p^q)==2)+2*(p>=2)*(q==1||q==2);
}
int transpose(int x){return ((x&1)<<1)|((x&2)>>1);}
U pack(int i,int j,const Word &a,const Word &b) {
  assert(a.n+b.n<=8);
  U z=i*4+j;
  for(int k=0;k<a.n;k++)z=z*64+a.p[k];
  z*=64;
  for(int k=0;k<b.n;k++)z=z*64+b.p[k];
  return z<<(6*(9-a.n-b.n));
}
unordered_map<U,int> pos;
int classify(int x,int y,const Word &a,const Word &b,int ph) {
  // ph is the phase of a single raw referee Pauli and undressed player words.
  // Test all eight label orders, recomputing the raw phase for each.
  U best=~U(0);
  int sig=0;
  for (bool party:{false,true})for(bool cp:{false,true})for(bool adj:{false,true}){
    int i=x,j=y;
    if(adj)swap(i,j);
    if(party){i=3-i;j=3-j;}
    if(cp){i=transpose(i);j=transpose(j);}
    if((unsigned)(4*i+j)>(best>>60)) continue;
    int h=adj?-ph:ph;
    int ref=0, labels[2][4]={{0}},count[2]={0};
    Word out[2];
    for(int k=0;k<2;k++){
      auto &w=(k!=party)?b:a;
      for(int z=0;z<w.n;z++){
        int l=w.take(adj,z),t=l/16,p=l%16;
        if(party)t=3-t;
        if(cp){t=transpose(t);p=(p/4)+4*(p%4);}
        h+=phase[ref][p];
        ref^=p;
        int r=t;
        for(int m:{0,1}){
          int g=m?p%4:p/4;
          if(g&&!labels[m][g])labels[m][g]=++count[m];
          r=4*r+labels[m][g];
        }
        out[k].p[out[k].n++]=r;
      }
    }
    assert(h%2==0);
    int s=h%4==0?1:-1;
    U key=pack(i,j,out[0],out[1]);
    if(key<best){sig=s;best=key;}
    else if(key==best&&s!=sig)sig=0;
  }
  if(!sig)return 0;
  auto it=pos.find(best); if(it==pos.end()){ int ix=pos.size()+1;it=pos.emplace(best,ix).first; }
  return sig*it->second;
}
struct Product{
  int r=0,h=0;
  Word A,B;
  void add(bool b,int k){
    Word&w=b?B:A;
    int p=k%16;
    h-=phase[r][p];r^=p;
    if(w.n&&w.p[w.n-1]/16==k/16){
      int t=w.p[--w.n]%16;
      h+=phase[t][p];
      if(t!=p)w.p[w.n++]=k-p+(t^p);
    }else {assert(w.n<8);w.p[w.n++]=k;}
  }
  void feed(bool b,const Word&w,bool adj){
    for(int i=0;i<w.n;i++)add(b,w.take(adj,i));
  }
  void left(Word&w,int x){
    if(w.n&&w.p[0]/16==x){
      int p=w.p[0]%16;
      h-=phase[p][r];r^=p;
      w.n--;
      for(int i=0;i<w.n;i++)w.p[i]=w.p[i+1];
    }
  }
  void right(Word&w,int y){
    if(w.n&&w.p[w.n-1]/16==y){
      int p=w.p[--w.n]%16;
      h-=phase[r][p];r^=p;
    }
  }
  int value(int x,int y){
    // Multiply by the stabilizers rather than commuting through the other party.
    left(B,x);left(A,x);right(A,y);right(B,y);
    if(x==y){
      for(int j=0;j<2;j++){
        bool testedByB=(x>>(1-j))&1;
        if(!(testedByB?B:A).n && (r&(j?3:12)))return 0;
      }
    }
    return classify(x,y,A,B,h);
  }
};
vector<I> coeff;
void record(int k,I value){
  if((int)coeff.size()<=abs(k))coeff.resize(abs(k)+1);
  if(k>0)coeff[k]+=value;
  if(k<0)coeff[-k]-=value;
}
void readword(Word &w,int n){
  assert(n>=0&&n<=8);
  for(int i=0; i<n; i++)cin>>w.p[w.n++];
}
string dec(I x){
  if(x==0)return "0";
  if(x<0)return "-"+dec(-x);
  string s="";
  while(x){s+=char('0'+int(x%10));x/=10;}
  reverse(s.begin(),s.end());
  return s;
}
// Group a pair by moving the first physical row to the representative
// of its orbit. We keep a separate coefficient for EVERY physical row
// on the right, including images that were absent from the input.
// No variation rows or Pauli insertions pass through this function.
struct Axis {
  int move[16]{};
  Row rename(Row x) const {
    for(Word *w:{&x.a,&x.b}) for(int k=0;k<w->n;k++){
      int &v=w->p[k];
      v=(v&48)+move[v&15];
    }
    return x;
  }
};
vector<Axis> rotations(){
  vector<Axis> res;
  array<int,4> a={0,1,2,3};
  do{
    array<int,4> b={0,1,2,3};
    do{
      Axis m;
      for(int p=0;p<16;p++)m.move[p]=4*a[p/4]+b[p%4];
      int d[16];
      for(int p=0;p<16;p++){
        // Choose a lift of the permutation to signed Pauli axes.
        // The phase difference is a coboundary modulo 4.
        int u=a[1],v=a[2],w=b[1],z=b[2];
        d[p]=((p>>2)==3)*(phase1(u,v)-phase1(1,2))
             +((p&3)==3)*(phase1(w,z)-phase1(1,2));
        assert(d[p]%2==0);
      }
      for(int p=0;p<16;p++)for(int q=0;q<16;q++)
        assert((phase[m.move[p]][m.move[q]]-phase[p][q]
             -d[p]-d[q]+d[p^q])%4==0);
      res.push_back(m);
    }while(next_permutation(b.begin()+1,b.end()));
  }while(next_permutation(a.begin()+1,a.end()));
  assert(res.size()==36);
  return res;
}
int image_product(const Row&x,const Row&y){
  Product p;
  p.feed(true,x.b,true); p.feed(false,x.a,true);
  p.feed(false,y.a,false); p.feed(true,y.b,false);
  return p.value(x.x,y.x);
}
void grouped(const vector<Row>&rows, const vector<vector<I>>&G,
             const vector<vector<pair<int,int>>>&mix){
  auto axes=rotations();
  vector<Row> all;
  unordered_map<U,int> dict;
  auto number=[&](const Row&u){
    U z=pack(u.x,0,u.a,u.b);
    auto it=dict.emplace(z,all.size());
    if(it.second)all.push_back(u);
    return it.first->second;
  };
  int H=rows.size(),h=G.size();
  for(int i=0;i<H;i++)assert(number(rows[i])==i);
  vector<vector<int>> index(axes.size(),vector<int>(H));
  vector<int> to(H,-1);
  vector<vector<int>> bucket(H);
  for(int i=0;i<H;i++){
    int rep=i,r=0;
    for(int m=0;m<(int)axes.size();m++){
       int t=index[m][i]=number(axes[m].rename(rows[i]));
       if(t<rep){rep=t;r=m;}
    }
    to[i]=r;bucket[rep].push_back(i);
  }
  vector<I> weights(all.size());
  L count=0,pairs=0;
  for(int u=0;u<H;u++)if(!bucket[u].empty()){
    for(int i:bucket[u]){
      vector<I> g(h);
      for(auto [k,v]:mix[i])for(int j=0;j<h;j++)g[j]+=v*G[k][j];
      const auto&rename=index[to[i]];
      assert(rename[i]==u);
      for(int j=0;j<=i;j++){
        I w=0;
        for(auto [l,v]:mix[j])w+=v*g[l];
        weights[rename[j]]+=(i==j?4:8)*w;
        ++pairs;
        if((i*32003LL+j)%32749==0)assert(image_product(rows[i],rows[j])
                              ==image_product(rows[u],all[rename[j]]));
      }
    }
    for(int j=0;j<(int)all.size();j++)if(weights[j]){
       record(image_product(rows[u],all[j]),weights[j]);
       ++count; weights[j]=0;
    }
  }
  assert(pairs==L(H)*(H+1)/2);
  cerr<<"simultaneous permutations: "<<pairs<<" physical products, "
      <<count<<" classified nonzero sums"<<endl;
}
int main(){
  ios::sync_with_stdio(false);cin.tie(nullptr);
  for(int i=0;i<16;i++)for(int j=0;j<16;j++)phase[i][j]=phase1(i/4,j/4)+phase1(i%4,j%4);
  int n;L D;
  cin>>n>>D;coeff.resize(n+1);
  for(int i=1;i<=n;i++){
    int x,y,l,r;Word a,b;
    cin>>x>>y>>l>>r;
    readword(a,l);readword(b,r);pos[pack(x,y,a,b)]=i;
  }
  assert(pos.size()==(size_t)n);
  for(int i=0;i<4;i++)for(int j=0;j<4;j++){
    Product P;
    record(P.value(i,j),(I)D*D);
  }
  int nb;cin>>nb;
  for(int block=0;block<nb;block++){
    int height,width,order,den;
    cin>>height>>width>>order>>den;
    vector<int> left(order),right(order),sg(order);
    for(int t=0;t<order;t++)cin>>left[t]>>right[t]>>sg[t];
    cerr<<"direct "<<block+1<<" "<<height<<" "<<width<<endl;
    vector<Row> rows(height);
    // A physical row is a short integer combination of original rows.
    // Accumulate the original Gram by columns, then multiply by both lists.
    int h;cin>>h;assert(h>0&&h<=4000&&width>0&&width<=4000);
    vector<vector<L>> col(width,vector<L>(h));
    for(int j=0;j<h;j++)for(int k=0;k<width;k++)cin>>col[k][j];
    assert(cin.good());
    vector<vector<I>> g(h,vector<I>(h));
    for(int i0=0;i0<h;i0+=48)for(int j0=0;j0<=i0;j0+=48){
       int stop=min(i0+48,h),end=min(j0+48,h);
       for(int k=0;k<width;k++){
          const auto &v=col[k];
          for(int i=i0;i<stop;i++)if(v[i]){
             I* ptr=g[i].data();
             for(int j=j0;j<min(end,i+1);j++)ptr[j]+=I(v[i])*v[j];
          }
       }
    }
    for(int i=0;i<h;i++)for(int j=0;j<i;j++)g[j][i]=g[i][j];
    vector<vector<pair<int,int>>> mix(height);
    for(int i=0;i<height;i++){
      int a,b;cin>>rows[i].x>>a>>b;
      readword(rows[i].a,a);readword(rows[i].b,b);
      int count;cin>>count;assert(cin.good()&&count>=0&&count<=h);
      for(int k=0;k<count;k++){
         int j,r;cin>>j>>r;assert(cin.good()&&j>=0&&j<h&&r&&r>=-1296&&r<=1296);
         mix[i].emplace_back(j,r);
      }
    }
    if(block<6){
      assert(order==1&&den==1&&sg[0]==1&&!left[0]&&!right[0]);
      grouped(rows,g,mix);
      continue;
    }
    for(int i=0;i<height;i++){
      vector<I> leftrow(h);
      for(auto [k,v]:mix[i])for(int b=0;b<h;b++)leftrow[b]+=v*g[k][b];
      for(int j=0;j<=i;j++){
        I y=0;for(auto [l,w]:mix[j])y+=w*leftrow[l];
        if(!y)continue;
        assert((4*y)%den==0);
        for(int t=0;t<order;t++){
          Product P;
          P.feed(true,rows[i].b,true);P.feed(false,rows[i].a,true);
          if(left[t])P.add(false,left[t]);
          if(right[t])P.add(true,right[t]);
          P.feed(false,rows[j].a,false);P.feed(true,rows[j].b,false);
          int k=P.value(rows[i].x,rows[j].x);
          record(k,sg[t]*(i==j?4:8)*y/den);
        }
      }
    }
  }
  int nextra;cin>>nextra;
  for(int e=0;e<nextra;e++){
    int x,y,len,pol;
    cin>>x>>y>>pol>>len;
    Product P;
    for(int i=0;i<len;i++){
       int party,v;cin>>party>>v;
       P.add(party,v);
    }
    string a;cin>>a;
    I count=0;
    for(char c:a){assert('0'<=c&&c<='9');count=10*count+(c-'0');}
    record(P.value(x,y),pol*count);
  }
  assert(cin.good());
  for(int i=n+1;i<(int)coeff.size();i++)assert(!coeff[i]);
  for(int i=1;i<=n;i++)cout<<dec(coeff[i])<<'\n';
}
