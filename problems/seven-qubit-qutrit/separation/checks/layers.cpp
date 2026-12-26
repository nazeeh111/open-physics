// Enumerate distance >=3 supports under cube isometry by one-point extension.
#include <array>
#include <iostream>
#include <algorithm>
#include <vector>
#include <set>
#include <stdexcept>
#include <cstdint>
#include <cstdlib>
#include <utility>
using namespace std;
void require(bool ok) { if (!ok) throw runtime_error("invalid layer"); }
using Byte=unsigned char;
using Word=array<Byte,17>;
using Map=array<Byte,128>;
vector<Map> maps[128];
int wt(int x){return __builtin_popcount(x);}
void init(){
 array<int,7> bits{1,2,4,8,16,32,64};
 do{
  Map p{};
  for(int j=1;j<128;j++)p[j]=p[j&(j-1)]|bits[__builtin_ctz(j)];
  for(int j=1;j<128;j++)if((p[j]&(p[j]+1))==0)maps[j].push_back(p);
 }while(next_permutation(bits.begin(),bits.end()));
}
// Compare the sorted list of distance pairs to the two roots first.
// Every retained root pair is tried in both coordinate blocks.
Word canon(Word x,int n){
 Word best,tag;best.fill(255);tag.fill(255);
 int d=8;
 for(int j=0;j<n;j++)for(int k=j+1;k<n;k++)d=min(d,wt(x[j]^x[k]));
 require(d>=3&&d<=7);
 vector<pair<int,int>> roots;
 for(int j=0;j<n;j++)for(int k=0;k<n;k++)if(wt(x[j]^x[k])==d){
    Word cand{};
    for(int l=0;l<n;l++)cand[l]=8*wt(x[l]^x[j])+wt(x[l]^x[k]);
    sort(cand.begin(),cand.begin()+n);
    if(cand<tag){tag=cand;roots.clear();}
    if(cand==tag)roots.emplace_back(x[j],x[k]);
 }
 for(auto [a,b]:roots)for(const auto&p:maps[a^b]){
    Word y{};int v=255,t=(1<<d)-1;
    for(int j=0;j<n;j++){
        y[j]=p[x[j]^a];
        if(y[j]>t)v=min(v,int(y[j]));
    }
    // All images start with 0 and t after sorting. Among masks
    // of weight at least d, t is the least possible value.
    if(n>2&&v>best[2])continue;
    sort(y.begin(),y.begin()+n);
    if(y<best)best=y;
 }
 require(best[0]==0 && best[1]==(1<<d)-1);
 return best;
}
int main(int argc,char **argv){
 if(argc!=2)return 1;
 int n=atoi(argv[1]);if(n<1||n>16)return 2;
 init();
 set<Word> all;long long parents=0,extensions=0;int a;
 while(cin>>a){
    Word x{};
    require(!a);parents++;
    for(int j=1;j<n;j++){if(!(cin>>a))return 3;require(a>x[j-1]&&a<128);x[j]=a;}
    for(int j=0;j<n;j++)for(int k=0;k<j;k++)require(wt(x[j]^x[k])>=3);
    for(int y=1;y<128;y++){
        bool ok=true;
        for(int k=0;k<n;k++)if(wt(y^x[k])<3){ok=false;break;}
        if(!ok)continue;
        extensions++;
        x[n]=y;
        all.insert(canon(x,n+1));
    }
 }
 require(cin.eof() && parents>0);
 for(auto x:all){for(int j=0;j<=n;j++)cout<<int(x[j])<<(j<n?' ':'\n');}
 cerr<<n<<' '<<parents<<' '<<extensions<<' '<<all.size()<<endl;
}
