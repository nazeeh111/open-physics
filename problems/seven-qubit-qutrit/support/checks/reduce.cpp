#include <algorithm>
#include <array>
#include <iostream>
#include <map>
#include <cstdint>
#include <stdexcept>
#include <set>
#include <vector>
using namespace std;
namespace refine {
using Z=__int128;
using Perm=array<unsigned char,128>;
using Word=array<unsigned char,10>;
void require(bool b){if(!b)throw runtime_error("invalid integer test");}
int wt(int n){return __builtin_popcount(unsigned(n));}
int B[128][128];
vector<Perm> G[128];
void setup(){
    for(int x=0;x<128;x++)for(int y=0;y<128;y++){
        int h=8-2*wt(x^y);
        B[x][y]=(3*h*h+h)/2;
    }
    array<int,7> p{1,2,4,8,16,32,64};
    do{
        Perm f{};
        for(int i=1;i<128;i++)f[i]=f[i&(i-1)]+p[__builtin_ctz(unsigned(i))];
        for(int v=1;v<128;v++)if((f[v]&(f[v]+1))==0)G[v].push_back(f);
    }while(next_permutation(p.begin(),p.end()));
}
// Find a small integer combination of feature vectors. If successful,
// its inner product with every feature vector is at least m and
// its squared norm is q. Only the last two inequalities discard a set.
bool reject(Word x,int n){
    int len=n;
    while(len>1){
        Z a[10][11]{},v[10]{};
        for(int i=0;i<len;i++){
            for(int j=i;j<len;j++)a[i][j]=B[x[i]][x[j]];
            a[i][len]=1;
        }
        Z prev=1;
        for(int k=0;k<len-1;k++){
            const Z d=a[k][k];
            if(!d)return false;
            for(int i=k+1;i<len;i++)for(int j=i;j<=len;j++){
                Z num=d*a[i][j]-a[k][i]*a[k][j];
                require(num%prev==0);
                a[i][j]=num/prev;
            }
            prev=d;
        }
        int low=-1;
        for(int i=len-1;i>=0;i--){
            if(!a[i][i])return false;
            Z t=a[i][len]*1000000000;
            for(int j=i+1;j<len;j++)t-=a[i][j]*v[j];
            v[i]=t/a[i][i];
            if(v[i]>1000000000||v[i]<-1000000000)return false;
            if(v[i]<0&&(low<0||v[i]<v[low]))low=i;
        }
        Z m=1000000000001LL,q=0;
        for(int i=0;i<n;i++){
            Z t=0;
            for(int j=0;j<len;j++)t+=v[j]*B[x[i]][x[j]];
            q+=v[i]*t;m=min(m,t);
        }
        if(q>0&&m>0&&6*m*m>=85*q)return true;
        if(low<0)break;
        swap(x[low],x[--len]);
    }
    return false;
}
// Root at either endpoint of a minimum-distance pair. Map the
// other endpoint to the initial run of ones. Only isometries of
// the cube are used. A missed identification would cost time.
Word canonical(Word x,int n){
    Word best;best.fill(255);
    int d=8;
    for(int i=0;i<n;i++)for(int j=0;j<i;j++)d=min(d,wt(x[i]^x[j]));
    for(int i=0;i<n;i++)for(int j=0;j<n;j++){
        if(wt(x[i]^x[j])!=d)continue;
        for(const auto &p:G[x[i]^x[j]]){
            Word candidate{};
            unsigned m=129;
            for(int a=0;a<n;a++){
                unsigned v=candidate[a]=p[x[i]^x[a]];
                if(a!=i&&a!=j)m=min(m,v);
            }
            if(m>best[2])continue;
            sort(candidate.begin(),candidate.begin()+n);
            if(candidate<best)best=candidate;
        }
    }
    require(best[0]==0&&best[1]==(1<<d)-1);
    return best;
}
int run(){
    setup();
    set<pair<int,Word>> unique;
    int n,x,all=0,drop=0;
    while(cin>>n){
        require(n>=8&&n<=10);
        Word w{};
        for(int i=0;i<n;i++){
            require(bool(cin>>x)&&x>=0&&x<128&&(i==0||x>w[i-1]));
            w[i]=x;
        }
        all++;
        if(reject(w,n)){drop++;continue;}
        unique.emplace(n,canonical(w,n));
    }
    for(const auto& z:unique){
        for(int i=0;i<z.first;i++)cout<<(i?" ":"")<<int(z.second[i]);
        cout<<'\n';
    }
    cerr<<"raw "<<all<<" removed "<<drop<<" classes "<<unique.size()<<endl;
    return 0;
}
}
int main(){return refine::run();}
