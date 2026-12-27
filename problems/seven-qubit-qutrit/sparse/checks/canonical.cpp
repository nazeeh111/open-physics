// Canonicalization by translation to a root and independent coordinate permutations.
#include <array>
#include <algorithm>
#include <iostream>
#include <map>
#include <vector>
#include <cstdlib>
#include <cstdint>
using namespace std;
using Perm=array<unsigned char,128>;
constexpr int SIZE=16;
using Word=array<int,SIZE>;
int wt(int x){return __builtin_popcount(x);}
vector<Perm> G[128];
void build(){
    array<int,7> p{1,2,4,8,16,32,64};
    do{
        Perm t{};
        for(int i=1;i<128;i++)t[i]=t[i&(i-1)]|p[__builtin_ctz(i)];
        for(int i=1;i<128;i++)if((t[i]&(t[i]+1))==0)G[i].push_back(t);
    }while(next_permutation(p.begin(),p.end()));
}
Word canon(Word x){
    Word best;best.fill(256);
    int d=8;
    for(int a:x)for(int b:x)if(a!=b)d=min(d,wt(a^b));
    for(int a:x)for(int b:x)if(wt(a^b)==d)
       for(const auto&t:G[a^b]){
           Word y;
           for(int j=0;j<SIZE;j++)y[j]=t[x[j]^a];
           sort(y.begin(),y.end());
           if(y<best)best=y;
       }
    if(best[0]!=0 || best[1]!=(1<<d)-1)abort();
    return best;
}
int main(){
    build();
    map<Word,int> M;
    int n=0;
    Word x;
    while(cin>>x[0]){
        for(int j=1;j<SIZE;j++){if(!(cin>>x[j]))return 1;}
        for(int t:x)if(t<0||t>=128)abort();
        n++;
        auto v=canon(x);
        M[v]++;
    }
    for(const auto&it:M){
        for(int v:it.first)cout<<v<<' ';
        cout<<'\n';
    }
    cerr<<"inputs "<<n<<" classes "<<M.size()<<endl;
}
