// Second independent integration of the one-frame hole and mismatch.
// The inner variable is height, the outer one is slope, avoiding inverse trig.
#include <cstdint>
#include <cassert>
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <vector>
using namespace std;
#ifdef NDEBUG
#error Assertions must stay on.
#endif
using L=int64_t;
using W=__int128_t;
constexpr L S=L(1)<<28;
L floorRoot(L p,L q){
 if(p<=0)return 0;
 assert(p<=q&&q<=(1LL<<56));
 W num=W(p)*S*S;
 L a=L(S*sqrt(double(p)/q));
 assert(0<=a&&a<2*S);
 while(W(a)*a*q>num)--a;
 while(W(a+1)*(a+1)*q<=num)++a;
 assert(W(a)*a*q<=num&&num<W(a+1)*(a+1)*q);
 return a;
}
L sq(L v){return v*v;}
L upRoot(L p,L q){return p<=0?0:floorRoot(p,q)+1;}
L divup(W a,L b){assert(a>=0&&b>0);return L((a+b-1)/b);}
L area(L n,bool mismatch){
 const L pi=1686629712;
 const L nna=sq(n);
 vector<W> acc(mismatch?n:1);
 L b=floorRoot(128,1000),A=upRoot(483,1000);
 for(L t=0;t<n;++t){
    L density=divup(W(S)*nna,nna+sq(t));
    L lower;
    if(!mismatch){
        L lo=max(b,floorRoot(517*nna-483*sq(t+1),1000*nna));
        L hi=min(A,upRoot(872*sq(t+1)-128*nna,1000*sq(t+1)));
        acc[0]+=W(density)*max<L>(0,hi-lo);
        continue;
    }
    L win=floorRoot(nna,2*nna+sq(t+1));
    L offer=t?floorRoot(872*sq(t)-128*nna,1000*sq(t)):0;
    lower=max(win,min(offer,floorRoot(483,1000)));
    auto bound=[&](L i,L j,L numerator){
       L r=sq(numerator);
       return upRoot(r,r+(nna+sq(i))*(nna+sq(j)));
    };
    for(L k=0;k<n;++k){
       // On the positive side, the worst separation is at the nearest
       // pair of endpoints, or zero when slope intervals coincide.
       L p=min(t+1,max(t,k)),q=min(k+1,max(k,t));
       L hi1=bound(p,q,nna+p*q);
       L hi2=max(bound(t,k,nna-t*k),bound(t+1,k+1,n*(t+k+2)));
       acc[k]+=W(density)*(max<L>(0,hi1-lower)+max<L>(0,hi2-lower));
    }
 }
 // pi is bounded below in units 2^-29. Density includes one factor of S.
 return divup(*max_element(acc.begin(),acc.end())*(mismatch?4:8),n*pi);
}
int main(){
 L hole=area(1<<17,false),ordered=area(2048,true);
 printf("Hole <= %lld / %lld, directed loss <= %lld / %lld\n",(long long)hole,(long long)S,(long long)ordered,(long long)S);
 assert(hole*100000<=7764*S&&ordered*10000<=55*S);
 puts("Both independent area checks passed.");
}
