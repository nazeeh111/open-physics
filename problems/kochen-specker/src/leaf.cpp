// Check the angle thresholds independently on rational grids.
// The endpoint clearance is tested by squaring instead of rounding a sum
// of square roots. All products below have at most four scale factors.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <utility>
#include <vector>
#ifdef NDEBUG
#error Assertions required
#endif
using I=__int128_t;
using namespace std;
constexpr I S=10000000,Q=S*S;
I root(I p){
    assert(0<=p&&p<=8*Q*Q);
    I a=0,b=3*Q;
    while(a+1<b){
       I m=(a+b)/2;
       if(m*m>p)b=m;else a=m;
    }
    return a;
}
I safe(I a,I b){
   assert(0<a&&a<=S&&0<b&&b<=S);
   I n=a*b-root((Q-a*a)*(Q-b*b))-1;
   return n>0?n/S:0;
}
I fromCap(I dot,I w){
   assert(0<dot&&dot<=S&&0<w&&w<=2*S);
   if(w*w*(2*S-dot)>=4*S*Q)return root(w*w/2-Q);
   I n=w*root(dot*S)-1-root((S-dot)*S*(2*Q+2*S*dot-w*w)/2);
   assert(n>0);
   return n/(S+dot);
}
struct Points{
 I g[5][5];
 void set(int i,int j,I x){assert(x>0&&x<=S);g[j][i]=g[i][j]=x;}
 void check(int n)const{
    // A necessary condition for perpendicular outputs is the collision
    // of the enlarged midpoint caps.
    for(int a=0;a<n;++a)for(int b=0;b<a;++b){
        I x=g[a][b];assert(3*x>S);
        for(int c=0;c<n;++c)for(int d=0;d<c;++d){
            if(c==a&&d==b)continue;
            I y=g[c][d],t=g[a][c]+g[b][c]+g[a][d]+g[b][d];
            if(x+y<=S){assert(t*t>8*Q);continue;}
            I A=x*(S-y),B=y*(S-x),W=t*t-8*(A+B);
            assert(W>0&&W*W>256*A*B);
        }
    }
 }
};
I closeness(I a,I l,I h){
   I r=0;
   if(l*l>S*a)r=l-a*S/l-1;
   if(h*h<S*a)r=a*S/h-h;
   return root(S*(4*a*S+r*r)/(2*(S+a)));
}
void four(){
   const I t=5773*S/10000;
   Points p{};p.set(0,1,t);
   for(int j=0;j<4;++j)p.set(j,j,S);
   int cells=0;
   // 110 equal subintervals, ordered by the cosines at the common seed.
   const int n=110;
   for(int i=0;i<n;++i)for(int j=i;j<n;++j){
      I x=t+(S-t)*i/n,u=t+((S-t)*(i+1)+n-1)/n;
      I y=t+(S-t)*j/n,v=t+((S-t)*(j+1)+n-1)/n;
      p.set(0,2,x);p.set(0,3,y);
      p.set(1,2,t*S/u);p.set(1,3,t*S/v);
      p.set(2,3,max({safe(closeness(t,x,u),closeness(t,y,v)),
                     safe(x,y),safe(t*S/u,t*S/v)}));
      p.check(4);++cells;
      I h=(t*(2*Q-v*v)/v-root((Q-t*t)*(Q-y*y))-1)/S;
      p.set(1,3,h);p.set(2,3,x*S/v);
      p.check(4);++cells;
   }
   printf("Four steps verified, %d cells\n",cells);fflush(stdout);
}
int cellCount=0;
void add(Points& p,int k){
   if(k==5){p.check(5);++cellCount;return;}
   constexpr int cuts=20;
   for(int j=0;j<k;++j)for(int i=0;i<j;++i){
       I a=p.g[i][j];
       for(int l=0;l<cuts;++l){
          I u=(l+1)*a+(cuts-l-1)*S,v=l*a+(cuts-l)*S;
          p.set(i,k,u/cuts);p.set(j,k,cuts*a*S/v);
          for(int w=0;w<k;++w)if(i!=w&&j!=w){
              I x=p.g[i][w],y=p.g[j][w];
              I lo=fromCap(a,x+y);
              p.set(w,k,max({lo,safe(p.g[k][i],x),safe(p.g[k][j],y)}));
          }
          add(p,k+1);
       }
   }
}
int main(){
 four();
 Points p{};p.set(0,1,7*S/10);
 for(int i=0;i<5;++i)p.set(i,i,S);
 add(p,2);
 assert(cellCount==144000);
 printf("Five steps verified, %d cells\n",cellCount);
}
