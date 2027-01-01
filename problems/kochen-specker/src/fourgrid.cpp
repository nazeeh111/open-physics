// Second cap check for the 4-step extremum. Independent grid and comparisons.
#include <array>
#include <algorithm>
#include <cstdio>
#include <cassert>
#ifdef NDEBUG
#error Assertions must be enabled
#endif
using namespace std;
using I=__int128;
constexpr I one=100000000,sq=one*one,minDot=55700000;
I floorRoot(I x) {
    I l=0,r=2*sq;
    assert(x>=0&&x<r*r);
    while(r-l>1) {
        I k=(l+r)/2;
        if(k*k<=x)l=k;else r=k;
    }
    return l;
}
I common(I x,I y){
    I num=x*y-floorRoot((sq-x*x)*(sq-y*y))-1;
    return num<0 ? -((-num+one-1)/one) : (num/one);
}
I center(I a,I b){
    I d=0;
    if(b*b<minDot*one)d=minDot*one/b-b;
    if(a*a>minDot*one)d=a-(minDot*one+a-1)/a;
    return floorRoot((4*one*minDot+d*d)*one/(2*(one+minDot)));
}
struct Grid {
    I g[4][4]{};
    int tested=0,replace=0,inside=0;
    void set(int u,int v,I dot){
        assert(3*dot>one&&dot<=one);
        g[u][v]=g[v][u]=dot;
    }
    void verify(bool parallel){
        for(int i=0;i<4;++i)set(i,i,one);
        for(int b=1;b<4;++b)for(int a=0;a<b;++a)
        for(int d=1;d<4;++d)for(int c=0;c<d;++c){
            if(a==c&&b==d)continue;
            if(parallel){
                // Redirect CD paired with a seed-child pair, or two
                // seed-child pairs with distinct seeds and distinct children.
                int mask=(1<<a)|(1<<b)|(1<<c)|(1<<d);
                if((mask&12)==12 && b!=1 && d!=1 && a!=c){
                    ++replace;continue;
                }
            }else if(a==0&&b==1&&c==1&&d==3){++inside;continue;}
            else if(c==0&&d==1&&a==1&&b==3){++inside;continue;}
            I u=g[a][b],v=g[c][d],s=g[a][c]+g[a][d]+g[b][c]+g[b][d];
            if(u+v<=one)assert(s*s>8*sq);
            else{
                I x=u*(one-v),y=v*(one-u);
                I z=s*s-8*(x+y);
                assert(z>0&&z*z>256*x*y);
            }
            ++tested;
        }
    }
};
int main(){
    Grid grid;
    grid.set(0,1,minDot);
    const int n=121;
    for(int b=1;b<=n;++b)for(int a=1;a<=b;++a){
        I x=one-(one-minDot)*(n+1-a)/n-1,u=one-(one-minDot)*(n-a)/n;
        I y=one-(one-minDot)*(n+1-b)/n-1,v=one-(one-minDot)*(n-b)/n;
        I r=minDot*one/u,w=minDot*one/v;
        grid.set(0,2,x);grid.set(0,3,y);grid.set(1,2,r);
        grid.set(1,3,w);
        grid.set(2,3,max({common(x,y),common(r,w),common(center(x,u),center(y,v))}));
        grid.verify(true);
        grid.set(1,3,(minDot*(2*sq-v*v)/v-floorRoot((sq-minDot*minDot)*(sq-y*y))-1)/one);
        grid.set(2,3,x*one/v);
        grid.verify(false);
    }
    assert(grid.tested==46*n*(n+1)/2&&grid.inside==n*(n+1)&&grid.replace==6*n*(n+1));
    printf("%d cells. %d strict cap bounds, %d delayed or exchanged, %d critical. Equal pairs separately excluded.\n",n*(n+1),grid.tested,grid.replace,grid.inside);
}
