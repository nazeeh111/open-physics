// Exact integer power vectors and upper/lower tests for the actual finite
// pair of trees. No floating-point arithmetic is used to choose the signs.
#ifdef NDEBUG
#error Build with assertions enabled
#endif
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using i64=std::int64_t;
using i128=__int128_t;
using std::vector;
using std::string;
string show(i128 v) {
    if (v<0) return "-"+show(-v);
    if (v<10) return string(1,'0'+(int)v);
    return show(v/10)+char('0'+v%10);
}
struct Pair {
    int n,N;
    vector<int> parent,child;
    vector<i64> x,y;
    explicit Pair(int n): n(n), N(2*((1<<n)-1)), parent(N,-1),child(N,-1),
        x(N*N,1), y(N*N,0) {
        // The heap number w has children 2w+1,2w+2 representing prepend.
        // Interleaved index 2w+i. Q maps it to 2*(2w+1+i) when defined.
        for(int w=0;w<(1<<(n-1))-1;w++) for(int i:{0,1}) {
            int src=2*w+i, dst=2*(2*w+1+i);
            assert(parent[dst]==-1);
            parent[dst]=src;
            child[src]=dst;
        }
        assert(n==8 && N==510);
    }
    void apply(i64 d,i64 k,i64 b) {
        for(int i=0;i<N;i++) for(int j=0;j<N;j++) {
            int a=parent[i],c=child[i],r=parent[j],s=child[j];
            i64 val=d*x[(i^1)*N+(j^1)] + (k-b)*(2-i%2-j%2)*x[i*N+j];
            if(a>=0) val+=k*x[a*N+j];
            if(c>=0) val+=k*x[c*N+j];
            if(r>=0) val+=k*x[i*N+r];
            if(s>=0) val+=k*x[i*N+s];
            if(a>=0 && s>=0) val+=b*x[a*N+s];
            if(c>=0 && r>=0) val+=b*x[c*N+r];
            y[i*N+j]=val;
        }
    }
    // Test s=p/1000, mu=m/5. Round every entry upward after max scaling.
    int test(i64 p,i64 m,int steps) {
        constexpr i64 q=1000, cap=10000000000LL;
        assert(5000<=p && p<=5184 && 0<=m && m<=5);
        i64 d=p*p-q*q,k=2*q*(p+q),b=2*(q*q/5)*m;
        // Each row sum <= d+6*k, and d+6*k < 1.1e8 here.
        assert(d+6*k<110000000);
        for(int step=0;step<steps;step++) {
            apply(d,k,b);
            i64 mx=*std::max_element(y.begin(),y.end());
            assert(mx>0 && mx<110000000LL*cap);
            for(int a=0;a<N*N;a++) {
                assert(y[a]>0);
                x[a]=((i128)y[a]*cap+mx-1)/mx;
            }
        }
        apply(d,k,b);
        i64 lambda=(p-q)*d-2*k*q;
        i128 rayleigh=0, largest=-((i128)1<<100);
        for(int a=0;a<N*N;a++) {
            i128 w=(i128)q*y[a]-(i128)lambda*x[a];
            rayleigh+=x[a]*w;
            largest=std::max(largest,w);
        }
        // |w| < 3e21, N^2 <= 260100, x <= 1e10. Hence
        // |rayleigh| < 8e36 < 2^127.
        int result=(rayleigh>0)?1:((largest<=0)?-1:0);
        std::cout<<"n "<<n<<" order "<<N*N<<" mu "<<m<<"/5 s "<<p
          <<"/1000 rayleigh numerator "<<show(rayleigh)<<" max residual "
          <<show(largest)<<" verdict "<<result<<std::endl;
        return result;
    }
};
int main(){
    Pair tree(8);
    int upper=tree.test(5113,5,960);
    int lower=tree.test(5112,5,440);
    assert(upper==-1 && lower==1);
    std::cout<<"Certified 5.112 < s8(1) <= 5.113"<<std::endl;
}
