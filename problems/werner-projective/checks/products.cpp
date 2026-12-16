// Expand sums of squared tensors for the five- and six-setting bounds.
// Each 3-bit digit in a monomial key holds an exponent between 0 and 5.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using I = std::int64_t;
using Z = __int128_t;

static void test(bool ok) {
    if (!ok) throw std::runtime_error("invalid product data");
}

static I number(I lo, I hi) {
    I x;
    test(bool(std::cin >> x) && lo <= x && x <= hi);
    return x;
}

static std::string decimal(Z a) {
    if (a < 0) return "-" + decimal(-a);
    if (a < 10) return std::to_string(int(a));
    return decimal(a / 10) + char('0' + a % 10);
}

static I code(int i) { return I(1) << (3 * i); }

static std::vector<I> labels(int d, int pairs, bool use_t) {
    std::vector<I> u(1);
    int length = pairs + int(use_t);
    if (d) for (int i=0; i<length; ++i) u.push_back(code(i));
    if (d == 2)
        for (int i=0; i<pairs; ++i)
            for (int j=i; j<length; ++j) u.push_back(code(i)+code(j));
    return u;
}

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    const int width=number(5,6);
    I edge[6][6]{};
    int number_edge=0;
    for (int i=0; i<width; ++i)
        for (int j=i+1; j<width; ++j)
            edge[i][j]=edge[j][i]=code(number_edge++);

    const bool use_t = number(0,1) != 0;
    const int blocks = number(1,1024);
    constexpr I M = I(1) << 41;
    std::unordered_map<I,Z> result;
    for (int z=0; z<blocks; ++z) {
        int k=number(0,4), d=number(0,2), n=number(1,240);
        test(k+2*d<=5);
        auto tags=labels(d,number_edge,use_t);
        const int q=int(tags.size());
        int size=q;
        for (int j=0; j<k; ++j) size*=width;
        test(size<=4096);
        std::vector<std::vector<I>> v(size,std::vector<I>(n));
        for (int a=0; a<n; ++a) {
            std::vector<I> factor(a+1);
            for (auto &x : factor) x=number(-M,M);
            const int entries=number(1,size);
            int last=-1;
            for (int j=0; j<entries; ++j) {
                int index=number(last+1,size-1);
                last=index;
                I coeff=number(-32,32);
                for (int l=0; l<=a; ++l) v[index][l]+=coeff*factor[l];
            }
        }
        std::vector<int> support;
        for (int i=0; i<size; ++i) {
            bool nonzero=false;
            for (auto x:v[i]) {
                test(x>=-M && x<=M);
                if (x) nonzero=true;
            }
            if (nonzero) support.push_back(i);
        }
        for (int i:support) for (int j:support) {
            if (j>i) break;
            Z dot=0;
            for (int l=0; l<n; ++l) dot+=Z(v[i][l])*v[j][l];
            if (!dot) continue;
            I key=tags[i%q]+tags[j%q];
            int u=i/q, w=j/q;
            for (int l=0; l<k; ++l) {
                key+=edge[u%width][w%width];
                u/=width;
                w/=width;
            }
            result[key]+=(i==j ? 1 : 2)*dot;
        }
    }
    std::cin >> std::ws;
    test(std::cin.eof());
    for (auto [key,x]:result)
        if (x) std::cout<<key<<" "<<decimal(x)<<"\n";
}
