// Time integration for the clipped, discrete score. All inputs are integers.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

#ifdef NDEBUG
#error Enable assertions
#endif

using U = std::uint64_t;
using Z = unsigned __int128;
using I = __int128;
constexpr U SCALE = U(1) << 56, RATE = 1000000000;
constexpr unsigned N = 50, M = 7, DIGIT = 1 << 13;
U exponential[4][DIGIT], matrix[N][N], width[N-1];

U ceil_product(U a, U b) {
    return U((Z(a)*b + SCALE-1) >> 56);
}

// Input c is a lower bound for 2^44 times the nonnegative argument.
U exponential_upper(U c) {
    if (c >= (U(1)<<50)) return exponential[3][1<<11]; // exp(-64)
    U x = exponential[0][c & (DIGIT-1)];
    U y = exponential[1][(c>>13) & (DIGIT-1)];
    U z = exponential[2][(c>>26) & (DIGIT-1)];
    U w = exponential[3][c>>39];
    return ceil_product(ceil_product(x,y), ceil_product(z,w));
}

void output(Z x) {
    if (x >= 10) output(x/10);
    std::cout << int(x%10);
}

int main(int argc, char** argv) {
    const bool free_weights = argc == 2 && std::string(argv[1]) == "--free";
    assert(argc == 1 || free_weights);
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    unsigned nr, resolution;
    std::cin >> nr >> resolution;
    assert(nr && nr <= 30000 && resolution && resolution <= 4096);
    std::vector<U> level(2*M*resolution);
    for (auto& y : level) {
        std::cin >> y;
        assert(y < 32*SCALE);
    }
    assert(std::is_sorted(level.begin(),level.end()));
    for (auto& row : exponential) {
        for (auto& x : row) { std::cin >> x; assert(x <= SCALE); }
        assert(row[0] == SCALE);
    }
    for (auto& x : width) { std::cin >> x; assert(x < SCALE); }
    U col[N]{};
    for (auto& row : matrix) {
        U sum=0;
        for (unsigned j=0;j<N;++j) {
            std::cin >> row[j];
            assert(row[j] && row[j] < RATE);
            col[j] += row[j];
            sum += row[j];
        }
        assert(sum == RATE);
    }
    bool balanced = true;
    for (auto x : col) if (x != RATE) balanced = false;
    assert(balanced != free_weights);
    assert(std::cin);

    I total=0;
    for (unsigned r=0;r<nr;++r) {
        U layer[N];
        for (auto& x : layer) { std::cin >> x; assert(x <= SCALE); }
        assert(std::cin);
        // lower counts units of 2^(-56-40). upper counts units of 2^-56.
        Z lower=0;
        U upper=0, start=0;
        std::size_t cursor=0;
        for (unsigned i=0;i<N;++i) {
            Z sum=0;
            for (unsigned j=0;j<N;++j) sum += Z(matrix[i][j])*layer[j];
            U rate=U(sum/RATE);
            U lo=rate ? rate-1 : 0;
            U hi=std::min(SCALE,rate+3);
            upper += hi;
            U end = i+1==N ? 32*SCALE : start+ceil_product(hi,width[i]);
            assert(end >= start && end <= 32*SCALE);
            // Each threshold needs an exponential in just one time stratum.
            Z inv=(Z(1)<<88)/hi;
            U count=0;
            while (cursor<level.size() && level[cursor] < end) {
                U h=level[cursor++];
                if (h<=start) continue;
                U z=std::min(h-start,64*hi);
                U c=U((inv*z)>>44);
                U x=(N-i)*(SCALE-exponential_upper(c));
                count += std::min(SCALE,x)>>16;
            }
            count += U(level.size()-cursor)<<40;
            lower += lo*Z(count);
            start=end;
        }
        assert(cursor==level.size());
        I value=I(lower/(Z(N)*resolution*(U(1)<<40))) - I((Z(M)*upper+N-1)/N);
        I k=2*r+1;
        total += k*k*value;
    }
    assert(total>0);
    output(Z(total));
    std::cout << '\n';
}
