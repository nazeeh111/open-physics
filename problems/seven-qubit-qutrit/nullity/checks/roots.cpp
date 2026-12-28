// All 2^21 labelled graphs. A graph state's stabilizer is (x,Gx).
// A single Pauli connects it to its spin reversal exactly when its
// graph-basis shift is 1+G1, where 1 is the all-ones vector.
#include <array>
#include <iostream>
#include <stdexcept>
#include <vector>

using Adjacency = std::array<int,7>;

int edge(int i,int j) {
    if (i>j) std::swap(i,j);
    return 1 << (j*(j-1)/2+i);
}

Adjacency unpack(int g) {
    Adjacency row{};
    for(int i=0;i<7;i++) for(int j=i+1;j<7;j++) {
        if(g & edge(i,j)) { row[i]|=1<<j; row[j]|=1<<i; }
    }
    return row;
}

bool eligible(int g) {
    auto row=unpack(g);
    int flip=127;
    for(int i=0;i<7;i++){
        if(__builtin_popcount(unsigned(row[i]))<2) return false;
        flip^=row[i];
        for(int j=0;j<i;j++)
            if(!((row[i]^row[j])&~((1<<i)|(1<<j)))) return false;
    }
    for(int i=0;i<7;i++)
        if(flip==(1<<i) || flip==row[i] || flip==(row[i]^(1<<i))) return false;
    return true;
}

int main() {
    constexpr int n=1<<21;
    std::vector<unsigned char> state(n);
    int count=0;
    for(int g=0;g<n;g++) if(eligible(g)){ state[g]=1; count++; }
    for(int root:{103864,104020,104096}){
        if(state[root]!=1) throw std::runtime_error("repeated or invalid root");
        std::vector<int> queue;
        auto push=[&](int g) {
            if(!state[g]) throw std::runtime_error("orbit leaves the eligible set");
            if(state[g]==1){ state[g]=2; queue.push_back(g); --count; }
        };
        push(root);
        for(size_t h=0;h<queue.size();h++){
            int g=queue[h];
            auto row=unpack(g);
            for(int i=0;i<7;i++) {
                int change=0;
                for(int j=0;j<7;j++) if(row[i]&(1<<j))
                    for(int k=0;k<j;k++) if(row[i]&(1<<k)) change^=edge(j,k);
                push(g^change);
                if(i==6) continue;
                change=0;
                for(int j=0;j<7;j++) if(j!=i && j!=i+1 && ((row[i]^row[i+1])&(1<<j)))
                    change^=edge(i,j)|edge(i+1,j);
                push(g^change);
            }
        }
        std::cout << root << ' ' << queue.size() << '\n';
    }
    if(count) throw std::runtime_error("uncovered labelled graph");
}
