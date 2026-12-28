// Independent checker. Its only inputs from the solver are discrete choices
// (equation number, pivot, back substitution count, null direction) and claims.
// It never reads a coefficient computed during elimination by the solver.
#include <algorithm>
#include <map>
#include <stdexcept>
#include <utility>
#include <vector>
namespace proof {
using I = long long;
using Big = __int128;
using Row = std::vector<std::pair<int,I>>;
void demand(bool b) { if(!b) throw std::runtime_error("bad certificate"); }
struct Stream {
    const I *first, *last;
    I read() { demand(first < last); return *first++; }
    int index(int bound) {
        I x=read(); demand(0<=x && x<bound); return int(x);
    }
    Row row(int n) {
        Row r;
        int len=index(n+1);
        for(int i=0;i<len;++i) {
            int j=index(n);
            I c=read();
            demand(c && -(1LL<<55)<=c && c<=(1LL<<55));
            demand(!i || r.back().first<j);
            r.emplace_back(j,c);
        }
        return r;
    }
};
int loc(int f,int i,int j) {
    if(i<j) std::swap(i,j);
    return f+i*(i+1)/2+j;
}
struct Replay {
    int n, rank=0;
    std::vector<int> order;
    std::vector<Row> basis;
    std::vector<I> diagonal;
    std::vector<Big> data;
    std::vector<int> touched;
    std::map<int,int> blocks;
    int base=0, dim=0;
    Row kernel;
    explicit Replay(int size): n(size),order(n,n),basis(n),diagonal(n),data(n) {}
    // The accumulator is directly addressed. Clear denominators by the
    // full pivot, and divide out the content using Euclid's algorithm.
    void cancel(Row &r,int p,I c) {
        demand(diagonal[p] && c);
        touched.clear();
        for(auto [j,w]:r) {
            data[j]=Big(w)*diagonal[p];
            touched.push_back(j);
        }
        for(auto [j,w]:basis[p]) {
            if(!data[j]) touched.push_back(j);
            data[j]-=Big(w)*c;
        }
        demand(!data[p]);
        Big g=0;
        for(int j:touched) {
            Big a=data[j]; if(a<0) a=-a;
            while(a) { Big t=g%a; g=a; a=t; }
            if(g==1) break;
        }
        r.clear();
        for(int j:touched) if(data[j]) {
            Big v=data[j]/g;
            demand(-(Big(1)<<55)<=v && v<=(Big(1)<<55));
            r.emplace_back(j,I(v));
            data[j]=0;
        }
    }
    void reduce(Row &r,int omit=-1,int times=-1) {
        while(times) {
            int p=-1,best=n; I c=0;
            for(auto [i,w]:r) if(i!=omit && order[i]<best) {
                best=order[i]; p=i; c=w;
            }
            if(p<0) { demand(times<0); return; }
            cancel(r,p,c);
            if(times>0) --times;
        }
    }
    void refresh(int p) {
        diagonal[p]=0;
        for(auto [i,w]:basis[p]) {
            if(i==p) diagonal[p]=w;
            else demand(order[i]>order[p]);
        }
        demand(diagonal[p]!=0);
    }
    void insert(Row v,int p) {
        demand(order[p]==n);
        reduce(v);
        order[p]=rank++;
        basis[p].swap(v);
        refresh(p);
    }
    void null_direction(Stream &events) {
        base=events.index(n);
        dim=blocks.at(base);
        kernel=events.row(dim);
        demand(!kernel.empty());
        // Form w^T G w by independent ordered products.
        std::map<int,I> a;
        for(auto [i,x]:kernel) {
            demand(-1000000<x && x<1000000);
            for(auto [j,y]:kernel) a[loc(base,i,j)]+=x*y;
        }
        Row r(a.begin(),a.end());
        reduce(r);
        demand(r.empty());
    }
    Row polarization(int j) {
        demand(j>=0 && j<dim);
        Row r;
        for(auto [i,v]:kernel) r.emplace_back(loc(base,i,j),v);
        return r;
    }
    void run(Stream source,int ne,int nt,const int *claims,Stream events) {
        std::vector<const I*> origins;
        for(int i=0;i<ne+nt;i++) {
            origins.push_back(source.first);
            source.row(n);
        }
        int count=source.index(n+1), total=0;
        for(int j=0;j<count;++j) {
            int f=source.index(n), d=source.index(500);
            demand(d>0 && f+d*(d+1)/2<=n && blocks.emplace(f,d).second);
        }
        for(auto [f,d]:blocks) {
            demand(total==f);
            total+=d*(d+1)/2;
        }
        demand(count==0 || total==n);
        auto original=[&](int i) {
            Stream s{origins.at(i),source.last};
            return s.row(n);
        };
        while(events.first<events.last) {
            I type=events.read();
            if(type==-1) {
                int p=events.index(n), t=events.index(n+1);
                demand(order[p]<n && t>0);
                reduce(basis[p],p,t);
                refresh(p);
            } else if(type==-2) null_direction(events);
            else if(type==-3) {
                int j=events.index(dim);
                insert(polarization(j),events.index(n));
            } else {
                demand(0<=type && type<ne);
                insert(original(int(type)),events.index(n));
            }
        }
        for(int j=0;j<nt;++j) if(claims[j]==1) {
            Row r=original(ne+j);
            reduce(r);
            demand(r.empty());
        }
    }
};
} // namespace proof

extern "C" int verify(int n,int ne,int nt,const long long *source,long long size,
                      const int *claims,const long long *events,long long len) {
    try {
        proof::demand(0<n && n<=100000 && ne>=0 && nt>=0 && size>=1 && len>=0);
        proof::Replay(n).run({source,source+size},ne,nt,claims,{events,events+len});
        return 1;
    } catch(...) { return 0; }
}
