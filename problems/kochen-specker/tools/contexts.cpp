// Independent finite sign test for active contexts in NINE.md.
// Normalize columns at each full basis. Pair labels are quotiented
// by the entire group preserving the prescribed missing contacts.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <utility>
#include <vector>
#ifdef NDEBUG
#error Assertions required
#endif
using namespace std;
using Mask=unsigned __int128;
using Slots=array<int,4>;
using Count=uint64_t;

struct Matrix {
    int r=0,c=0,a[3][3]{},x=-1,y=-1;
    Matrix transpose()const{
        Matrix t;
        t.r=c;t.c=r;t.x=y;t.y=x;
        for(int i=0;i<r;i++)for(int j=0;j<c;j++)t.a[j][i]=a[i][j];
        return t;
    }
    bool positive()const{
        for(int i=0;i<r;i++){
            if(*max_element(a[i],a[i]+c)<=0)return false;
            if(c==3)for(int j=0;j<i;j++){
                bool plus=false,minus=false;
                for(int k=0;k<c;k++){
                    int v=a[i][k]*a[j][k];
                    plus|=v>0;minus|=v<0;
                }
                if(!plus||!minus)return false;
            }
        }
        return true;
    }
    bool ordered()const{
        assert(r==2&&c==3);
        for(int t=0;t<2;t++)if(make_pair(a[0][t],a[1][t])>
                                      make_pair(a[0][t+1],a[1][t+1]))return false;
        return true;
    }
};

vector<Matrix> enumerate(int r,int c,int zeros){
    vector<Matrix> list;
    int size=1;for(int i=0;i<r*c;i++)size*=3;
    for(int j=0;j<size;++j){
        int u=j,nonpositive=0,z=0;
        Matrix M;
        M.r=r;M.c=c;
        for(int i=0;i<r;i++)for(int k=0;k<c;k++){
            int h=M.a[i][k]=u%3-1;
            u/=3;
            if(!h){++z;M.x=i;M.y=k;}
            nonpositive+=h<=0;
        }
        if(z!=zeros||(r==2&&c==2&&nonpositive>1))continue;
        if(M.positive()&&M.transpose().positive())list.push_back(M);
    }
    return list;
}

// The signs of -C_ij and the entries summed to give (AB)_ij
// must feature both signs, or vanish throughout.
bool product(const Matrix&A,const Matrix&B,const Matrix&C){
    assert(A.c==3&&B.r==3&&A.r==C.r&&B.c==C.c);
    for(int i=0;i<A.r;++i)for(int j=0;j<B.c;++j){
        int lo=-C.a[i][j],hi=lo;
        for(int k=0;k<3;++k){
            int v=A.a[i][k]*B.a[k][j];
            lo=min(lo,v);hi=max(hi,v);
        }
        if((lo<0)!=(hi>0))return false;
    }
    return true;
}

struct Graph{
    unsigned g[24]{};
    bool add(int u,int v){
        if(u<0)return true;
        assert(v>=0&&u<24&&v<24&&u!=v&&!(g[u]>>v&1));
        // A new square would give some pair a second common vertex.
        for(unsigned m=g[u];m;m&=m-1)if(g[__builtin_ctz(m)]&g[v])return false;
        g[u]|=1u<<v;g[v]|=1u<<u;
        return true;
    }
    bool link(int u,int v,const Matrix&M){
        return M.x<0||add(u+M.x,v+M.y);
    }
};
const auto allP=enumerate(2,2,1),emptyP=enumerate(2,2,0),
           pairbase=enumerate(2,3,1),bases=enumerate(3,3,1);
Mask pairMask[24][24],fullMask[126][126];
Mask single(int i){assert(i>=0&&i<126);return Mask(1)<<i;}
int first(Mask x){
    uint64_t a=uint64_t(x);
    return a?__builtin_ctzll(a):64+__builtin_ctzll(uint64_t(x>>64));
}
void initialize(){
    assert(allP.size()==4&&emptyP.size()==5&&pairbase.size()==24&&bases.size()==126);
    for(int a=0;a<24;++a)for(int b=0;b<24;++b)for(int c=0;c<126;++c){
        const auto&A=pairbase[a],&B=pairbase[b],&C=bases[c];
        if(product(A,C,B)&&product(B,C.transpose(),A))
            pairMask[a][b]|=single(c);
    }
    for(int a=0;a<126;++a)for(int b=0;b<126;++b)for(int c=0;c<126;++c){
        const auto&A=bases[a],&B=bases[b],&C=bases[c];
        if(product(A,C,B)&&product(B,C.transpose(),A)&&product(A.transpose(),B,C))
            fullMask[a][b]|=single(c);
    }
}

struct Check {
    int b,t;
    bool missing[4][4]{};
    Matrix pp[4][4];
    vector<pair<int,int>> jobs;
    vector<Slots> profiles;
    int use[6]{},M[6][6]{};
    Count hits[7]{};
    int pos(int j)const{return 2*b+3*j;}
    bool representative()const{
        Slots z{0,1,2,3};
        auto label=[&](Slots p,int f){
            uint64_t code=0;
            for(auto [i,j]:jobs)for(int a:{0,1})for(int c:{0,1})
                code=3*code+1+pp[p[i]][p[j]].a[a^((f>>i)&1)][c^((f>>j)&1)];
            return code;
        };
        auto own=label(z,0);
        do{
            bool valid=true;
            for(auto [i,j]:jobs)if(missing[i][j]!=missing[z[i]][z[j]])valid=false;
            if(valid)for(int f=0;f<(1<<b);++f)if(label(z,f)<own)return false;
        }while(next_permutation(z.begin(),z.begin()+b));
        return true;
    }
    void profile(int i,Slots s,Graph g){
        if(i==b){profiles.push_back(s);return;}
        for(int x=0;x<24;x++){
            const auto&X=pairbase[x];
            if(!i&&!X.ordered())continue;
            bool ok=true;
            for(int j=0;j<i&&ok;++j)
                ok=product(pairbase[s[j]],X.transpose(),pp[j][i]);
            if(!ok)continue;
            Graph h=g;
            if(!h.link(2*i,pos(0),X))continue;
            s[i]=x;profile(i+1,s,h);
        }
    }
    void cross(int j,int i,Graph g){
        if(i==j){
            ++hits[j+1];
            if(j+1==t)return;
            extend(j+1,g);return;
        }
        Mask allowed=single(125)*2-1;
        auto &A=profiles[use[i]],&B=profiles[use[j]];
        for(int l=0;l<b;++l)allowed&=pairMask[A[l]][B[l]];
        for(int l=0;l<i;++l)allowed&=fullMask[M[l][i]][M[l][j]];
        for(;allowed;allowed&=allowed-1){
            int k=first(allowed);
            Graph h=g;
            if(!h.link(pos(i),pos(j),bases[k]))continue;
            M[i][j]=k;
            cross(j,i+1,h);
        }
    }
    void extend(int j,const Graph&g){
        for(int q=j?use[j-1]:0;q<int(profiles.size());++q){
            Graph h=g;
            bool good=true;
            for(int k=0;k<b&&good;++k)
                good=h.link(2*k,pos(j),pairbase[profiles[q][k]]);
            if(!good)continue;
            use[j]=q;
            cross(j,0,h);
        }
    }
    void pairs(size_t k,Graph g){
        if(k==jobs.size()){
            if(!representative())return;
            ++hits[0];
            profiles.clear();
            profile(0,Slots{},g);
            extend(0,g);return;
        }
        auto [i,j]=jobs[k];
        for(const auto&P:missing[i][j]?emptyP:allP){
            Graph h=g;
            if(!h.link(2*i,2*j,P))continue;
            pp[i][j]=P;pp[j][i]=P.transpose();
            pairs(k+1,h);
        }
    }
    void run(char name,int nc,int nt,int omissions){
        b=nc;t=nt;
        assert(b<=4&&t<=5&&b*2+t*3<=24);
        for(int i=0;i<omissions;++i)missing[2*i][2*i+1]=missing[2*i+1][2*i]=true;
        Graph g;
        for(int i=0;i<b;++i){
            assert(g.add(2*i,2*i+1));
            for(int j=i+1;j<b;++j)jobs.emplace_back(i,j);
        }
        for(int j=0;j<t;++j){
            int a=pos(j);
            assert(g.add(a,a+1)&&g.add(a,a+2)&&g.add(a+1,a+2));
        }
        pairs(0,g);
        cout<<name;for(int i=0;i<=t;i++)cout<<' '<<hits[i];cout<<endl;
        assert(hits[t-1]&&hits[t]==0);
    }
};

int main(){
    initialize();
    Check{}.run('A',3,4,0);
    Check{}.run('B',3,5,1);
    Check{}.run('C',4,3,1);
    Check{}.run('D',4,4,2);
}
