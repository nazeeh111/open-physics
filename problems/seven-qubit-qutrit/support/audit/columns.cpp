// Independent support enumeration. Use the n-bit set of row positions for each
// whole column. Quotient the first four columns once only. Keep the tail labeled.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using I=int64_t;
using Set=array<int,15>;
static int pop(int i){return __builtin_popcount(unsigned(i));}
static int64_t maxMinor = 0;
static int64_t exact(I u,I v){
    assert(v && u%v==0);
    I t=u/v;
    maxMinor=max(maxMinor,abs(t));
    assert(abs(t)<=662000000);
    return t;
}

// A has one row per nonempty sign of degree <=2 and one column per
// distinct support prefix. Eliminate only below the pivot, fraction-free.
// Back-substitute with the last signed pivot as denominator.
static bool admissible(const Set& r,int k,int d){
    I A[28][15];
    int m=0;
    for(int mask=(1<<k)-1;mask>0;--mask){
        if(pop(mask)>2)continue;
        for(int j=0;j<d;j++)A[m][j]=(pop(mask&r[j])&1)?-1:1;
        ++m;
    }
    int used[15]{}, piv[15], rank=0;
    I D=1;
    for(int j=0;j<d&&rank<m;j++){
        int p=rank;
        while(p<m&&!A[p][j])++p;
        if(p==m)continue;
        used[j]=1;
        piv[rank]=j;
        if(p!=rank)for(int h=0;h<d;h++)swap(A[p][h],A[rank][h]);
        I c=A[rank][j];
        for(int i=rank+1;i<m;i++) {
            for(int h=j+1;h<d;h++)
                A[i][h]=exact(c*A[i][h]-A[i][j]*A[rank][h],D);
            A[i][j]=0;
        }
        ++rank;
        D=c;
    }
    if(rank==d)return false;
    bool opposite[15]{};
    for(int j=0;j<d;j++)if(!used[j]){
        I x[15]{};
        for(int i=rank-1;i>=0;--i){
            I z=D*A[i][j];
            for(int h=i+1;h<rank;h++)z-=A[i][piv[h]]*x[h];
            x[i]=exact(z,A[i][piv[i]]);
            if(D*x[i]<0)opposite[i]=true;
        }
    }
    for(int i=0;i<rank;i++)if(!opposite[i])return false;
    return true;
}

struct Search {
    int n;
    int col[7]{}, size[7]{};
    vector<int> byWeight[8];
    I nodes[8]{}, passed[8]{}, distinct=0, noSingles=0, survivors=0;

    // At k=4 choose a minimum under the full block symmetry. No partial
    // comparisons on k=1,2,3 or on the final three columns are used.
    bool firstFour(){
        auto sortedRows=[&](const array<int,4> &perm, int flip){
            Set x{};
            for(int i=0;i<n;i++){
                int v=0;
                for(int j:perm)v=(v<<1)|((col[j]>>i)&1);
                x[i]=v^flip;
            }
            sort(x.begin(),x.begin()+n);
            return x;
        };
        array<int,4> p={0,1,2,3};
        auto original=sortedRows(p,0);
        int balanced=0;
        for(int j:p)if(size[j]*2==n)balanced|=8>>j;
        do{
            bool allow=true;
            for(int j=0;j<4;j++)if(size[p[j]]!=size[j])allow=false;
            if(!allow)continue;
            for(int flip=balanced;;flip=(flip-1)&balanced){
                if(sortedRows(p,flip)<original)return false;
                if(!flip)break;
            }
        }while(next_permutation(p.begin(),p.end()));
        return true;
    }

    void finalTest(const Set& r){
        ++distinct;
        int edges[7]{}, exchanges[128][2]{};
        // Iterate unordered row pairs. A two-bit change is either
        // parallel (00<->11) or antiparallel (01<->10).
        for(int i=0;i<n;i++)for(int j=0;j<i;j++){
            int diff=r[i]^r[j];
            if(pop(diff)==1)++edges[__builtin_ctz(unsigned(diff))];
            if(pop(diff)==2)++exchanges[diff][pop(diff&r[i])&1];
        }
        for(int e:edges)if(e>0&&e<=3)return;
        ++noSingles;
        for(auto &pair:exchanges)for(int e:pair)if(e==1)return;
        ++survivors;
        for(int i=0;i<n;i++)cout<<r[i]<<' ';
        cout<<endl;
    }

    void visit(int k,int ties,int lower){
        if(k==4&&!firstFour())return;
        ++nodes[k];
        if(k>=4){
            Set rows{};
            int d=0;
            for(int i=0;i<n;i++){
                if(i>0&&((ties>>(i-1))&1))continue;
                int value=0;
                for(int j=0;j<k;j++)value=2*value+((col[j]>>i)&1);
                assert(!d||rows[d-1]<value);
                rows[d++]=value;
            }
            if(!admissible(rows,k,d))return;
            ++passed[k];
            if(k==7){
                if(d==n)finalTest(rows);
                return;
            }
        }
        for(int v=lower;v<=n/2;v++){
            size[k]=v;
            for(int x:byWeight[v]){
                // In a class of still-tied rows the column is 00...011...1.
                if((x&~(x>>1)&ties)!=0)continue;
                bool ok=true;
                for(int j=0;j<k;j++){
                    int t=pop(x&col[j]);
                    if(min({t,v-t,size[j]-t,n-v-size[j]+t})<3){ok=false;break;}
                }
                if(ok){
                    col[k]=x;
                    visit(k+1,ties&~(x^(x>>1)),v);
                }
            }
        }
    }

    void run(int N){
        n=N;
        for(int x=0;x<(1<<n);x++)if(pop(x)>=6&&pop(x)<=n/2)byWeight[pop(x)].push_back(x);
        visit(0,(1<<(n-1))-1,6);
        cout<<"n="<<n<<" nodes";
        for(I x:nodes)cout<<' '<<x;
        cout<<" passed";
        for(int k=4;k<=7;k++)cout<<' '<<passed[k];
        cout<<" distinct "<<distinct<<" passOneBit "<<noSingles<<" passBoth "<<survivors<<" maxMinor "<<maxMinor<<endl;
        assert(!survivors);
    }
};
int main(){
    for(int n=12;n<=15;n++){
        maxMinor=0;
        Search s;
        s.run(n);
    }
}
