// Support in a product basis when all one- and two-site Pauli means vanish.
// Split on a saturated atom. Other supports are built by adding columns.
#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>
#include <cstdlib>
using namespace std;
using Word=array<unsigned char,16>;
using Count=long long;
int wt(int x){return __builtin_popcount((unsigned)x);}
struct Binary{
    int n;
    Word row{};
    Count nodes[8]{},distinct=0,transitions=0,remain=0;
    int balance[7][2]{};
    // A one-bit transition with a nonzero term needs at least
    // four terms. A two-bit transition cannot have just one.
    bool feasible()const{
        for(int j=0;j<7;j++){
            int count=0,m=1<<j;
            for(int i=0;i<n;i++)if(!(row[i]&m)&&binary_search(row.begin(),row.begin()+n,row[i]|m))count++;
            if(count>0&&count<4)return false;
        }
        for(int i=0;i<7;i++)for(int j=0;j<i;j++)for(int s=0;s<2;s++){
            int count=0,m=(1<<i)|(1<<j);
            for(int k=0;k<n;k++)if((row[k]&m)==s*(1<<j)&&binary_search(row.begin(),row.begin()+n,row[k]^m))count++;
            if(count==1)return false;
        }
        return true;
    }
    void complete(){
        if(adjacent_find(row.begin(),row.begin()+n)!=row.begin()+n)return;
        distinct++;
        if(!feasible())return;
        transitions++;
        remain++;
        for(int j=0;j<n;j++)cout<<int(row[j])<<(j+1<n?' ':'\n');
    }
    // Split the multiplicity of one prefix value between its
    // two children. vis[i][b] counts rows with bit i equal to b,
    // excluding rows already marked one in the new column.
    void extend(int k,int start,int ones,int low,int vis[7][2]){
        if(start==n){
            if(ones!=low)return;
            Word old=row;sort(row.begin(),row.begin()+n);
            if(!minimal(k+1)){row=old;return;}
            descend(k+1,ones);
            row=old;
            return;
        }
        int x=row[start],end=start+1;
        while(end<n&&row[end]==x)end++;
        for(int c=0;c<=end-start;c++){
            if(ones+c>low||ones+c+n-end<low)continue;
            bool ok=true;
            for(int i=0;i<k;i++) {
                int b=x>>i&1;
                if(vis[i][b]-c<3||balance[i][b]-vis[i][b]+c+future[k][end][i][b]<3){ok=false;break;}
            }
            if(!ok)continue;
            for(int i=0;i<k;i++)vis[i][x>>i&1]-=c;
            for(int i=start;i<start+c;i++)row[i]=x+(1<<k);
            extend(k,end,ones+c,low,vis);
            for(int i=start;i<start+c;i++)row[i]=x;
            for(int i=0;i<k;i++)vis[i][x>>i&1]+=c;
        }
    }
    int cnt[7]{};
    int future[8][17][7][2]{};
    // The collapsed row probabilities are positive and annihilate all
    // nonconstant signs of degrees one and two. Only an equation with
    // coefficients all of the same sign rules out a positive assignment.
    bool equations(int k) {
        int distinct[16],d=0;
        for(int i=0;i<n;i++)
            if(i==0||row[i]!=row[i-1])distinct[d++]=row[i];
        long long u[16][16]{};
        long long w[16];
        auto add=[&](int m) {
            for(int i=0;i<d;i++)w[i]=1-2*(wt(distinct[i]&m)&1);
            for(int i=0;i<d;i++){
                if(!w[i])continue;
                if(!u[i][i]){
                    for(int l=i;l<d;l++)u[i][l]=w[l];
                    return;
                }
                long long g=0;
                for(int l=i+1;l<d;l++){
                    w[l]=w[l]*u[i][i]-w[i]*u[i][l];
                    g=gcd(g,w[l]);
                }
                if(!g)return;
                for(int l=i+1;l<d;l++){
                    w[l]/=g;
                    if(abs(w[l])>1000000000)return;
                }
            }
        };
        for(int i=0;i<k;i++){
            add(1<<i);
            for(int j=0;j<i;j++)add((1<<i)|(1<<j));
        }
        for(int i=d-1;i>=0;i--){
            if(!u[i][i])continue;
            for(int j=d-1;j>i;j--){
                if(!u[j][j]||!u[i][j])continue;
                long long g=0,y=u[i][j],x=u[j][j];
                for(int l=i;l<d;l++){
                    u[i][l]=x*u[i][l]-y*u[j][l];
                    g=gcd(g,u[i][l]);
                }
                for(int l=i;l<d;l++){
                    u[i][l]/=g;
                    if(abs(u[i][l])>1000000000)return true;
                }
            }
            bool opp=false;
            for(int j=i+1;j<d;j++)if(u[i][i]*u[i][j]<0)opp=true;
            if(!opp)return false;
        }
        return true;
    }
    // Maximize the concatenation of prefix histograms, shortest
    // first. A comparison decided at depth k is unchanged on every
    // completion. The bucket for r at depth d is 2^d + r, with
    // the first column stored in the lowest bit.
    static void add_path(int *hist,int x,int k){
        for(int d=1;d<=k;d++){
            const int m=1<<d;
            ++hist[m+(x&(m-1))];
        }
    }
    bool minimal(int k) const {
        int a[256]{};
        for(int i=0;i<n;i++)add_path(a,row[i],k);
        const int v=1<<(k-1);
        for(int j=0;j<k;j++){
            if(cnt[j]!=cnt[k-1])continue;
            const int u=1<<j;
            for(int t=0;t<(cnt[k-1]*2==n?2:1);t++){
                if(u==v&&!t)continue;
                int b[256]{};
                for(int i=0;i<n;i++){
                    int x=row[i];
                    if(bool(x&v)!=bool(x&u))x^=v^u;
                    add_path(b,x^(t?u:0),k);
                }
                const int length=2<<k;
                if(lexicographical_compare(a,a+length,b,b+length))return false;
            }
        }
        return true;
    }
    void descend(int k,int low){
        ++nodes[k];
        if(k>=4&&!equations(k))return;
        if(k==7){complete();return;}
        int vis[7][2]{};
        for(int i=0;i<k;i++){
            for(int h=0;h<2;h++){
                balance[i][h]=vis[i][h]=(h?cnt[i]:n-cnt[i]);
                future[k][n][i][h]=0;
                for(int t=n-1;t>=0;t--)future[k][t][i][h]=future[k][t+1][i][h]+(((row[t]>>i)&1)==h);
            }
        }
        for(int v=low;v<=n/2;v++){
            cnt[k]=v;
            extend(k,0,0,v,vis);
        }
    }
    void run(){
        descend(0,6);
        for(int k=0;k<8;k++)cerr<<nodes[k]<<' ';
        cerr<<"distinct "<<distinct<<" transitions "<<transitions<<" remaining "<<remain<<endl;
    }
};
int main(int argc,char**argv){
    if(argc!=2) return 1;
    Binary a;
    a.n=atoi(argv[1]);
    if(a.n<12||a.n>15) return 1;
    a.run();
}
