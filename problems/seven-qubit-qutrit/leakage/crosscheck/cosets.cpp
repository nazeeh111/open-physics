// Alternate expansion of the robust two-generator tests, all arithmetic checked for overflow.
// Works directly in the cosets represented by physical Paulis and sums Gram matrices
// before rotating their diagonals and Fourier transforming them.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
#include <string>
using namespace std;
constexpr int N=1024,T=N*N;
using I=__int128_t;
using V=vector<I>;
I read128(){
    string s;cin>>s;assert(cin && !s.empty());I t=0;
    for (char c:s) {assert(c>='0'&&c<='9');t=10*t+c-'0';}
    return t;
}
string show(I n){if(n<0)return "-"+show(-n);if(!n)return "0";
    string s;while(n){s.push_back(char('0'+n%10));n/=10;}reverse(s.begin(),s.end());return s;}
int symp(int a,int b){return __builtin_parity(((a>>1)&b&0x1555)^((b>>1)&a&0x1555));}
int weight(int a){return __builtin_popcount((a|a>>1)&0x1555);}
int masks[N],signs[N],low[N];
int dsu[T];
int root(int i){int k=i;while(dsu[k]!=k)k=dsu[k];
    while(i!=k){int t=dsu[i];dsu[i]=k;i=t;}return k;}
void merge2(int a,int b){a=root(a);b=root(b);dsu[max(a,b)]=min(a,b);}
void build(int id){
    int caseData[6][5]={{0,1,2,2,2},{0,0,1,2,4},{0,1,1,1,4},{0,0,0,1,6},{1,0,1,1,4},{1,0,0,0,6}};
    int s1=0,s2=0,j=0;
    for(int t=0;t<5;t++)for(int r=0;r<caseData[id][t];r++,j+=2){
        if(t==1||t==3||t==4)s1|=3<<j;
        if(t==2||t==3)s2|=3<<j;
        if(t==4)s2|=1<<j;
    }
    assert(j==14&&symp(s1,s2)==0&&min({weight(s1),weight(s2),weight(s1^s2)})>=5);
    vector<int> h;
    for(int b=0;b<16384;b++){
        if(symp(s1,b)||symp(s2,b))continue;
        if(b>=(b^s1)||b>=(b^s2)||b>=(b^s1^s2))continue;
        low[h.size()]=min({weight(b),weight(b^s1),weight(b^s2),weight(b^s1^s2)})<=2;
        h.push_back(b);
    }
    assert(h.size()==N);
    for(int i=0;i<N;i++){
        for(int j=0;j<10;j++)masks[i]|=symp(h[i],h[1<<j])<<j;
        for(int j=0;j<N;j++){
            assert((h[i]^h[j])==h[i^j]);
            assert(symp(h[i],h[j])==__builtin_parity(masks[i]&j));
        }
    }
    int k;cin>>k;
    iota(dsu,dsu+T,0);
    for(int n=0;n<k;n++){
        int g[N]={0};
        for(int d=1;d<N;d*=2){
            cin>>g[d];assert(g[d]>=0&&g[d]<N);
            for(int b=1;b<d;b++)g[d+b]=g[b]^g[d];
        }
        int c[N]={0};
        for(int i=0;i<N;i++){
            assert(++c[g[i]]==1&&low[i]==low[g[i]]);
            for(int j=0;j<i;j++){
                assert(symp(h[i],h[j])==symp(h[g[i]],h[g[j]]));
                if(!symp(h[i],h[j]))merge2(N*i+j,N*g[i]+g[j]);
            }
            merge2(N*i+i,N*g[i]+g[i]);
        }
    }
    for(int i=0;i<N;i++)for(int j=0;j<N;j++)if(!symp(h[i],h[j])){
        merge2(i*N+j,j*N+i);merge2(i*N+j,i*N+(i^j));
    }
    signs[0]=1;
    for(int d=1;d<N;d*=2){
        cin>>signs[d];assert(abs(signs[d])==1);
        for(int b=1;b<d;b++)signs[d+b]=signs[b]*signs[d]*(symp(h[d],h[b])?-1:1);
    }
}
void transform(I *u){
    for(int span=N/2;span;span/=2)for(int i=0;i<N;i+=2*span)
        for(int j=0;j<span;j++){I a=u[i+j],b=u[i+span+j];u[i+j]=a+b;u[i+span+j]=a-b;}
}
void grams(V& A,V& B,V& C,V& H){
    int count;cin>>count;
    for(int z=0;z<count;z++){
        char mode;int n,l;cin>>mode>>n>>l;assert(n>0&&n<=N&&l>0);
        V& W=mode=='A'?A:mode=='B'?B:mode=='C'?C:H;
        int ids[N];for(auto &r:ids){cin>>r;assert(0<=r&&r<n);}
        vector<int64_t> v(n*l);for(auto &a:v)cin>>a;
        V g(n*n);
        for(int i=0;i<n;i++)for(int j=0;j<=i;j++){
            I acc=0;for(int k=0;k<l;k++)acc+=I(v[l*i+k])*v[l*j+k];
            g[i*n+j]=g[j*n+i]=acc;
        }
        for(int i=0;i<N;i++)for(int j=0;j<=i;j++)W[i*N+j]+=g[ids[i]*n+ids[j]];
    }
    for(V* W:{&A,&B,&C,&H})for(int i=0;i<N;i++)for(int j=0;j<i;j++)(*W)[j*N+i]=(*W)[i*N+j];
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    int id;cin>>id;assert(id==0||id==1||id==2||id==4);build(id);
    V A(T),B(T),C(T),H(T),R(T);grams(A,B,C,H);
    for(int p=0;p<T;p++)R[p]=1024*(B[p]-H[p]-3*C[p]);
    for(int i=0;i<N;i++){
        I a[N],b[N];
        for(int j=0;j<N;j++){
            int u=N*j+(i^j);a[j]=A[u];b[j]=8*C[u]+3*H[u];
        }
        transform(a);transform(b);
        for(int j=0;j<N;j++)R[i*N+j]+=32*(signs[i^j]*a[masks[j]]+b[masks[j]]);
    }
    // Direct C*F, F*C and F*C*F using two passes through each transformed row.
    for(int i=0;i<N;i++){
        transform(&C[N*i]);
        for(int j=0;j<N;j++){
            I z=32*C[i*N+masks[j]];R[i*N+j]+=z;R[j*N+i]+=z;
        }
    }
    for(int j=0;j<N;j++){
        I r[N];for(int i=0;i<N;i++)r[i]=C[i*N+masks[j]];
        transform(r);
        for(int i=0;i<N;i++)R[i*N+j]-=3*r[masks[i]];
    }
    I total=0;int d;cin>>d;
    for(int j=0;j<d;j++){int i;cin>>i;assert(i>=0&&i<N);R[i*N+i]+=1024*read128();}
    cin>>d;
    for(int j=0;j<d;j++){
        int i;cin>>i;assert(i>=0&&i<N&&low[i]);
        I w=read128();R[i*N+i]+=1024*w;total+=w;
        for(int u=0;u<N;u++)R[u*N+u]+=(__builtin_parity(u&masks[i])?96:-96)*w;
    }
    assert(cin&&total>0);
    for(int i=0;i<T;i++)if(root(i)!=i)R[root(i)]+=R[i];
    I rest=0;int width=0;
    for(int i=0;i<T;i++)if(root(i)==i&&!__builtin_parity((i%N)&masks[i/N])){
        cout<<show(R[i])<<'\n';width++;if(i)rest+=R[i]<0?-R[i]:R[i];
    }
    cerr<<"case "<<id<<" width "<<width<<" constant "<<show(R[0])<<" tail "<<show(rest)<<" weight "<<show(total)<<"\n";
    assert(-R[0]>rest);
}
