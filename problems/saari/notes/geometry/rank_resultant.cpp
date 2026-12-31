// Exact values of the Sylvester determinant modulo small primes.
// C++17. Input consists of two integer coefficient tables, v by u.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
#include <stdexcept>
using namespace std;
using scalar=uint32_t;
using row=vector<scalar>;
using mat=vector<row>;
constexpr int grid=2048;
scalar modp;
void require(bool ok){if(!ok) throw runtime_error("check failed");}
scalar add(scalar a,scalar b){scalar c=a+b; return c>=modp?c-modp:c;}
scalar sub(scalar a,scalar b){return a>=b?a-b:a+modp-b;}
scalar mul(scalar a,scalar b){return uint64_t(a)*b%modp;}
scalar power(scalar a,scalar b){
    scalar v=1;
    while(b){if(b&1)v=mul(v,a);a=mul(a,a);b>>=1;}
    return v;
}
scalar inv(scalar a){require(a!=0);return power(a,modp-2);}
bool prime(scalar p){
    for(scalar k=2;k*k<=p;k++)if(p%k==0)return false;
    return true;
}
void transform(row& a,scalar root){
    int n=int(a.size());
    for(int i=1,j=0;i<n;i++){
        int b=n>>1;
        while(j&b){j^=b;b>>=1;}
        j^=b;if(i<j)swap(a[i],a[j]);
    }
    for(int len=2;len<=n;len*=2){
        scalar w=power(root,n/len);
        for(int j=0;j<n;j+=len){
            scalar s=1;
            for(int k=0;k<len/2;k++){
                scalar u=a[j+k],v=mul(a[j+k+len/2],s);
                a[j+k]=add(u,v);a[j+k+len/2]=sub(u,v);
                s=mul(s,w);
            }
        }
    }
}
scalar resultant(row& a,row& b){
    int n=int(a.size())-1,m=int(b.size())-1;
    scalar res=1;
    require(n>=m && a[n] && b[m]);
    row *p=&a,*q=&b;
    while(m>0){
        scalar c=(*q)[m],d=inv(c);
        for(int j=n;j>=m;j--){
            scalar v=mul((*p)[j],d);
            if(v)for(int i=0;i<m;i++)(*p)[i+j-m]=sub((*p)[i+j-m],mul(v,(*q)[i]));
        }
        int k=m-1;
        while(k>=0&&!(*p)[k])k--;
        if(k<0)return 0;
        if((n*m)&1)res=sub(0,res);
        res=mul(res,power(c,n-k));
        swap(p,q);n=m;m=k;
    }
    return mul(res,power((*q)[0],n));
}
using table=vector<vector<string>>;
table read_table(){
    int h,l;cin>>h>>l;require(cin.good() && h>0 && h<100 && l>0 && l<grid);
    table t(h,vector<string>(l));
    for(auto&r:t)for(auto&v:r){cin>>v;require(v.size()>0);}
    return t;
}
scalar fromint(const string& v){
    scalar x=0;
    for(size_t j=v[0]=='-';j<v.size();j++){
        require(v[j]>='0' && v[j]<='9');
        x=add(mul(x,10),v[j]-'0');
    }
    return v[0]=='-'?sub(0,x):x;
}
mat evaluate(const table& t,scalar w){
    mat h(t.size(),row(grid));
    for(size_t j=0;j<t.size();j++){
        for(size_t k=0;k<t[j].size();k++)h[j][k]=fromint(t[j][k]);
        transform(h[j],w);
    }
    return h;
}
int main(int argc,char**argv){
    int count=argc==2?stoi(argv[1]):205;
    auto G=read_table(),L=read_table();
    require(G.size()==17 && L.size()==50);
    for(scalar p=(scalar(1)<<29)+1;count>0&&p<(scalar(1)<<30);p+=grid){
        if(!prime(p))continue;
        modp=p;
        if(!fromint(G.back()[0]) || !fromint(L.back()[0]))continue;
        scalar r=2;
        while(power(r,(p-1)/2)==1)r++;
        scalar w=power(r,(p-1)/grid);
        require(power(w,grid/2)==p-1);
        mat g=evaluate(G,w),l=evaluate(L,w);
        row f(grid),a(L.size()),b(G.size());
        for(int k=0;k<grid;k++){
            for(size_t j=0;j<L.size();j++)a[j]=l[j][k];
            for(size_t j=0;j<G.size();j++)b[j]=g[j][k];
            f[k]=resultant(a,b);
        }
        scalar ig=inv(grid);
        transform(f,inv(w));
        cout<<p;
        for(int j=0;j<grid;j++){
            f[j]=mul(f[j],ig);
            if(j<=1702)cout<<' '<<f[j];
            else require(f[j]==0);
        }
        cout<<endl;
        count--;
    }
    require(count==0);
}
