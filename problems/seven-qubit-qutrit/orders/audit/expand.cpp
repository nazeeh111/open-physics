// Enumerate orbit images at first use. This program never reads a
// discovery matrix. Its input is a token stream of certificate data.
#include <algorithm>
#include <array>
#include <stdexcept>
#include <cstdint>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using Wide = __int128;
using Word = array<int,6>;
using Index = array<int,3>;
constexpr long long radix=100000000;
void require(bool ok) {
    if (!ok) throw runtime_error("invalid expansion");
}
int bits(int v) {return __builtin_popcount((unsigned)v);}
int get() {int i; require(bool(cin>>i));return i;}
long long num() {long long i; require(bool(cin>>i));return i;}
string text() {string s; require(bool(cin>>s));return s;}
struct Integer {
    vector<Wide> d;
    Integer()=default;
    explicit Integer(string s) {
        require(!s.empty());
        bool neg=s[0]=='-';
        if(neg)s.erase(0,1);
        require(!s.empty() && s.size()<=400);
        while(!s.empty()) {
            auto i=s.size()>8?s.size()-8:0;
            d.push_back(stoll(s.substr(i))*(neg?-1:1));
            s.resize(i);
        }
    }
    void add(const Integer& v,Wide k) {
        if(d.size()<v.d.size())d.resize(v.d.size());
        for(unsigned i=0;i<v.d.size();i++) {
            Wide h;
            require(!__builtin_mul_overflow(k,v.d[i],&h));
            require(!__builtin_add_overflow(d[i],h,&d[i]));
        }
    }
    void reduce() {
        for(unsigned i=0;i<d.size();i++) {
            auto h=d[i]/radix;
            d[i]%=radix;
            if(h) {
                if(i+1==d.size())d.push_back(0);
                require(!__builtin_add_overflow(h,d[i+1],&d[i+1]));
            }
        }
        while(!d.empty()&&d.back()==0)d.pop_back();
    }
};
const Integer one("1");
struct Sum {
    int power,order,m,mask,k[4]={},charge[128];
    bool unrestrictedFlips;
    unordered_map<uint64_t,int> keyToClass;
    vector<Integer> values;
    vector<Word> base;
    Sum(int n,int p,int r,const string& labels)
        :power(n),order(p),m(r),mask((1<<m)-1),unrestrictedFlips(p==3) {
        require(n==2||n==3);
        require(p==3||p==4);
        for(char h:labels)k[h-'0']++;
        for(int i=0;i<128;i++)charge[i]=(bits(i&mask)+(p==4?2*bits(i>>m):0))%p;
    }
    uint64_t canonical(const Word& a) const {
        int t[7]={};
        for(int j=0;j<7;j++)
            for(int u=0;u<power;u++) {
                t[j]|=((a[u]>>j)&1)<<u;
                t[j]|=((a[u+3]>>j)&1)<<(u+3);
            }
        sort(t,t+m);sort(t+m,t+7);
        uint64_t code=0;
        for(int v:t)code=64*code+v;
        return code;
    }
    int orbit(const Word& a) {
        uint64_t h=canonical(a);
        auto hit=keyToClass.find(h);
        if(hit!=keyToClass.end())return hit->second;
        int id=values.size();
        values.emplace_back();base.push_back(a);
        Index u={0,1,2};
        do {
            Index v={0,1,2};
            do {
                bool match=true;
                for(int j=0;j<power;j++) {
                    int z=charge[a[u[j]]];
                    if(u[j]!=v[j]&&(k[z]!=1||z!=charge[a[v[j]]]))match=false;
                }
                if(!match)continue;
                for(int f=0;f<128;f++) {
                    if(unrestrictedFlips) { if(f&mask)continue; }
                    else if(power==2) { if(f)continue; }
                    else if((f&mask)!=0&&(f&mask)!=mask)continue;
                    else if(bits(f>>m)%2)continue;
                    Word w{};
                    for(int j=0;j<power;j++){
                        w[j]=a[u[j]]^f;w[j+3]=a[3+v[j]]^f;
                    }
                    for(int b=0;b<2;b++){
                        auto z=keyToClass.emplace(canonical(w),id);
                        require(z.first->second==id);
                        for(int j=0;j<power;j++)swap(w[j],w[j+3]);
                    }
                }
            }while(next_permutation(v.begin(),v.begin()+power));
        }while(next_permutation(u.begin(),u.begin()+power));
        return id;
    }
    void add(Word a,const Integer& c,Wide f=1) {
        if(!f)return;
        int par=0,carry=0;
        for(int i=0;i<power;i++){
            int x=a[i],y=a[i+3];
            require(x>=0&&x<128&&y>=0&&y<128);
            if(!k[charge[x]]||charge[x]!=charge[y])return;
            par^=x^y;
            for(int j=0;j<i;j++)carry^=(a[j]&x)^(a[j+3]&y);
        }
        // The two binary digits determine local sums of up to three bits.
        if(par||carry)return;
        int id=orbit(a);
        values[id].add(c,f);
    }
    void normalization(const Integer& D) {
        if(power==2){
            for(int i=0;i<128;i++)for(int j=0;j<128;j++)
                add({i,j,0,i,j,0},D);
        }else if(order==3)add({},D);
        else {
            vector<int> v;
            for(int i=0;i<128;i++)if(!charge[i])v.push_back(i);
            for(int i:v)for(int j:v)for(int l:v)add({i,j,l,i,j,l},D);
        }
    }
    void equation() {
        string op=text();
        Integer c(text());
        if(op=="hole"||op=="det"||op=="diag"){
            require(order==3&&power==3);
            Word a;for(int&x:a)x=get();
            if(op=="det"){
                for(int x:a)require(charge[x]==2);
                Index p={0,1,2};
                do{
                    Word w=a;int d=1;
                    for(int j=0;j<3;j++){
                        w[3+j]=a[3+p[j]];
                        for(int i=0;i<j;i++)if(p[i]>p[j])d=-d;
                    }
                    add(w,c,d);
                }while(next_permutation(p.begin(),p.end()));
            }else{
                int i=get();require(i>=0&&i<3&&charge[a[i]]==2);
                add(a,c);
                if(op=="hole")require((a[i]^a[i+3])==127);
                else{
                    require(a[i]==a[i+3]);
                    a[i]^=127;a[i+3]^=127;
                    add(a,c,-1);
                }
            }
            return;
        }
        int sites=get(),i=get(),j=get(),x=get(),z=get(),r=get(),s=get();
        require(sites>=0&&sites<128&&bits(sites)<=2);
        require(i>=0&&j>=0&&!((i|j)&~sites));
        if(op=="P"){
            require(power==3&&order==3&&sites==0);
            add({0,x,r,0,z,s},c,18);
        }
        for(int a=0;a<128;a++)if((a&sites)==i){
            int b=a^i^j;Word t={x,b,r,z,a,s};int q=charge[b];
            if(op=="K"){
                add({x,b,r,a,z,s},c,3);add(t,c,-1);
            }else if(op=="P"){if(!q)add(t,c,-1);}
            else if(op=="A"||op=="B"){
                require(power==3&&order==4);
                add(t,c,(q==(op=="A"?1:3))-(q==0));
            }else{
                int zc=stoi(op);require(zc>=0&&zc<order);
                add(t,c,3*(q==zc)-k[zc]);
            }
        }
    }
    void pairForm() {
        int t=get();Integer d(text());int n=get();
        vector<Index> J(n);
        for(auto& u:J)for(int& b:u)b=get();
        for(auto x:J)for(auto y:J){
            Wide b=Wide(x[2])*y[2];
            Word p={x[0],x[1],0,y[0],y[1],0};
            Word a={x[0],y[1],0,y[0],x[1],0};
            Word h={x[0],y[1],0,x[1],y[0],0};
            if(t==0)add(p,d,b);
            else if(t==1)add(a,d,b);
            else if(t==2)add(h,d,b);
            else{
                int r=charge[J[0][0]];
                require(t==3&&charge[x[0]]==r&&charge[x[1]]==r);
                add(a,d,k[r]*b);add(h,d,-b);
            }
        }
    }
    void tripleForm() {
        string t=text();Integer d(text());int n=get();
        vector<Index> J(n);vector<long long> f(n);
        for(int i=0;i<n;i++){
            for(int&v:J[i])v=get();
            f[i]=num();
        }
        for(int i=0;i<n;i++)for(int j=0;j<n;j++){
            auto x=J[i],y=J[j];Wide v=Wide(f[i])*f[j];
            Word a={x[0],x[1],x[2],y[0],y[1],y[2]};
            if(t=="o"){add(a,d,v);continue;}
            swap(a[2],a[5]);
            if(t=="t"){add(a,d,v);continue;}
            if(t=="r"){
                require(charge[x[0]]==2&&charge[x[2]]==2);
                Wide twice;
                require(!__builtin_add_overflow(v,v,&twice));
                add(a,d,twice);
            }else require(t=="v");
            swap(a[3],a[5]);
            add(a,d,t=="r"?-v:v);
        }
    }
    void fourthForm(){
        int t=get(),n=get(),r=get();
        require(t==0||t==1);
        vector<Index> J(n);
        for(auto&v:J)for(int&x:v)x=get();
        vector<Wide> H(n*n,0);
        for(int a=0;a<r;a++){
            vector<long long> q(n);
            for(auto&v:q)v=num();
            for(int i=0;i<n;i++)for(int j=0;j<n;j++)
                require(!__builtin_add_overflow(H[n*i+j],Wide(q[i])*q[j],&H[n*i+j]));
        }
        for(int i=0;i<n;i++)for(int j=0;j<n;j++){
            auto u=J[i],v=J[j];
            if(t)swap(u[2],v[2]);
            auto lessCharge=[&](int x,int y){return charge[x]<charge[y];};
            sort(u.begin(),u.end(),lessCharge);sort(v.begin(),v.end(),lessCharge);
            add({u[0],u[1],u[2],v[0],v[1],v[2]},one,H[n*i+j]);
        }
    }
    void write() {
        int lines=0;
        for(auto&v:values){v.reduce();lines+=!v.d.empty();}
        cout<<power<<" "<<order<<" "<<m<<" "<<values.size()<<" "<<lines<<"\n";
        for(unsigned i=0;i<values.size();i++)if(!values[i].d.empty()){
            for(int x:base[i])cout<<x<<" ";
            for(Wide y:values[i].d)cout<<(long long)y<<" ";
            cout<<"\n";
        }
        cout.flush();
    }
};
int main(){
    ios_base::sync_with_stdio(false);cin.tie(nullptr);
    int count=get();
    while(count--){
        int n=get(),p=get(),m=get();string labels=text();
        Sum S(n,p,m,labels);
        S.normalization(Integer(text()));
        int r=get();while(r--)S.equation();
        int h=get();while(h--){
            if(n==2)S.pairForm();
            else if(p==3)S.tripleForm();
            else S.fourthForm();
        }
        S.write();
    }
}
