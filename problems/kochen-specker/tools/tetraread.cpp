#include <cstdint>
#include <iostream>
#include <array>
#include <vector>
#include <cassert>
#include <algorithm>
#include <numeric>
#include <set>
#include <string>
#ifdef NDEBUG
#error Use assertions
#endif
using namespace std;
using Set=uint64_t;
int index1(Set b){return __builtin_ctzll(b);}
int size1(Set b){return __builtin_popcountll(b);}
Set bit(int i){return 1ULL<<i;}
#define LOOP(v,r) for(Set v=(r);v;v&=v-1)
static long long tests[4][4];
struct Graph{
    Set e[33]{};
    bool join(int a,int b){
        if(e[a]&bit(b))return true;
        // The new edge would close a four-cycle iff a and b have
        // neighbours with an edge between them.
        LOOP(q,e[a])if(e[index1(q)]&e[b])return false;
        e[a]|=bit(b);e[b]|=bit(a);
        return true;
    }
    bool link(int block1,int block2,int shift,int code){
        if(!code)return true;
        for(int u=0;u<3;u++)for(int s=0;s<4;s++){
            int i=block1+4*u+s,j=block2+(block2==24?0:4*((u+shift)%3))+(s^(1+(code+u-1)%3));
            if(!join(i,j))return false;
        }
        return true;
    }
    bool plane(int block,int mask){
        for(int u=0;u<3;u++)for(int j=0;j<3;j++)if(mask&bit(j)){
            int i=(j+u)%3;
            for(int s=0;s<4;s++){
                int minus=(!s||s==i+1);
                if(!join(block+4*u+s,24+2*i+minus))return false;
            }
        }
        return true;
    }
    bool can(const vector<Set>& T,Set mark,Set out)const{
        Set best=0;
        int k=4;
        for(Set t:T)if(!(t&mark)){
            Set u=t&~out;
            if(!u)return false;
            if(size1(u)<k){k=size1(u);best=u;}
        }
        if(!best)return true;
        LOOP(q,best){int i=index1(q);if(can(T,mark|bit(i),out|e[i]))return true;}
        return false;
    }
    bool colour()const{
        vector<Set> T;
        for(int i=0;i<33;i++){
            LOOP(a,e[i]&~(bit(i+1)-1)){
                int j=index1(a);
                Set h=e[i]&e[j]&~(bit(j+1)-1);
                if(h)T.push_back(bit(i)|bit(j)|h);
            }
        }
        return can(T,0,0);
    }
};

// Check order feasibility by elimination in logarithmic coordinates.
// An inequality has form a.x >= 0, with a flag to require strictness.
using I=long long;
using V=array<I,5>;
using Constraint=pair<V,bool>;
static V difference(V a,V b){
    for(int i=0;i<5;i++)a[i]-=b[i];
    return a;
}
struct Orders {
    set<Constraint> rows;
    void compare(V a,V b,bool strict){rows.insert({difference(a,b),strict});}
    void greatest(array<V,3> x,array<V,3> y,int offset,int code){
        if(!code)return;
        for(int i=0;i<3;i++)for(int j=0;j<5;j++)x[i][j]+=y[(i+3-offset)%3][j];
        for(int i=0;i<3;i++)if(i!=code-1)compare(x[code-1],x[i],true);
    }
    void plane(array<V,3> x,V w,int mask){
        for(int i=0;i<3;i++)if(mask&bit(i)){
            V t=difference(x[(i+1)%3],x[(i+2)%3]);
            compare(t,w,false);compare(w,t,false);
        }
    }
    bool possible(){
        for(int r=4;r>=0;r--){
            vector<Constraint> positive,negative;
            set<Constraint> next;
            for(auto row:rows){
                auto n=row.first[r];
                if(n>0)positive.push_back(row);
                else if(n<0)negative.push_back(row);
                else next.insert(row);
            }
            for(const auto& a:positive)for(const auto& b:negative){
                V c{};I q=0;
                for(int j=0;j<r;j++){
                    c[j]=a.first[r]*b.first[j]-b.first[r]*a.first[j];
                    q=gcd(q,c[j]);
                }
                bool strict=a.second||b.second;
                if(!q){
                    if(strict)return false;
                }else{
                    for(auto& i:c)i/=q;
                    next.insert({c,strict});
                }
            }
            rows.swap(next);
        }
        return !rows.count({V{},true});
    }
    bool accept(int mode,int a,int b,int c,int d,int i,int j,int k,int s,int t){
        // Logs are measured from the first coordinate in each full orbit.
        array<V,3> X{},Y{};
        X[1][0]=1;X[2][1]=1;Y[1][2]=1;Y[2][3]=1;
        compare(X[1],X[0],false);compare(X[2],X[1],false);
        compare(Y[1],Y[0],false);compare(Y[2],Y[0],false);
        greatest(X,X,0,a);greatest(X,X,1,b);
        greatest(Y,Y,0,c);greatest(Y,Y,1,d);
        greatest(X,Y,0,i);greatest(X,Y,1,j);greatest(X,Y,2,k);
        if(!mode){
            greatest(X,{},0,s);greatest(Y,{},0,t);
        }else{
            V r{};r[4]=mode==1;
            plane(X,r,s);plane(Y,r,t);
        }
        return possible();
    }
};

using Triple=array<int,3>;
static set<Triple> orbit(Triple v){
    // The integer labels 1 and 2 stand for 1 and lambda.
    set<Triple> result;
    for(int i=0;i<3;i++){
        rotate(v.begin(),v.begin()+1,v.end());
        for(int s:{1,-1})for(int t:{1,-1}){
            Triple w={v[0],s*v[1],t*v[2]};
            if(w<Triple{})for(int& u:w)u=-u;
            result.insert(w);
        }
    }
    return result;
}
static bool edge(Triple u,Triple v,bool radical){
    int r=0,s=0;
    for(int i=0;i<3;i++){
        int x=u[i]*v[i];
        if(!x)continue;
        if(abs(x)==2)s+=x/2;
        else if(abs(x)==1)r+=x;
        else r+=(radical?x/2:x);
    }
    return radical?(!r&&!s):r+2*s==0;
}
static void repeated(){
    int tests=0,ks=0;
    for(int power:{-2,1,2}){
        Triple full=power<0?Triple{2,2,1}:Triple{1,1,2};
        Triple t={0,full[1],full[2]},u={0,full[2],full[1]};
        vector<Triple> side={{1,0,0},{1,1,1},{0,1,1},t,u};
        for(int mask=0;mask<32;mask++){
            auto points=orbit(full);
            for(int i=0;i<5;++i)if(mask&bit(i)){
                auto add=orbit(side[i]);points.insert(add.begin(),add.end());
            }
            if(points.size()>33)continue;
            ++tests;
            vector<Triple> p(points.begin(),points.end());
            Graph g;int ne=0;
            for(int i=0;i<int(p.size());i++)for(int j=0;j<i;j++){
                if(!edge(p[i],p[j],power==1))continue;
                assert(g.join(i,j));ne++;
            }
            if(!g.colour()){
                assert(power==1&&mask==29&&p.size()==33&&ne==72);
                ++ks;
                for(int i=0;i<33;i++){
                    Graph q=g;
                    q.e[i]=0;
                    for(auto& z:q.e)z&=~bit(i);
                    assert(q.colour());
                }
            }
        }
    }
    assert(tests==90&&ks==1);
    cout<<"All 90 repeated cases, only Peres at 33. All deletions colourable."<<endl;
}
// Independent integer interval test of the handful of algebraic cases.
static void last_test(string code){
    auto digit=[&](int i){return code[i]-'0';};
    int s=digit(7),t=digit(8);
    if(code.substr(0,4)=="3323"){
        assert(s==t&&(s==2||s==4)); // opposite sides of twice the minimum
        return;
    }
    bool first=digit(0)!=0;
    int m=first?s:t;
    assert(m==3||m==5);
    // r^4 + r^2 = 1. All fourth-degree product bounds use scale 1000^4.
    auto power=[](I x,int k){
        I p=1;for(int i=0;i<4;i++)p*=i<k?x:1000;
        return p;
    };
    const I low=786,high=787,D=power(1000,0);
    assert(power(low,4)+power(low,2)<D&&power(high,4)+power(high,2)>D);
    if(s&&t){
        assert(m==5&&(first?t:s)==4);
        assert(code.substr(4,3)==(first?"010":"003"));
        assert(power(low,3)>(1000-low)*(D+power(high,2))/1000);
        return;
    }
    int val[3]={2,1,0};
    if(m==3)swap(val[1],val[2]);
    int row[2][3]{},k=0;
    for(int offset=0;offset<3;++offset)if(int h=digit(4+offset)){
        assert(k<2);
        for(int j=0;j<3;++j){
            // Index by the unknown magnitudes, independent of the
            // ordering of the coefficients in the original dot products.
            int z=(j+(first?offset:3-offset))%3;
            int pos=first?z:j;
            row[k][j]=(pos+1==h?1:-1)*(1+val[z]);
        }
        ++k;
    }
    assert(k==2);
    auto product=[&](int i,int j,bool upper){
        int a=row[0][i],b=row[1][j],d=abs(a)+abs(b)-2;
        return a*b>0?power(upper?high:low,d):-power(upper?low:high,d);
    };
    I lo[3],hi[3];
    for(int i=0;i<3;i++){
        int j=(i+1)%3,l=(i+2)%3;
        lo[i]=product(j,l,false)-product(l,j,true);
        hi[i]=product(j,l,true)-product(l,j,false);
        assert(lo[i]<=hi[i]);
        if(hi[i]<0){I a=-hi[i];hi[i]=-lo[i];lo[i]=a;}
        assert(lo[i]>0);
    }
    assert(lo[0]>min(hi[1],hi[2]));
}
int main(){
    repeated();
    set<string> unresolved;

    // Mode 0 adds the body diagonals, 1 adds a plane orbit of slope
    // other than one and all axes, 3 adds slope one and all axes.
    for(int a=0;a<=3;a++)for(int b=0;b<=3;b++)
    for(int c=0;c<=3;c++)for(int d=0;d<=3;d++)
    for(int i=0;i<=3;i++)for(int j=0;j<=3;j++)for(int k=0;k<=3;k++){
        Graph h;
        if(!h.link(0,0,0,a)||!h.link(0,0,1,b)||!h.link(12,12,0,c)||!h.link(12,12,1,d))continue;
        if(!h.link(0,12,0,i)||!h.link(0,12,1,j)||!h.link(0,12,2,k))continue;
        ++tests[0][3];
        for(int mode:{0,1,3})for(int s=0;s<(mode?7:4);s++)for(int t=0;t<(mode?7:4);t++){
            // omit all-three and use 0..6 as bit masks
            if(mode>=2&&(size1(s)>1||size1(t)>1))continue;
            ++tests[mode][0];
            Graph g=h;
            if(!mode){
                if(!g.link(0,24,0,s)||!g.link(12,24,0,t))continue;
            }else{
                if(!g.plane(0,s)||!g.plane(12,t))continue;
                bool ok=true;
                if(mode>=2)for(int q=0;q<3;q++)ok&=g.join(24+2*q,25+2*q);
                if(mode>0)for(int q=0;q<3;q++){
                   ok&=g.join(30+q,30+(q+1)%3);
                   ok&=g.join(30+q,24+2*q);ok&=g.join(30+q,25+2*q);
                }
                if(!ok)continue;
            }
            ++tests[mode][1];
            if(!g.colour()){
                ++tests[mode][2];
                Orders trial;
                if(trial.accept(mode,a,b,c,d,i,j,k,s,t)){
                    assert(mode==1);
                    string w;
                    for(int v:{a,b,c,d,i,j,k,s,t})w+=char('0'+v);
                    unresolved.insert(w);
                }
            }
        }
    }
    for(int m:{0,1,3})cout<<"Mode "<<m<<" square-free "<<tests[m][1]
                           <<" no marking "<<tests[m][2]<<endl;
    assert(tests[0][3]==2851);
    assert(tests[0][2]==324&&tests[1][2]==1026&&tests[3][2]==270);
    const set<string> expected={"032003103","032020103","033000345","033001205","033031005","300301054","300303350","300330350","332300122","332300344"};
    assert(unresolved==expected);
    for(const string& w:unresolved)last_test(w);
    cout<<"Ten final words excluded, including the extra axis constraints."<<endl;
}
