// Replay ordered projection cases. Generate the actual graphs from the
// verified parameter lists. Recompute a complete sign system only at a
// rejection leaf. No connection to the edge search or its parity matrix.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <zlib.h>
#ifdef NDEBUG
#error Assertions required
#endif
using namespace std;
using M=uint32_t;using U=uint64_t;
M b(int i){return M(1)<<i;}
int first(M x){assert(x);return __builtin_ctz(x);}
int sizeOf(M x){return __builtin_popcount(x);}
#define EACH(x,z) for(M x=(z);x;x&=x-1)
U indexCase=0,words=0,dead=0,branches=0,extra=0,active=0;
int offset,stride;
struct Stream{
    gzFile in;
    unsigned char q[65536];int read=0,available=0;
    M take(){
        if(read==available){
            available=gzread(in,q,sizeof q);assert(available>0&&available%4==0);read=0;
        }
        const auto p=q+read;read+=4;++words;
        return M(p[0])|M(p[1])<<8|M(p[2])<<16|M(p[3])<<24;
    }
    void finish(){assert(available==read&&gzgetc(in)==-1&&gzeof(in)&&gzclose(in)==Z_OK);}
} trace;
struct Form{
    U x[4]{};
    void flip(int j){assert(j>=0&&j<256);x[j/64]^=U(1)<<(j%64);}
    void term(int code){if(code&1)flip(0);if(code>=2)flip(code/2);}
};
struct Signs{
    bool set[256]{};
    Form pivot[256];
    bool impose(int a,int c,int d=0,int e=0){
        Form f;f.term(a);f.term(c);f.term(d);f.term(e);
        for(int i=0;i<4;++i){
            while(U u=f.x[i]&(i?~U(0):~U(1))){
                int j=64*i+__builtin_ctzll(u);
                if(!set[j]){set[j]=true;pivot[j]=f;return true;}
                for(int v=0;v<4;++v)f.x[v]^=pivot[j].x[v];
            }
        }
        return !(f.x[0]&1);
    }
};
struct TriplePlan{
    int ratio[15],labels[15];
};
struct Axis{
    int count;
    vector<pair<int,int>> mates;
};
struct Scheme{
    int n;vector<int> spoke;Axis line[2];
};
struct State{
    M excluded[30]{};
};
struct Proof{
    int n=0,t=0;
    M B[30],g[30]{},sky=0;
    int position[30],known[30][30],fan[30][30]{};
    M angular[30]{};
    int make(int a,bool above){
        assert(n<30);position[n]=a%400;
        if(above)sky|=b(n);
        return n++;
    }
    void join(int x,int y){
        assert(x!=y);g[x]|=b(y);g[y]|=b(x);
    }
    void triangle(int x,int y,int z){
        assert(t<30);B[t++]=b(x)|b(y)|b(z);
        join(x,y);join(z,x);join(y,z);
    }
    void pairAt(int center,int angle){
        int first=make(angle,true);
        int second=make(angle+200,true);
        triangle(center,first,second);
    }
    void init(const TriplePlan& w,int common,int twice,const Scheme& h,const vector<int>& which){
        int slot[15];
        make(0,false);make(0,false);make(100,false);
        triangle(0,1,2);
        for(int k=0;k<15;++k){
            if(k==4&&twice){slot[k]=slot[0];continue;}
            slot[k]=make(w.ratio[k],true);
            if(k<common)join(slot[k],(position[slot[k]]%200==0?2:1));
        }
        for(int j=0;j<5;++j){
            const int *p=w.labels+3*j;
            triangle(slot[p[0]],slot[p[1]],slot[p[2]]);
        }
        for(int i=0;i<2;++i){
            const auto& line=h.line[i];
            for(auto [p,q]:line.mates){
                int r=q<0?make(w.ratio[p]+200,true):slot[q];
                triangle(2-i,slot[p],r);
            }
            for(int j=0;j<line.count;++j)pairAt(2-i,100*i);
        }
        for(size_t i=0;i<which.size();++i){
            int x=which[i],a=w.ratio[x],pole=make(a+100,false);
            join(pole,0);join(pole,slot[x]);
            for(int j=0;j<h.spoke[i];++j)pairAt(pole,a);
        }
        assert(n==h.n);
    }
    // Directions are angular placeholders. Quarter-turn comparisons alone
    // are meaningful. Code 0 means positive and 1 means negative.
    bool initial(){
        int col=0,tri=0;
        for(int i=0;i<n;++i){
            for(int j=0;j<i;++j){
                M common=g[i]&g[j];
                if(sizeOf(common)>1)return false;
                if((g[i]&b(j))&&common)++tri;
                int sep=abs(position[i]-position[j]);
                sep=min(sep,400-sep);
                bool high=(sky&b(i))&&(sky&b(j));
                int value=-1;
                if(!j)value=(sky&b(i))?0:-1;
                else if(sep<100||(high&&sep==100))value=0;
                else if(!high&&sep>100)value=1;
                if((g[i]&b(j))&&value>=0)return false;
                known[i][j]=known[j][i]=value;
                if(high&&sep>100&&sep<200)angular[i]|=b(j),angular[j]|=b(i);
                if(common&&!(common&sky)){
                    assert(++col<256);
                    fan[j][i]=2*col;fan[i][j]=2*col+1;
                }
            }
        }
        for(int i=0;i<t;++i)for(int j=0;j<i;++j)assert(B[i]!=B[j]);
        return tri==3*t;
    }
    int det(int x,int y,int z)const{
        if(!(sky&b(y))){assert(fan[x][z]>=2);return fan[x][z];}
        assert(x&&z);
        int turn=(400+position[x]-position[z])%400;
        if(turn%200==0)return -1;
        return turn>200;
    }
    bool consistent()const{
        Signs eq;
        for(int i=0;i<t;++i){
            M r=B[i];int x=first(r);r&=r-1;int y=first(r),z=first(r&(r-1));
            int d=det(x,y,z),e=det(y,z,x),h=det(z,x,y);
            if(d<0||e<0||h<0||!eq.impose(d,e)||!eq.impose(e,h))return false;
        }
        for(int x=0;x<n;++x){
            int a[30];int c[30]{};
            for(int j=0;j<x;++j)a[j]=known[x][j];
            EACH(left,g[x]){
                int y=first(left);
                EACH(mid,g[y]^b(x)){
                    int z=first(mid);
                    int d=det(x,y,z);
                    if(d<0)return false;
                    EACH(last,(g[z]^b(y))&(b(x)-1)){
                        int v=first(last);
                        int e=det(y,z,v);if(e<0)return false;
                        if(a[v]<0){a[v]=d;c[v]=e;}
                        else if(!eq.impose(a[v],c[v],d,e))return false;
                    }
                }
            }
        }
        return true;
    }
    void read(State st,M word){
        if(!word){assert(!consistent());++dead;return;}
        if(word==0xfffffffeu){
            cout<<"R "<<indexCase<<' '<<n<<' '<<t;
            for(int i=0;i<n;++i)cout<<' '<<g[i];
            cout<<'\n';++extra;return;
        }
        assert(word<b(n)&&!(word&1));
        for(int i=0;i<t;++i)assert(sizeOf(B[i]&word)==1);
        EACH(q,word)assert(!(word&g[first(q)]));
        ++branches;
        EACH(r,word){
            int i=first(r);M reach=b(i);
            for(int radius=0;radius<3;++radius){
                M before=reach;
                EACH(f,before)reach|=g[first(f)];
            }
            EACH(tgt,(r&(r-1))&angular[i]&~(reach|st.excluded[i])){
                int j=first(tgt);
                join(i,j);read(st,trace.take());g[i]^=b(j);g[j]^=b(i);
                st.excluded[i]|=b(j);st.excluded[j]|=b(i);
            }
        }
    }
    void run(){
        ++active;
        M u=trace.take();bool ok=initial();
        if(u==0xffffffffu){assert(!ok||!consistent());++dead;return;}
        assert(ok);read(State{},u);
    }
};
struct Families{
    int seam,duplicate;
    vector<TriplePlan> layouts;vector<Scheme> plans;
    bool parse(){
        int a,b;
        if(!(cin>>seam>>duplicate>>a>>b))return false;
        assert(a>=1&&b>=0&&0<=seam&&seam<=5);
        layouts.resize(a);plans.clear();plans.resize(b);
        for(auto& layout:layouts){
            for(int& i:layout.ratio)assert(cin>>i&&0<=i&&i<400);
            for(int& i:layout.labels)assert(cin>>i&&0<=i&&i<15);
        }
        for(auto& plan:plans){
            int k;assert(cin>>plan.n>>k&&29<=plan.n&&plan.n<=30&&0<=k&&k<=4);
            plan.spoke.resize(k);
            for(int& r:plan.spoke)assert(cin>>r&&1<=r&&r<=6);
            for(auto& axis:plan.line){
                int j;assert(cin>>axis.count>>j&&axis.count>=0&&axis.count<=6&&j>=0&&j<=3);
                axis.mates.resize(j);
                for(auto& m:axis.mates)assert(cin>>m.first>>m.second&&0<=m.first&&m.first<5&&-1<=m.second&&m.second<5);
            }
        }
        return true;
    }
    void assign(const TriplePlan& w,const Scheme& h,vector<int>& labels){
        size_t k=labels.size();
        if(k==h.spoke.size()){
            ++indexCase;
            if(int((indexCase-1)%stride)==offset){
                Proof p;p.init(w,seam,duplicate,h,labels);p.run();
            }
            return;
        }
        for(int slot=seam;slot<15;++slot){
            if(find(labels.begin(),labels.end(),slot)!=labels.end())continue;
            if(k&&h.spoke[k]==h.spoke[k-1]&&labels.back()>slot)continue;
            labels.push_back(slot);assign(w,h,labels);labels.pop_back();
        }
    }
    void run(){
        vector<int> labels;
        for(auto& plan:plans)for(auto& layout:layouts)assign(layout,plan,labels);
        cerr<<"Checked "<<seam<<' '<<duplicate<<" cumulative "<<indexCase<<" words "<<words<<" graphs "<<extra<<endl;
    }
};
int main(int argc,char**argv){
    assert(argc==4);
    offset=atoi(argv[1]);stride=atoi(argv[2]);
    assert(0<=offset&&offset<stride);
    trace.in=gzopen(argv[3],"rb");assert(trace.in);
    Families f;while(f.parse())f.run();
    assert(cin.eof());trace.finish();cout.flush();assert(cout);
    assert(words==branches+dead+extra);
    cerr<<"END "<<indexCase<<" roots "<<active<<" checked "<<words<<" words "<<branches<<" markings "<<dead<<" conflicts "<<extra<<" graphs"<<endl;
    return 0;
}
