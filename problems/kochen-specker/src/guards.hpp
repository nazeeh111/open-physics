// Select only the 60 obstructions used while placing bases. This matcher
// sees no handed-down list of target vertex permutations.
#include <fstream>
#include <string>
#include <iostream>
namespace guard {
U asked=0,stripped=0,worked=0,hits=0,queries=0,tests=0;
struct Step{
    int degree,triangles,layers;
    int one=-1,two=-1;
    M rest=0;
    bool tri=false;
};
struct Pattern{
    int n,e=0,t=0,n3=0,n5=0;
    Step steps[16]{};
    M a[16]{},tg[16]{};
    int freq[16]{};
    int lower(int i,M left)const{
        if(!left)return 0;
        int j=first(left);M r=left^bit(j);
        int c=1+lower(i,r);
        EACH(y,r){
           int k=first(y);
           bool can=true;
           EACH(u,a[j])if(a[first(u)]&a[k]){can=false;break;}
           if(can)c=min(c,1+lower(i,r^bit(k)));
        }
        return c;
    }
    explicit Pattern(string g):n(g[0]-63){
        int b=0;assert(n>=10&&n<=15);
        for(int j=0;j<n;++j)for(int i=0;i<j;++i,++b)
            if((g[1+b/6]-63)&(32>>(b%6))){a[i]|=bit(j);a[j]|=bit(i);++e;}
        for(int i=0;i<n;++i){
            assert(len(a[i])>=3);
            EACH(u,a[i])if(a[i]&a[first(u)])tg[i]|=u&-u;
            t+=len(tg[i])/2;
            freq[i]=len(tg[i])/2+lower(i,a[i]^tg[i]);
            n3+=freq[i]>=3;n5+=len(a[i])>=5;
        }
        t/=3;
        M left=bit(n)-1;int order[16]{};
        for(int k=0;k<n;++k){
           int best=-1,x=-1;
           EACH(y,left){
               int i=first(y);
               int v=10000*len(a[i]&~left)+160*len(tg[i]&~left)+35*(freq[i]-2)+15*len(a[i])+6*len(tg[i]);
               EACH(u,a[i]&left)v+=7*len(a[first(u)]&~left);
               if(v>best){best=v;x=i;}
           }
           auto& s=steps[k];s.degree=len(a[x]);s.triangles=len(tg[x])/2;s.layers=freq[x];
           for(int i=0;i<k;++i)if(tg[x]&bit(order[i])){s.one=i;s.tri=true;break;}
           for(int i=k-1;i>=0;--i)if(i!=s.one&&(a[x]&bit(order[i]))){
               if(s.one<0)s.one=i;
               else if(s.two<0)s.two=i;
               else s.rest|=bit(i);
           }
           assert(!k||s.one>=0);
           order[k]=x;left^=bit(x);
        }
    }
};
vector<Pattern> P;
void read(const char *filename){
    ifstream f(filename);assert(f);
    string g;
    while(f>>g)P.emplace_back(g);
    assert(f.eof()&&!f.bad()&&P.size()==60);
}
struct Core{
    const State& s;
    M keep=0,triEdges[32]{},degrees[16]{},triangles[16]{},counts[16]{},dom[16]{};
    int im[16]{},nv,ne=0,nt=0;
    explicit Core(const State& q):s(q){}
    bool cut(){
        // Each library pattern is connected, with minimum degree three.
        // A new pattern has to use an edge of the new triple.
        for(int i=0;i<s.n;++i)if(s.inc[i]&(s.inc[i]-1))keep|=bit(i);
        M update=keep;
        M newset=s.base[s.b-1];
        while(update){
          M z=0;
          EACH(v,update&keep){
             int i=first(v);
             M nb=s.g[i]&keep;
             if(len(nb)<3){
                keep^=bit(i);z|=nb;
             }
          }
          if(len(keep)<10||len(keep&newset)<2)return false;
          update=z;
        }
        ++stripped;
        M whole=0;
        for(int j=0;j<s.b;++j)if(!(s.base[j]&~keep))whole|=bit(j);
        nt=len(whole);
        if(nt<3)return false;
        nv=len(keep);
        EACH(v,keep){
            int i=first(v);M b=bit(i);
            int deg=len(s.g[i]&keep);ne+=deg;
            degrees[min(8,deg)]|=b;
            counts[min(8,len(s.inc[i]))]|=b;
            M ct=s.inc[i]&whole;
            triangles[min(8,len(ct))]|=b;
            EACH(j,ct)triEdges[i]|=s.base[first(j)]^b;
        }
        for(int i=7;i>=0;--i){
            degrees[i]|=degrees[i+1];triangles[i]|=triangles[i+1];counts[i]|=counts[i+1];
        }
        ne/=2;
        return true;
    }
    bool go(int r,M used,const Pattern& p){
        auto& q=p.steps[r];
        M x=dom[r]&~used;
        if(r)x&=q.tri?triEdges[im[q.one]]:s.g[im[q.one]];
        if(q.two>=0){
            x&=s.g[im[q.two]];
            EACH(j,q.rest)x&=s.g[im[first(j)]];
        }
        if(r+1==p.n)return x;
        EACH(j,x){
            im[r]=first(j);
            if(go(r+1,used|(j&-j),p))return true;
        }
        return false;
    }
    bool test(){
        ++asked;
        if(s.b<8||!cut())return false;
        ++worked;
        int high=len(counts[3]),five=len(degrees[5]);
        for(auto& p:P){
            if(p.n>nv||p.e>ne||p.t>nt||p.n3>high||p.n5>five)continue;
            ++queries;
            bool possible=true;
            for(int j=0;j<p.n;++j){
                auto& q=p.steps[j];
                dom[j]=degrees[q.degree]&triangles[q.triangles]&counts[q.layers];
                if(!dom[j]){possible=false;break;}
            }
            if(possible){
                ++tests;
                if(go(0,0,p)){++hits;return true;}
            }
        }
        return false;
    }
};
bool reject(const State& s){return Core(s).test();}
void report(){
    cerr<<"checked "<<asked<<" core "<<stripped<<" nontrivial "<<worked<<" queries "<<queries<<" tests "<<tests<<" pruned "<<hits<<endl;
}
}
