// Further necessary tests for embedding the 60 forbidden graphs in
// the degree-three core of the within-basis graph.
#include <iostream>
namespace guard {
U asked=0,stripped=0,worked=0,hits=0;
struct Core {
    const State& s;
    M keep=0,te[32]{},degree[10]{},triangle[10]{},width[10]{};
    M X[10]{},Y[10]{},Z[10]{};
    int nv=0,ne=0,nt=0,nb=0;
#ifdef RANK
    int delta=0;
#endif
    explicit Core(const State& q):s(q){}
    bool cut(){
        M update=keep;
        M newset=s.base[s.b-1];
        while(update){
            M affected=0;
            EACH(v,update&keep){
                int i=first(v);
                M g=s.g[i]&keep;
                if(len(g)<3){keep^=bit(i);affected|=g;}
            }
            if(len(keep)<10||len(keep&newset)<2)return false;
            update=affected;
        }
        ++stripped;
        M whole=0;
        for(int j=0;j<s.b;++j){
            int touch=len(s.base[j]&keep);
            nb+=touch>1;
            if(touch==3)whole|=bit(j);
        }
        nt=len(whole);
        if(nt<3||nb<8)return false;
        nv=len(keep);
        EACH(v,keep){
           int i=first(v),e=len(s.g[i]&keep);
           M a=bit(i),tt=whole&s.inc[i];int k=len(tt);
           ne+=e;
           degree[min(9,e)]|=a;
           triangle[min(9,k)]|=a;
           width[min(9,e-k)]|=a;
           EACH(t,tt)te[i]|=s.base[first(t)]^a;
        }
        ne/=2;
#ifdef RANK
        // Cyclomatic number in the incidence graph. All rays remaining
        // have at least two incidences, and each base has two or three.
        delta=ne-nv-nt;
        M waiting=keep;
        while(waiting){
            M frontier=waiting&-waiting;
            ++delta;
            while(frontier){
                waiting^=frontier;
                M neighbours=0;
                EACH(k,frontier)neighbours|=s.g[first(k)];
                frontier=waiting&neighbours;
            }
        }
        if(delta<3)return false;
#endif
        for(auto* q:{degree,triangle,width})for(int i=8;i>=1;--i)q[i]|=q[i+1];
        EACH(v,keep){
           int i=first(v);M y=bit(i);
           X[min(9,len(s.g[i]&width[3]))]|=y;
           Y[min(9,len(s.g[i]&degree[4]))]|=y;
           Z[min(9,len(s.g[i]&triangle[2]))]|=y;
        }
        for(auto* q:{X,Y,Z})for(int i=8;i>=1;--i)q[i]|=q[i+1];
        return true;
    }
    bool match()const{
#define KS_LOOP(y,x) for(M y=(x);y;y&=y-1)
#include "query.inc"
#undef KS_LOOP
        return false;
    }
};
bool reject(const State& s){
    ++asked;
    if(s.b<8)return false;
#ifdef RANK
    if(2*s.b-s.n+1<3)return false;
#endif
    M high=0;
    for(int i=0;i<s.n;++i)if(len(s.inc[i])>=2)high|=bit(i);
    if(len(high)<10||len(high&s.base[s.b-1])<2)return false;
    Core root(s);root.keep=high;
    if(!root.cut())return false;
    ++worked;
    if(root.match()){++hits;return true;}
    return false;
}
void read(const char*){}
void report(){
    std::cerr<<"checked "<<asked<<" core "<<stripped<<" nontrivial "<<worked<<" pruned "<<hits<<std::endl;
}
}
