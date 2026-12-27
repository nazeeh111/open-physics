// Read the proposed tree without using any code from the witness finder.
#include "readback-costs.hpp"
#include <fstream>
#include <sstream>
#include <iostream>
#include <map>
#include <string>

namespace readback {
struct Stream {
    std::istringstream in;
    explicit Stream(const std::string& s):in(s){}
    Z number(){
        Z x;
        require(bool(in>>x) && x>=-cap,"integer field");
        return x;
    }
    int order(){
        Z m=number();
        require(0<=m && m<=6000,"length");
        return int(m);
    }
    char letter(){
        std::string h;
        require(bool(in>>h) && h.size()==1,"opcode");
        return h[0];
    }
    bool exhausted(){std::string s;return !(in>>s);}
};
struct Strip {
    Z l,r,x,y;
    int n;
    Z a,b,c,d;
    explicit Strip(Stream& s) :
        l(s.number()),r(s.number()),x(s.number()),y(s.number()),n(s.order()),
        a(s.number()),b(s.number()),c(s.number()),d(s.number()) {}
    bool fits(I i) const {
        if(l<0 || x<0 || y<0 || (i*i).a<l || r<(i*i).b) return false;
        I t=I::point(y);
        auto p=terms(I::point(x),t,n);
        for(Z m : {l,r}){
            I q=I::point(m);
            auto k=terms(q,t,n);
            if(!(p.w+(q-I::point(x))*p.slope-(I::point(a)+I::point(b)*q)).positive())return false;
            if(!((I::point(c)+I::point(d)*q)-t*(k.w-k.k)).positive())return false;
        }
        return true;
    }
    bool pass(I i,J u,const Frame& f,Stream& stream) const {
        if(!fits(i))return false;
        char mode=stream.letter();
        J w=sq(u),low=J::point(a)+J::point(b)*w;
        J B=f.rhs(u);
        if(mode=='Z')return f.forced && !c && !d && low.positive() && B.positive() &&
            (f.h*low*B-sq(f.head(u))).positive();
        J v=f.t*B-f.h*w*(J::point(c)+J::point(d)*w);
        if(mode=='C')return f.forced && low.positive() && v.positive() &&
            (f.h*low*v-sq(f.z*f.head(u))).positive();
        J A=f.h*w*low,T=f.z*f.target(u);
        if(mode=='S'){
            Z k=stream.number();
            J m=J::point(k);
            J z=v-m*(one-w);
            return k>=0 && (A+m).positive() && z.positive() && ((A+m)*z-sq(T)).positive();
        }
        if(!A.positive())return false;
        switch(mode){
            case 'H':return v.positive() && (sq(v)-sq(two)*sq(T)*(one-w)).positive();
            case 'K':return (v-two*T).positive() && (v+two*T).positive();
            case 'R':return (T-A).positive() && (v+A-two*T).positive();
            case 'L':return (one-one-(T+A)).positive() && (v+A+two*T).positive();
            default:throw std::runtime_error("strip method");
        }
    }
};
struct Tree {
    const Data& data;
    const bool rev,tight;
    std::ifstream file;
    size_t leaves=0,nodes=0;
    using Key=std::array<Z,5>;
    std::map<Key,Frame> tables;
    Tree(const Data& d,bool r,bool t,const std::string& path):
        data(d),rev(r),tight(t),file(path) {
        require(bool(file),"missing tree");
        require(data.coeff.size()!=24 || rev,"invalid direction");
    }
    bool leaf(Stream& h,I a,I b,I x) {
        ++leaves;
        int n=h.order();
        require(n>0,"empty contact series");
        Key key{{a.a,a.b,b.a,b.b,n}};
        auto it=tables.try_emplace(key,data,rev,a,b,n,tight);
        Frame v=it.first->second;
        auto op=h.letter();
        if(op=='P'){
            v.amplify(h.number());
            op=h.letter();
        }
        if(v.h.range().a<=0)return false;
        J u=J::var(x,3);
        if(op=='E')return v.rim(x,u);
        if(op=='A')return v.elementary(u);
        if(op=='F'){
            Strip strip(h);
            return strip.pass(x,u,v,h);
        }
        require(op=='G' || op=='M' || op=='N',"unknown test");
        Z radius=h.number();
        int k=h.order(),p=op=='M'?h.order():0;
        Z m=op=='N'?0:h.number();
        return v.around(op,u,radius,k,p,m);
    }
    void walk(int depth,I a,I b,I x) {
        std::string line;
        require(depth<80 && bool(std::getline(file,line)),"truncated subdivision");
        ++nodes;
        Stream h(line);
        auto k=h.letter();
        if(k=='p'){
            require(leaf(h,a,b,x),"test rejected");
            require(h.exhausted(),"extra field");
            return;
        }
        require((k=='x'||k=='z'||k=='u') && h.exhausted(),"invalid cut");
        for(bool second : {false,true})
            walk(depth+1,k=='x'?a.half(second):a,k=='z'?b.half(second):b,k=='u'?x.half(second):x);
    }
    void test(){
        walk(0,I(0,unit),I(0,unit),I(-unit,unit));
        std::string extra;
        require(!std::getline(file,extra) && file.eof(),"trailing material");
        require(nodes+1==2*leaves,"node count");
    }
};
}
int main(int argc,char** argv){
    using namespace readback;
    try{
        require(argc==3,"arguments: coefficient stream and jobs");
        std::ifstream inputs(argv[1]),jobs(argv[2]);
        require(bool(inputs)&&bool(jobs),"input files");
        std::map<std::string,Data> all;
        std::string label;
        while(inputs>>label){
            auto item=all.try_emplace(label);
            require(item.second,"duplicate input");
            item.first->second.load(inputs);
        }
        require(inputs.eof() && all.size()==1753,"input count");
        int direction,tighter;
        std::string path;
        int checked=0,rejected=0;
        while(jobs>>label>>direction>>tighter>>path){
            require((direction==0 || direction==1) && (tighter==0 || tighter==1),"flag");
            Tree tree(all.at(label),direction==1,tighter==1,path);
            std::cout<<label<<" "<<direction<<" ";
            try{
                tree.test();
                std::cout<<"OK "<<tree.leaves<<" "<<tree.tables.size()<<std::endl;
                ++checked;
            }catch(const std::exception& e){
                std::cout<<"NO "<<tree.leaves<<" "<<tree.nodes<<" "<<e.what()<<std::endl;
                ++rejected;
            }
        }
        require(jobs.eof() && checked+rejected>0,"job stream");
        return rejected?1:0;
    }catch(const std::exception& e){
        std::cerr<<e.what()<<std::endl;
        return 2;
    }
}
