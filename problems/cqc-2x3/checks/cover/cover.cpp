// Check one complete group on standard input. The Python driver supplies the
// same integer coefficients it checked against the Gram witnesses.
#include "matrices.hpp"
namespace box {
using namespace certificates;

Z read_integer(){
    Z a=0;
    must(bool(cin>>a),"short or noninteger input");
    return a;
}
Data atoms(char kind){
    Z n=read_integer();
    must(n>=1&&n<1000,"list size");
    Data v;
    for(int j=0;j<n;j++){
        Atom a;
        must(bool(cin>>a.tag)&&a.tag[0]==kind,"atom name");
        if(kind=='B'){
            a.x.d=read_integer();a.z.d=read_integer();
            a.x.s=a.z.s=read_integer();
            must(a.x.d>=0&&a.x.d<mesh&&a.z.d>=0&&a.z.d<mesh&&
                 a.x.s>=0&&a.x.s<mesh,"spectral bounds");
        }else{
            a.endpoint=read_integer();
            must(a.endpoint>=0&&a.endpoint<mesh,"spectral endpoint");
        }
        Z d=read_integer();
        must(d>0,"atom denominator");
        for(int k=0;k<(kind=='B'?29:23);k++)a.coefficients[k]=rat(read_integer(),d);
        v.push_back(a);
    }
    return v;
}
struct Grid{
    char kind;
    const Data& tab;
    R x0,z0,lx,lz;
    Z ll,hh,bl,bh;
    array<vector<R>,4> g;
    int leaves=0,mx=0,count=0;
    static constexpr int depth=9;
    string tag;

    Grid(char k,const Data& a):kind(k),tab(a){
        must(bool(cin>>tag),"tag");
        ll=read_integer();hh=read_integer();bl=read_integer();bh=read_integer();
        must(ll>=0&&hh>ll&&hh<mesh&&bl>0&&bh>bl&&bh<mesh,"rectangle");
        must(kind!='B'||ll>0,"bounded test at the axis");
        must(W(hh)*hh+W(bh)*bh<W(mesh)*mesh,"contact rectangle outside disk");
        x0=rat(ll,mesh);z0=rat(bl,mesh);lx=rat(hh-ll,mesh);lz=rat(bh-bl,mesh);
        for(auto& v:g){
            if(kind=='B'){
                for(size_t j=0;j<2*a.size();j++){
                    Z w=read_integer();
                    must(w>=0,"negative comparison");
                    v.push_back(rat(w,den));
                }
            }else{
                for(size_t j=0;j<a.size();j++){
                    Z d0=read_integer(),d1=read_integer(),d2=read_integer();
                    must(d0>=0&&d2>=0&&W(d0)*d2>=W(d1)*d1,"invalid moments");
                    v.push_back(rat(d0,den));v.push_back(rat(d1,den));v.push_back(rat(d2,den));
                }
            }
            for(int j=0;j<(kind=='B'?54:kind=='U'?47:24);j++)
                v.push_back(rat(read_integer(),den));
        }
    }
    bool piece(R X,R Zeta,int d){
        ++count;
        J A=J::var(X,0),B=J::var(Zeta,1);
        J x=J(x0)+A*lx,z=J(z0)+B*lz;
        vector<J> p;
        for(size_t i=0;i<g[0].size();i++){
            R b=g[2][i]-g[0][i],v=g[1][i]-g[0][i],h=g[3][i]-g[1][i]-b;
            p.push_back(J(g[0][i])+A*b+B*v+(A*B)*h);
        }
        bool ok=false;
        try {
            Proof test(x,z,ll,hh,bl,bh,std::move(p));
            ok=kind=='B'?test.bounded(tab):kind=='U'?test.scaled(tab):test.tail(tab);
        }catch(const exception& e){
            // No acceptance after an enclosure failure. Both children are required.
            failure=-1;
            if(d>=depth)cerr<<e.what()<<endl;
        }
        if(ok){leaves++;mx=max(mx,d);return true;}
        if(d>=depth){
            cerr<<"failed "<<tag<<" "<<x.range()<<' '<<z.range()<<" condition "<<failure<<endl;
            return false;
        }
        W xwidth=W(X.r-X.l)*lx.r,zwidth=W(Zeta.r-Zeta.l)*lz.r;
        bool byx=kind=='B'?xwidth>zwidth:
                 kind=='U'?xwidth>2*zwidth:
                 double(xwidth)*sqrt(1.-value(z0.l))>double(zwidth)*1.4;
        if(byx)return piece(split(X,0),Zeta,d+1)&&piece(split(X,1),Zeta,d+1);
        return piece(X,split(Zeta,0),d+1)&&piece(X,split(Zeta,1),d+1);
    }
    void run(){
        support::seen=0;
        must(piece(R(0,unit),R(0,unit),0),"unverified rectangle");
        must(leaves>0&&count==2*leaves-1&&support::seen>0,"incomplete subdivision");
        cout<<tag<<" "<<leaves<<" "<<count<<" "<<mx<<" "<<support::seen<<endl;
    }
};
} // namespace box

int main(){
    try{
        char kind;
        must(bool(cin>>kind)&&(kind=='B'||kind=='U'||kind=='T'),"unknown comparison");
        auto tab=box::atoms(kind);
        Z n=box::read_integer();
        must(n>0&&n<=1000000,"count");
        for(Z j=0;j<n;j++)box::Grid(kind,tab).run();
        cin>>ws;
        must(cin.eof()&&!cin.bad(),"trailing data");
        return 0;
    }catch(const exception& e){
        cerr<<e.what()<<endl;
        return 1;
    }
}
