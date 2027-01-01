// Additional disjunctions for the deferred 26-ray, twelve-basis cases.
#define FORWARD
#define STRONG12
#define ORDER
#define main ordinary_producer
#include "complete.cpp"
#undef main
#include <iostream>
#include <sstream>

constexpr M PROJECTION=0xfffffff9u;
struct Stars : Solve {
    M poles=0;
    // If t untouched bases include a ray in t-3 of them, its
    // horizontal group exhausts all t bases. Its two sides use t-2 and 2.
    bool sweep(State& s,Clause& c)const{
        for(int i=0;i<n;i++)if(s.used[i]>=6){
            M touch=0;
            EACH(q,g[i])touch|=inc[id(q)];
            M away=low(t)^touch,twice=0,once=0,thrice=0;
            int h=len(away);
            assert(h==5||h==6);
            EACH(q,away){
                M w=tri[id(q)];thrice|=twice&w;twice|=once&w;once|=w;
            }
            if(h==5){
                if(thrice||len(twice)>min(2,int(freq[i])))return false;
            }else if(len(thrice)>1)return false;
            M heavy=h==5?twice:thrice;
            if(heavy)erase(s,i,low(n));
            EACH(q,heavy){
                int w=id(q);
                M fixed=base[i]&g[w];
                if(!fixed){
                    M opts=s.allowed[w]&base[i];
                    if(len(opts)<c.k)c={len(opts),opts,w,0x50000000u+M(i*32+w)};
                    continue;
                }
                int y=id(fixed),z=id(base[y]&base[i]);
                M group=g[y]|g[z];
                int common=freq[i]+freq[y]+freq[z]-2;
                int first=common+h-2-s.used[y],second=common+2-s.used[z];
                if(first<0||second<0)return false;
                erase(s,y,~atMost[first]);erase(s,z,~atMost[second]);
                EACH(b,away){
                    int j=id(b);
                    M F=tri[j];
                    if(F&group)continue;
                    M m=F&s.allowed[y],r=F&s.allowed[z];
                    M rule=0x90000000u+M((i<<15)+(w<<10)+(j<<5));
                    if(!m&&len(r)<c.k)c={len(r),r,z,rule+z};
                    if(!r&&len(m)<c.k)c={len(m),m,y,rule+y};
                }
            }
        }
        return true;
    }
    void blocker(State& s,Clause& c)const{
        EACH(h,poles){
            int p=id(h);
            M active=low(n)&~(bit(p)|g[p]);
            EACH(q,active){
                int i=id(q);
                if((g[i]^base[i])&active)continue;
                M hit=base[i]&active&large;
                if(hit&&(hit&~base[id(hit)]&~bit(id(hit))))continue;
                M opts=s.allowed[i]&~g[p];
                if(len(opts)<c.k)c={len(opts),opts,i,0xa0000000u+M(p*32+i)};
            }
        }
    }
    void visit(int x,int y,const State& initial){
        ++countlog.nodes;
        if(++visited>cap){hard=true;return;}
        State s=initial;
        if(x<0){search(s);return;}
        auto save=a.record();
        if(!a.more(x,y,g)){
            ++countlog.phase;token(0);a.undo(save);return;
        }
        attach(s,x,y);
        if(!restrict_at(s,x)||!restrict_at(s,y)){++countlog.tri;token(BAD);}
        else search(s);
        g[x]^=bit(y);g[y]^=bit(x);a.undo(save);
    }
    void search(State& s){
        M need;
        if(!power(s,need)){token(0xfffffffbu);++countlog.tri;return;}
        Clause c;
        if(!sweep(s,c)){token(PROJECTION);++countlog.tri;return;}
   // Lex leader for private twins in one basis. The two sets of
   // external neighbours are disjoint and must have ordered minima.
   if(ntwin){
     bool change;
     do{
        change=false;
        for(int k=0;k<ntwin;++k){
           auto [i,j]=twin[k];
           M prev=(g[i]^base[i])|s.allowed[i];
           if(prev){
             M q=low(id(prev)+1);
             if(s.allowed[j]&q){change=true;erase(s,j,q);}
           }
        }
        for(int i=n-isolate;i<n-3;i+=3){
           M prev=(g[i]^base[i])|s.allowed[i];
           if(!prev)continue;
           M q=low(min(i,id(prev)));
           for(int j=i+3;j<n;j+=3)if(s.allowed[j]&q){change=true;erase(s,j,q);}
        }
     }while(change);
   }
#ifdef FORWARD
   EACH(q,need){
     int i=id(q);
#else
   for(int i=0;i<n;++i)if(freq[i]==1&&g[i]==base[i]){
#endif
     int cost=len(s.allowed[i]);
     if(cost<c.k)c={cost,s.allowed[i],i,(freq[i]==1?0x40000000u:0x80000000u)+M(i)};
   }
   for(int k=0;k<ntwin&&c.k;++k){
     auto [i,j]=twin[k];M has=g[j]^base[j];if(!has)continue;
     M before=low(id(has));
     if((g[i]^base[i])&before)continue;
     M choices=s.allowed[i]&before;
     int cost=len(choices);
     if(cost<c.k)c={cost,choices,i,0x60000000u+M(i*32+j)};
   }
   for(int i=n-isolate;i<n-3&&c.k;i+=3){
     for(int j=i+3;j<n;j+=3){
       M has=(g[j]^base[j])&low(i);
       if(!has)continue;
       M before=low(id(has)+1);
       if((g[i]^base[i])&before)continue;
       M choose=s.allowed[i]&before;
       if(len(choose)<c.k)c={len(choose),choose,i,0x70000000u+M(i*32+j)};
     }
   }
#ifndef NOV
   // If a frame through i and another ray w would leave fewer
   // than four untouched bases, w must meet a basis partner of i.
   if(c.k>1)for(int i=0;i<n&&c.k>1;++i){
     int slack=limit-s.used[i];
     if(slack>=6)continue;
     M others=(slack?large:low(n))&~(g[i]|bit(i));
     EACH(k,others){
       int w=id(k);
       if(freq[w]<=slack || (g[w]&base[i]))continue;
       if(freq[w]==slack+1 && (g[i]&base[w]))continue;
       M choices=s.allowed[w]&base[i];int cost=len(choices);
       if(cost<c.k)c={cost,choices,w,0x50000000u+M(i*32+w)};
       if(!cost)break;
     }
   }
#endif
   if(c.degree>=0){
       c.marks&=s.allowed[c.degree];
       c.k=len(c.marks);
   }
   if(c.k>0)blocker(s,c);
   if(c.k>1)mark(s,low(t),low(n),0,0,c);
   if(c.k==1000){++countlog.candidates;token(FINAL);output();return;}
   token(c.proof);
   if(!c.k){
     if(c.proof<0x40000000u)++countlog.trivial;
     else if((c.proof>>28)==5)++countlog.vs;
     else ++countlog.weak;
     return;
   }
   ++countlog.step;
   if(c.degree>=0){
     int i=c.degree;
     EACH(e,c.marks){
       int j=id(e);visit(i,j,s);if(hard)return;
       s.allowed[i]^=bit(j);s.allowed[j]^=bit(i);
     }
   }else{
     EACH(e,c.marks){
       int i=id(e);
       EACH(b,s.allowed[i]&c.marks&~low(i)){
        int j=id(b);visit(i,j,s);if(hard)return;
        s.allowed[i]^=bit(j);s.allowed[j]^=bit(i);
       }
     }
   }
 }

    void run_record(){
        string line;
        assert(getline(cin,line));
        istringstream row(line);char h;int nread,tread;
        assert(row>>h>>nread>>tread>>indexcase&&h=='H'&&nread==26&&tread==12);
        M B[12],seen=0,shared=0;
        for(M& w:B){
            assert(row>>hex>>w&&w<bit(26)&&len(w)==3);
            shared|=seen&w;seen|=w;
        }
        assert(seen==low(26));
        string rest;assert(!(row>>rest)&&row.eof()&&!getline(cin,rest)&&cin.eof());
        int shift=0;
        for(M w:B)if(!(w&shared))shift+=3;
        uint16_t p[12]{};
        for(int j=0;j<12;j++){
            int d=0;
            EACH(q,B[j]){
                int x=(id(q)+shift)%26;
                p[j]|=x<<(5*d++);
            }
        }
        setup(26,12,p);
        for(int j=0;j<t;j++)assert(B[j]==tri[j]);
        for(int i=0;i<n;i++){
            assert(freq[i]<=3);
            if(freq[i]==3)poles|=bit(i);
        }
        State s{};
        if(!root(s)){token(BAD);return;}
        if(!a.root(n,g)){token(0);return;}
        visit(-1,-1,s);
    }
};
int main(int argc,char**argv){
    assert(argc==3);
    cap=atoi(argv[1]);assert(cap>0&&cap<250000000);
    dump=gzopen(argv[2],"wb1");assert(dump);
    static Stars stars;
    stars.run_record();
    cerr<<"Root "<<indexcase<<" visits "<<countlog.nodes<<" open "<<stars.hard
        <<" emitted "<<countlog.candidates<<" seconds "<<elapsed()<<endl;
    finish(stars.hard);
    assert(gzclose(dump)==Z_OK);
    return stars.hard?2:countlog.candidates?3:0;
}
