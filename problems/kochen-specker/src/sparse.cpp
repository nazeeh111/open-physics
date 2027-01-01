// SAT queries with independently checkable RUP chains. Each geometric
// clause is recorded separately, including all selected edge identifiers.
#define main clauses_main
#include "clauses.cpp"
#undef main
#define main search_main
#include "complete.cpp"
#undef main
#include "tracer.hpp"
#include <sstream>
#include <cstdlib>
#include <map>
struct Chain:CaDiCaL::Tracer{
    struct Row{
       Vec literals,proof;
       int use=0;
    };
    Test& task;
    explicit Chain(Test& t):task(t){}
    vector<Row> rows;
    Vec index;
    int last=-1;
    void remember(uint64_t k,int v){
        if(index.size()<=k)index.resize(k+1,0);
        assert(!index[k]);index[k]=v;
    }
    void add_original_clause(uint64_t k,bool,const Vec& c,bool restored)override{
       if(restored)return;
       assert(task.clauses>0);
       remember(k,-task.clauses);
       if(c.empty())last=-task.clauses;
    }
    void add_derived_clause(uint64_t k,bool,const Vec& c,const vector<uint64_t>& reasons)override{
       Row a{c,{},0};a.proof.reserve(reasons.size());
       for(auto v:reasons){assert(v<index.size()&&index[v]);a.proof.push_back(index[v]);}
       rows.push_back(std::move(a));
       remember(k,rows.size());
       if(c.empty())last=rows.size();
    }
    struct Writer{
       gzFile f;
       vector<unsigned char> data;
       explicit Writer(string path):f(gzopen(path.c_str(),"wb2")){
          assert(f);gzbuffer(f,1<<18);
       }
       void flush(){
           assert(gzwrite(f,data.data(),unsigned(data.size()))==int(data.size()));
           data.clear();
       }
       void tag(int v){
          unsigned m=2*unsigned(abs(v))+(v<0);
          do{
             int low=m&127;m>>=7;
             data.push_back(low+(m?128:0));
          }while(m);
          if(data.size()>262144)flush();
       }
       void words(const Vec& v){tag(int(v.size()));for(int w:v)tag(w);}
       void finish(){if(data.size())flush();assert(gzclose(f)==Z_OK);}
    };
    void write(string path,const vector<Vec>& cuts){
       Writer w(path);
       w.tag(task.n);w.tag(task.t);
       for(int i=0;i<task.t;++i)w.tag(task.T[i]);
       w.tag(task.perms.size());
       for(auto p:task.perms)for(int i=0;i<task.n;++i)w.tag(p[i]);
       w.tag(cuts.size());for(auto& c:cuts)w.words(c);
       w.tag(task.num);w.tag(task.clauses);
       assert(last!=-1&&last!=0);
       if(last<0)rows.push_back({{},Vec{last},1});
       else{rows.resize(last);rows.back().use=1;}
       int count=0;
       for(int j=int(rows.size())-1;j>=0;--j){
          auto& a=rows[j];if(!a.use)continue;
          ++count;for(int q:a.proof)if(q>0){assert(q<=j);rows[q-1].use=1;}
       }
       w.tag(count);
       int ix=0;
       for(auto& a:rows)if(a.use){
          a.use=++ix;
          w.words(a.literals);
          w.tag(a.proof.size());
          for(int q:a.proof)w.tag(q<0?q:rows[q-1].use);
       }
       // write numbered records in a pass above, keeping the IDs compact
       w.finish();
       cerr<<"core "<<count<<'/'<<rows.size()<<" initial "<<task.clauses<<endl;
    }
};
struct Case {
    Test t;
    Mat state;
    vector<Vec> excluded;
    bool contradiction(const Vec& edges){
       M G[32];copy_n(t.A,t.n,G);
       for(int e:edges)if(e){
          auto [i,j]=t.edges[e-2];
          G[i]|=bit(j);G[j]|=bit(i);
       }
       return !state.root(t.n,G);
    }
    int solve(string path,int budget){
        auto now=chrono::steady_clock::now();
        auto report=[&](){return chrono::duration<double>(chrono::steady_clock::now()-now).count();};
        Chain trace(t);
        auto& cad=t.solver;
        cad.set("quiet",1);
        cad.connect_proof_tracer(&trace,true);
        t.graph();t.squares();t.bounds();t.automorphisms();t.color(b(t.t)-1,0);
        cerr<<"constraints "<<t.num<<" "<<t.clauses<<" marks "<<t.colors<<" time "<<report()<<endl;
        int emitted=0,rc=0;
        for(;;){
           if(budget>0)cad.limit("conflicts",budget);
           rc=cad.solve();
           if(rc!=10)break;
           Vec edges;
           for(auto [i,j]:t.edges)if(cad.val(t.var(i,j))>0)edges.push_back(t.var(i,j));
           if(contradiction(edges)){
              for(int& e:edges){
                 int old=e;e=0;if(!contradiction(edges))e=old;
              }
              edges.erase(remove(edges.begin(),edges.end(),0),edges.end());
           }else{
              ++emitted;
              cout<<"C "<<t.n<<' '<<t.t<<' '<<excluded.size()+1;
              M G[32];copy_n(t.A,t.n,G);
              for(int e:edges){
                 auto [i,j]=t.edges[e-2];G[i]|=bit(j);G[j]|=bit(i);
              }
              for(int i=0;i<t.n;++i)cout<<' '<<hex<<G[i]<<dec;
              cout<<endl;
           }
           excluded.push_back(edges);
           for(auto& e:edges)e=-e;
           t.add(edges);
           if(excluded.size()<=3||excluded.size()%250==0)cerr<<"learned "<<excluded.size()<<" time "<<report()<<endl;
           if(excluded.size()>50000||trace.rows.size()>3000000)break;
        }
        if(rc==20){cad.conclude();trace.write(path,excluded);}
        assert(cad.disconnect_proof_tracer(&trace));
        cerr<<"result "<<rc<<" clauses "<<excluded.size()<<" outputs "<<emitted<<" seconds "<<report()<<endl;
        return rc==20?0:3;
    }
};
int main(int argc,char**argv){
 assert(argc==5);
 ifstream in(argv[1]);assert(in);
 int j,k=atoi(argv[2]);
 Case a;
 while(in>>j>>a.t.n>>a.t.t){
   for(int h=0;h<a.t.t;++h)in>>a.t.T[h];
   if(j==k)return a.solve(argv[3],atoi(argv[4]));
 }
 return 2;
}
