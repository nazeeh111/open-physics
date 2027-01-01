// The number of bases away from vertex zero is seven. There is room for
// just one shared ray on order 21, and for none on order 22.
#include <sstream>
#include <iomanip>
int main(int argc,char **argv){
    assert(argc==2);
    int job=atoi(argv[1]);
    assert(1<=job&&job<=20);
    layer=7;
    // Enumerate all choices of the number of contacts in isolated triples.
    for(int n:{21,22})for(int kind=0;kind<(n==21?3:1);++kind){
        int isolated=n==21?5:7;
        for(int count=2-(kind>0);count<=isolated;++count){
            ++indexno;
            if(indexno!=U(job))continue;
            ++checks;
            ord=n;
            auto& S=attempt;
            int height=ord-3*isolated;
            S.tail=height;
            if(n==21){
                S.B[0]=b(1)|b(2)|b(3);S.B[1]=b(1)|b(4)|b(5);
            }
            M blocked=kind?b(kind):0;
            for(int j=0;j<isolated;++j){
                M start=b(height+3*j);
                S.B[layer-isolated+j]=start*7;
                if(j<count)blocked|=start;
            }
            assert(wt(blocked)>=2);
            for(int j=0;j<n;++j){
                S.inc[j]=0;S.original[j]=0;
                for(int a=0;a<layer;++a)if(S.B[a]&b(j)){
                    S.inc[j]|=b(a);
                    S.original[j]|=S.B[a]&~b(j);
                }
                assert(!j||S.inc[j]);
                S.g[j]=S.original[j];
                if(blocked&b(j))S.g[j]|=1;
            }
            S.g[0]=blocked;
            for(int i=0;i<n;++i)for(int j=0;j<i;++j)assert(wt(S.g[i]&S.g[j])<=1);
            for(int i=height;i<n;i+=3)for(int j=i+3;j<n;j+=3){
                M I=(7u<<i)&~blocked,J=(7u<<j)&~blocked;
                if(wt(I)==wt(J))S.sorted.emplace_back(pick(I),pick(J));
            }
            // Neighbours and non-neighbours of zero are all fixed now.
            Fixed excluded{};excluded.excluded[0]=leftof(n)^1;
            for(int i=1;i<n;++i)excluded.excluded[i]=1;
            ostringstream path;path<<"cert/seed7/t"<<setfill('0')<<setw(2)<<job<<".gz";
            stream=gzopen(path.str().c_str(),"rb");assert(stream);
            gzbuffer(stream,1<<18);
            S.visit(excluded);
            proof.end();
            assert(!ferror(stdout)&&!fflush(stdout));
            cerr<<"Passed "<<job<<" rays "<<n<<" blocked "<<blocked<<" words "<<steps<<" signs "<<parities<<" angle "<<caps<<" deletion "<<shorter<<" graphs "<<graphs<<" seconds "<<elapsed()<<endl;
        }
    }
    assert(indexno==20&&checks==1);
    return 0;
}
