// Independent syntax and index audit of the archived SAT traces.
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <zlib.h>
#ifdef NDEBUG
#error Assertions must be enabled
#endif
using namespace std;
struct Stream {
    gzFile fd;
    unsigned char buf[65536];
    int have=0,pos=0;
    explicit Stream(const char *name):fd(gzopen(name,"rb")){assert(fd);}
    int byte(){
        if(pos==have){pos=0;have=gzread(fd,buf,sizeof(buf));assert(have>=0);if(!have)return -1;}
        return buf[pos++];
    }
    int word(){
        uint64_t x=0;
        for(int i=0;i<=28;i+=7){
            int b=byte();assert(b>=0);
            x|=uint64_t(b&127)<<i;
            if(b<128){
                assert((!i||b)&&x!=1&&(x>>1)<uint64_t(1)<<31);
                return (x&1)?-int(x>>1):int(x>>1);
            }
        }
        abort();
    }
    int count(){
        int c=word();assert(c>=0&&c<100000000);return c;
    }
    void end(){
        assert(byte()==-1&&gzeof(fd));
        int rc=0;gzerror(fd,&rc);assert(rc==Z_OK);
        assert(gzclose(fd)==Z_OK);
    }
};
int main(int argc,char **argv){
    assert(argc>1);
    long long clauses=0,lines=0,checks=0,perms=0,extras=0,empty=0;
    for(int k=1;k<argc;++k){
        Stream s(argv[k]);int n=s.word(),t=s.word();
        assert(n>=17&&n<=26&&t>=11&&t<n);
        for(int j=0;j<t;++j){
            int a=s.word();assert(0<a&&a<(1<<n)&&__builtin_popcount(a)==3);
        }
        int p=s.count();perms+=p;
        for(int j=0;j<p;++j){
            int r=0;for(int l=0;l<n;++l){int v=s.word();assert(0<=v&&v<n);r|=1<<v;}
            assert(r==(1<<n)-1);
        }
        int f=s.count();extras+=f;
        for(int j=0;j<f;++j){
            int c=s.count();
            for(int h=0;h<c;++h){int v=s.word();assert(v>1&&v<=1+n*(n-1)/2);}
        }
        int vars=s.count(),base=s.count(),d=s.count();
        assert(vars>0&&base>0&&d>0);
        clauses+=base;lines+=d;
        for(int i=1;i<=d;++i){
            int c=s.count();
            empty+=!c;
            if(i==d)assert(!c);
            for(int h=0;h<c;++h){int v=s.word();assert(v&&abs(v)<=vars);}
            int e=s.count();assert(e>0);
            checks+=e;
            for(int j=0;j<e;++j){
                int id=s.word();assert(id&&-base<=id&&id<i);
            }
        }
        s.end();
    }
    printf("%d files, %lld input clauses, %lld RUP steps, %lld reasons, %lld permutations, %lld geometric clauses, %lld empty clauses. Syntax and ranges passed.\n",argc-1,clauses,lines,checks,perms,extras,empty);
}
