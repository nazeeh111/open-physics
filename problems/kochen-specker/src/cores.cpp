// Extract each connected arrangement with no ray in just one basis.
#include <cstdint>
#include <cstdio>
#include <cassert>
#include <cstdlib>
#include <string>
using namespace std;
int main(int argc,char**argv){
 assert(argc==3);
 int nmax=atoi(argv[2]);
 for(int n=3;n<=nmax;++n){
  for(int t=(2*n+2)/3;t<=n;++t){
   string p=string(argv[1])+"/b"+to_string(n)+"_"+to_string(t)+".bin";
   FILE* f=fopen(p.c_str(),"rb");if(!f)continue;
   uint16_t X[32];int index=0,c=0;
   while(fread(X,sizeof(X[0]),t,f)==size_t(t)){
    ++index;
    uint32_t used=0,twice=0;
    for(int i=0;i<t;++i){
     int q=X[i];
     uint32_t m=(1u<<(q&31))|(1u<<((q>>5)&31))|(1u<<(q>>10));
     twice|=used&m;used|=m;
    }
    if(used==twice){
     uint32_t g[32]{};
     for(int i=0;i<t;++i){
       int a=X[i]&31,b=(X[i]>>5)&31,d=X[i]>>10;
       for(int j:{a,b,d})for(int k:{a,b,d})if(j!=k)g[j]|=1u<<k;
     }
     putchar(n+63);
     int w=0,s=0;
     for(int j=0;j<n;++j)for(int k=0;k<j;++k){
       s=s*2+((g[j]>>k)&1);
       if(++w==6){putchar(s+63);s=w=0;}
     }
     if(w)putchar((s<<(6-w))+63);
     puts("");++c;
    }
   }
   fclose(f);
   fprintf(stderr,"%d %d %d %d\n",n,t,index,c);
  }
 }
}
