#define KS_RECORD
#include "bases.cpp"
#include <string>
FILE *archive[32][32]{};
string directory;
void record(const State& s){
 auto &fd=archive[s.n][s.b];
 if(!fd){
   string path=directory+"/b"+to_string(s.n)+"_"+to_string(s.b)+".bin";
   fd=fopen(path.c_str(),"wb");
   if(!fd){perror(path.c_str());exit(2);}
 }
 unsigned char buf[64];
 for(int j=0;j<s.b;++j){
   M triple=s.base[j];int x=first(triple);triple&=triple-1;
   int y=first(triple);triple&=triple-1;int z=first(triple);
   int code=x+32*y+1024*z;
   buf[2*j]=code%256;buf[2*j+1]=code/256;
 }
 if(fwrite(buf,2,s.b,fd)!=size_t(s.b))exit(3);
}
int main(int argc,char**argv){
 assert(argc>=3);
 N=atoi(argv[1]);directory=argv[2];assert(N>=3&&N<=30);
 if(argc==6){cut=atoi(argv[3]);part=atoi(argv[4]);parts=atoi(argv[5]);}
 State s{};s.n=3;s.b=1;s.base[0]=7;
 for(int v=0;v<3;++v){s.inc[v]=1;s.g[v]=7^bit(v);}
 augment(s);
 for(int n=3;n<=N;++n)for(int b=1;b<=30;++b)if(archive[n][b]){
   if(fclose(archive[n][b]))return 4;
   printf("C %d %d %llu\n",n,b,(unsigned long long)tot[n][b]);
 }
 fprintf(stderr,"completed nodes=%llu split roots=%llu seconds=%.1f\n",(unsigned long long)calls,(unsigned long long)roots,chrono::duration<double>(chrono::steady_clock::now()-start).count());
}
