// Match the actual bytes used by both readers to one inventory.
#pragma once
#include <array>
#include <string>
#include <fstream>
#include <sstream>
#include <iostream>
#include <cstdint>
#include <cstdlib>
#include <cerrno>
#include <cstdio>
#include <vector>
#ifdef __APPLE__
#include <CommonCrypto/CommonDigest.h>
#else
#include <openssl/sha.h>
#endif
struct Inventory{
 struct Record {size_t count=0;std::string digest;};
 Record entries[27][27];
 int end=0;
 static constexpr size_t offset(size_t t,size_t index){return 2*t*index;}
 static void require(bool v,const std::string& m){
   if(!v){std::cerr<<"Input error: "<<m<<'\n';std::exit(5);}
 }
 static std::string sha(const void* data,size_t n){
   std::array<unsigned char,32> bytes;
   require(n<=(size_t)UINT32_MAX,"unsupported bucket size");
#ifdef __APPLE__
   require(CC_SHA256(data,(CC_LONG)n,bytes.data())!=nullptr,"digest failure");
#else
   require(SHA256(static_cast<const unsigned char*>(data),n,bytes.data())!=nullptr,"digest failure");
#endif
   std::string out;
   for(unsigned c:bytes){out+="0123456789abcdef"[c>>4];out+="0123456789abcdef"[c&15];}
   return out;
 }
 void load(const std::string& index,int requested){
   std::ifstream stream(index,std::ios::binary);require(stream.good(),index);
   std::string line,whole;
   while(std::getline(stream,line)){
     whole+=line+"\n";
     std::istringstream row(line);
     int n=0,t=0;size_t count=0;std::string hash,extra;
     require(bool(row>>n>>t>>count>>hash)&&!(row>>extra),"inventory syntax");
     require(3<=n&&n<=26&&t>=1&&t<n&&count>0&&count<=62000000&&hash.size()==64,"inventory range");
     require(!entries[n][t].count,"duplicate inventory entry");
     entries[n][t]={count,hash};
     if(n>end)end=n;
   }
   require(stream.eof()&&!stream.bad()&&requested<=end,"incomplete inventory");
   std::cerr<<"Basis inventory "<<sha(whole.data(),whole.size())<<"\n";
 }
 template<class Word>std::vector<Word> read(const std::string& dir,int n,int t)const{
   std::string path=dir+"/b"+std::to_string(n)+"_"+std::to_string(t)+".bin";
   Record row;
   if(t<=26)row=entries[n][t];
   errno=0;
   FILE* f=fopen(path.c_str(),"rb");
   if(!f){require(errno==ENOENT&&row.count==0,"cannot open "+path);return {};}
   require(row.count>0,"unexpected "+path);
   auto bytes=offset(t,row.count);
   require(bytes%sizeof(Word)==0,"unaligned data");
   std::vector<Word> data(bytes/sizeof(Word));
   require(fread(data.data(),1,bytes,f)==bytes&&fgetc(f)==EOF&&!ferror(f),"read/length "+path);
   require(fclose(f)==0,"close "+path);
   require(sha(data.data(),bytes)==row.digest,"SHA-256 "+path);
   return data;
 }
};
static_assert(Inventory::offset(18,59652323)==2147483628ULL);
static_assert(Inventory::offset(18,59652324)==2147483664ULL);
