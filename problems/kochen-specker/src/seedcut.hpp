// Bound squared components along ray zero from forced contradictions.
static constexpr int UNIT=9000;
int fastlen(M marks,M off,int remaining){
   M next=0;
   for(int j=0;j<t;++j)if(!(marks&tri[j])){
      M v=tri[j]&~off;
      if(!v)return 1;
      if(!(v&(v-1)))next|=v;
   }
   if(remaining<2)return 100;
   int best=100;
   EACH(v,next){
      best=min(best,1+fastlen(marks|bit(id(v)),off|g[id(v)],min(remaining,best-1)-1));
      if(best==2)break;
   }
   return best;
}
bool anglecut(){
   int lo[32]{},hi[32]{};
   hi[0]=lo[0]=UNIT;
   for(int j=1;j<n;++j){
      if(g[0]&bit(j))continue;
      int score=fastlen(1|bit(j),g[0]|g[j],5);
      hi[j]=score<2?0:score==2?1000:score==3?1800:score==4?2802:score==5?4410:UNIT;
   }
   for(int r=0;r<16;++r){
      bool active=false;
      for(int j=0;j<t;++j){
         int a=0,b=0;
         EACH(x,tri[j]){
           a+=lo[id(x)];b+=hi[id(x)];
         }
         if(a>UNIT||b<UNIT)return true;
         EACH(x,tri[j]){
           int i=id(x);
           int A=UNIT-b+hi[i],B=UNIT-a+lo[i];
           if(lo[i]<A){lo[i]=A;active=true;}
           if(hi[i]>B){hi[i]=B;active=true;}
           if(lo[i]>hi[i])return true;
         }
      }
      for(int i=1;i<n;++i){
          if(!lo[i])continue;
          EACH(y,g[i]&~base[i]){
             int j=id(y);
             if(lo[j]+lo[i]>UNIT)return true;
             if(hi[j]+lo[i]>UNIT){hi[j]=UNIT-lo[i];active=true;}
          }
      }
      if(!active)break;
   }
   return false;
}
