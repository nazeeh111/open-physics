// Additional pruning only for the 26-ray, eleven-basis search.
// Included inside Solve when compiled with -DELEVEN -DFORWARD -DORDER.
using L=long long;
L cost[MAX][5][3][5][3][2];
M byType[2]{};
void read_costs(){
    assert(n==26&&t==11);
    byType[0]=byType[1]=0;
    for(int i=0;i<n;++i){
        assert(freq[i]==1||freq[i]==2);
        byType[freq[i]-1]|=bit(i);
        int rows;
        assert(scanf("%d",&rows)==1&&0<rows&&rows<=9);
        for(auto& aa:cost[i])for(auto& bb:aa)for(auto& cc:bb)
          for(auto& dd:cc)for(L& value:dd)value=-1000000000000LL;
        while(rows--){
            int f,y,load;L value;
            assert(scanf("%d%d%d%lld",&f,&y,&load,&value)==4);
            assert(0<=f&&f<=4&&0<=y&&y<=2&&0<=load&&load<=4);
            // Cache the largest adjusted cost in each partial rectangle.
            for(int a=0;a<=f;a++)for(int b=0;b<=y;b++)
              for(int c=f;c<=4;c++)for(int d=y;d<=2;d++)
                for(int light=0;light<=int(load<4);light++){
                    L& v=cost[i][a][b][c][d][light];v=max(v,value);
                }
        }
    }
}
bool payable(State& s,M& need)const{
    M full=0;
    for(int i=0;i<n;++i){
        int load=s.used[i]-freq[i];
        if(load>4)return false;
        if(load==4)full|=bit(i);
    }
    constexpr L target=1000000000LL;
    L sum=0,best[MAX];
    for(int i=0;i<n;++i){
        M now=g[i]^base[i],possible=now|s.allowed[i];
        int a=len(now&byType[0]),b=len(now&byType[1]);
        int c=min(4,len(possible&byType[0])),d=min(2,len(possible&byType[1]));
        best[i]=cost[i][a][b][c][d][bool(full&now)];
        sum+=best[i];
    }
    if(sum<target)return false;
    for(int i=0;i<n;++i){
        M now=g[i]^base[i];
        int a=len(now&byType[0]),b=len(now&byType[1]);
        int light=bool(now&full);
        L threshold=best[i]+target-sum;
        if(!now&&cost[i][0][0][0][0][light]<threshold)need|=bit(i);
        if(a==4||cost[i][a+1][b][4][2][light]<threshold)erase(s,i,byType[0]);
        if(b==2||cost[i][a][b+1][4][2][light]<threshold)erase(s,i,byType[1]);
    }
    return true;
}
