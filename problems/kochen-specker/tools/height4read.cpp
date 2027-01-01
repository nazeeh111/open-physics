// Second height-four proof checker. Build the finite graph and the full formula
// here. Read the expanded RUP stream on stdin and verify unit inferences.
#include "boxproof.hpp"

static bool perpendicular(const Vec& a,const Vec& b){
    return inner_product(a.begin(),a.end(),b.begin(),0)==0;
}
static Vec positive(Vec x){
    for(int v:x)if(v){
        if(v<0)for(int& q:x)q=-q;
        return x;
    }
    abort();
}
static Vec normal(Vec v,Vec w){
    Vec r{};
    for(int i=0;i<3;++i)r[i]=v[(i+1)%3]*w[(i+2)%3]-v[(i+2)%3]*w[(i+1)%3];
    int d=gcd(gcd(r[0],r[1]),r[2]);
    assert(d);
    for(int& q:r)q/=d;
    return positive(r);
}
struct Formula : Rup {
    static constexpr int n=205;
    vector<Vec> rays,tri;
    vector<pair<int,int>> edges;
    void graph(){
        set<Vec> box;
        for(int x=0;x<=4;++x)for(int y=-4;y<=4;++y)for(int z=-4;z<=4;++z){
            Vec v{x,y,z};
            if(gcd(gcd(x,y),z)==1&&v==positive(v))box.insert(v);
        }
        assert(box.size()==289);
        for(;;){
            auto drop=box.end();
            for(auto i=box.begin();i!=box.end();++i){
                int degree=0;bool hit=false;
                for(Vec w:box)if(perpendicular(*i,w)){
                    ++degree;
                    if(box.count(normal(*i,w)))hit=true;
                }
                if(degree<3||!hit){drop=i;break;}
            }
            if(drop==box.end())break;
            box.erase(drop);
        }
        assert(box.size()==n);
        rays.emplace_back();
        rays.insert(rays.end(),box.begin(),box.end());
        for(int v=2;v<=n;++v)for(int u=1;u<v;++u)if(perpendicular(rays[u],rays[v])){
            edges.emplace_back(u,v);
            auto it=lower_bound(rays.begin()+1,rays.end(),normal(rays[u],rays[v]));
            int k=int(it-rays.begin());
            if(k<u&&*it==normal(rays[u],rays[v]))tri.push_back({k,u,v});
        }
        assert(edges.size()==762&&tri.size()==110);
    }
    set<pair<int,Row>> covers(const char* file) const{
        set<pair<int,Row>> missing;
        ifstream stream(file);
        string s;int rows=0;
        while(stream>>s){
            assert(s.size()==52);++rows;
            Row ones;
            for(int i=0;i<208;++i){
                char c=s[51-i/4];
                int b=c>='0'&&c<='9'?c-'0':c>='a'&&c<='f'?c-'a'+10:-1;
                assert(b>=0);
                if((b>>(i%4))&1){assert(i<n);ones.push_back(i+1);}
            }
            assert(!ones.empty());
            for(int a:ones)for(int b:ones)assert(!perpendicular(rays[a],rays[b]));
            Vec perm{0,1,2};
            do{
                for(int m:{-1,1})for(int t:{-1,1}){
                    bool marked[n+1]{};
                    for(int v:ones){
                        Vec p=rays[v];
                        Vec q=positive({p[perm[0]]*m,p[perm[1]],p[perm[2]]*t});
                        auto it=lower_bound(rays.begin()+1,rays.end(),q);
                        assert(it!=rays.end()&&*it==q);
                        int j=int(it-rays.begin());assert(!marked[j]);marked[j]=true;
                    }
                    Row row;
                    int id=n;
                    for(auto [a,b,c]:tri){
                        ++id;
                        if(!marked[a]&&!marked[b]&&!marked[c])row.push_back(id);
                    }
                    assert(!row.empty());
                    missing.emplace(int(row.size()),row);
                }
            }while(next_permutation(perm.begin(),perm.end()));
        }
        assert(stream.eof()&&rows==144&&missing.size()==3411);
        return missing;
    }
    void make(const char* file,bool pin){
        graph();
        clauses.emplace_back();
        vector<Row> bases(n+1),neighbours(n+1);
        int k=n;
        for(Vec t:tri){
            ++k;
            for(int v:t){clauses.push_back({-k,v});bases[v].push_back(k);}
        }
        for(auto [a,b]:edges){
            ++k;
            clauses.push_back({-k,a});clauses.push_back({-k,b});
            neighbours[a].push_back(b);neighbours[b].push_back(a);
        }
        for(int v=1;v<=n;++v){
            Row f=bases[v];f.push_back(-v);clauses.push_back(f);
            Row& r=neighbours[v];
            sort(r.begin(),r.end());
            assert(r.size()>=3);
            for(int i:r)for(int j:r)if(i<j){
                Row q{-v};
                for(int a:r)if(a!=i&&a!=j)q.push_back(a);
                clauses.push_back(q);
            }
        }
        // Name counts explicitly by the prefix and threshold.
        constexpr int limit=31;
        int id[n+1][limit+1]{};
        for(int i=1;i<=n;++i)for(int j=1;j<=min(limit,i);++j)id[i][j]=++k;
        for(int i=1;i<=n;++i){
            for(int j=1;j<=min(limit,i);++j){
                Row f{-i};
                if(j>1)f.push_back(-id[i-1][j-1]);
                f.push_back(id[i][j]);clauses.push_back(f);
                if(i>j)clauses.push_back({-id[i-1][j],id[i][j]});
            }
            if(i>limit)clauses.push_back({-id[i-1][limit],-i});
        }
        for(const auto& z:covers(file))clauses.push_back(z.second);
        Row orbit;
        for(int i=1;i<=n;++i){
            Vec c=rays[i];
            if(c==Vec{1,2,3}&&pin)clauses.push_back({i});
            for(int& a:c)a=abs(a);
            sort(c.begin(),c.end());
            if(c==Vec{1,2,3})orbit.push_back(i);
        }
        assert(orbit.size()==24);
        int slot=n;
        for(auto [a,b,c]:tri)clauses.push_back({++slot,-a,-b,-c});
        for(Vec t:tri)for(int v:t)if(bases[v].size()==1){
            Row f{-v};
            for(int y:neighbours[v])if(find(t.begin(),t.end(),y)==t.end())f.push_back(y);
            clauses.push_back(f);
        }
        if(!pin)for(int v:orbit)clauses.push_back({-v});
        // Independently encode the documented Conway–Kochen representative.
        set<Row> exceptions;
        for(int a=0;a<3;++a)for(int d=0;d<3;++d)if(d!=a)
            for(int e:{-1,1})for(int f:{-1,1}){
                Row ids;
                for(Vec v:ck31){
                    Vec w=positive({v[a],v[d]*e,v[3-a-d]*f});
                    auto it=find(rays.begin()+1,rays.end(),w);
                    assert(it!=rays.end());
                    ids.push_back(int(it-rays.begin()));
                }
                sort(ids.begin(),ids.end());
                assert(ids.size()==31&&adjacent_find(ids.begin(),ids.end())==ids.end());
                exceptions.insert(ids);
            }
        assert(exceptions.size()==6);
        for(Row ids:exceptions){
            for(int& u:ids)u=-u;
            clauses.push_back(ids);
        }
        variables=k;
        assert(k==6967&&clauses.size()==size_t(pin?23841:23864));
    }
};

int main(int argc,char**argv){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    assert(argc==3);
    string part=argv[2];
    assert(part=="pin"||part=="none");
    Formula proof;proof.make(argv[1],part=="pin");
    proof.check();
}
