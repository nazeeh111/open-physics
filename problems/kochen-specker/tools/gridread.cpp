// Second checker of the terminal grids. All graphs, isometries, markings,
// branches and clauses are rebuilt from the primitive directions.
#include "boxproof.hpp"
#include <bitset>
#include <cmath>
#include <functional>

using Long=long long;
using Vector=array<Long,3>;
using Gram=array<Long,6>;
using Frame=array<Vector,3>;
using Mask=bitset<290>;                 // one-based

static Vector reduce_vec(Vector x){
    Long d=gcd(gcd(x[0],x[1]),x[2]);assert(d);
    for(Long a:x)if(a){if(a<0)d=-d;break;}
    for(Long& a:x)a/=d;
    return x;
}
static Gram diagonal(Vector d){return {d[0],0,0,d[1],0,d[2]};}
static Vector times(Gram g,Vector p){
    auto [x,y,z]=p;
    return {x*g[0]+y*g[1]+z*g[2],x*g[1]+y*g[3]+z*g[4],x*g[2]+y*g[4]+z*g[5]};
}
static Long inner(Gram g,Vector p,Vector q){
    Vector z=times(g,p);
    return z[0]*q[0]+z[1]*q[1]+z[2]*q[2];
}
static vector<Vector> directions(){
    set<Vector> box;
    for(int i=-4;i<=4;++i)for(int j=-4;j<=4;++j)for(int k=-4;k<=4;++k)
        if(i||j||k)box.insert(reduce_vec({i,j,k}));
    assert(box.size()==289);
    return {box.begin(),box.end()};
}
static set<Vector> diagonals(){
    // Solve the first two weighted orthogonality conditions by minors.
    // Test the remaining condition separately.
    vector<Vector> points;
    for(auto p:directions())if(count(p.begin(),p.end(),0)<2)points.push_back(p);
    set<Vector> metrics;
    for(auto x:points)if(x[0]>0&&x[0]<=x[1]&&x[1]<=x[2])
        for(auto y:points)for(auto z:points)if(y<z){
            Vector d{};
            for(int j=0;j<3;j++){
                int p=(j+1)%3,q=(j+2)%3;
                d[j]=(x[p]*y[p])*(x[q]*z[q])-(x[q]*y[q])*(x[p]*z[p]);
            }
            if(d[0]*d[1]<=0||d[0]*d[2]<=0)continue;
            d=reduce_vec(d);
            if(inner(diagonal(d),y,z))continue;
            sort(d.begin(),d.end());
            metrics.insert(d);
        }
    assert(metrics.size()==533);
    return metrics;
}
static string label(Vector d){
    return to_string(d[0])+"-"+to_string(d[1])+"-"+to_string(d[2]);
}

struct Grid {
    Gram g;
    int n;
    vector<Vector> v;
    map<Vector,int> id;
    vector<pair<int,int>> edge;
    vector<Vec> base;
    vector<Row> adj;
    explicit Grid(Gram m):g(m){
        const auto [a,b,c,d,e,f]=g;
        for(auto q:g)assert(abs(q)<=1024);
        assert(a>0&&a*d>b*b&&a*d*f+2*b*c*e>a*e*e+d*c*c+f*b*b);
        auto x=directions();
        int s=int(x.size());
        vector<Mask> nb(s);
        Mask active;
        for(int i=0;i<s;++i){
            active.set(i);
            for(int j=0;j<i;++j)if(!inner(g,x[i],x[j])){
                nb[i].set(j);nb[j].set(i);
            }
        }
        // Delete vertices as soon as either necessary condition fails.
        for(;;){
            auto before=active;
            for(int i=s-1;i>=0;--i)if(active[i]){
                Mask local=active&nb[i];
                bool good=false;
                if(local.count()>=3)
                    for(int j=0;j<s;++j)if(local[j]&&(local&nb[j]).any()){good=true;break;}
                if(!good)active.reset(i);
            }
            if(active==before)break;
        }
        n=0;v.emplace_back();
        for(int i=0;i<s;++i)if(active[i]){
            v.push_back(x[i]);id[x[i]]=++n;
        }
        adj.resize(n+1);
        for(int i=1;i<=n;++i)for(int j=i+1;j<=n;++j)if(!inner(g,v[i],v[j])){
            edge.emplace_back(i,j);
            adj[i].push_back(j);adj[j].push_back(i);
            for(int k=j+1;k<=n;++k)if(!inner(g,v[i],v[k])&&!inner(g,v[j],v[k]))
                base.push_back({i,j,k});
        }
    }
    vector<Frame> uniform()const{
        vector<Frame> out;
        for(auto b:base){
            Frame a={v[b[0]],v[b[1]],v[b[2]]};
            // Remove square factors from each norm independently. The
            // remaining square-free factors must be the same.
            Long part[3],r[3];
            for(int i=0;i<3;i++){
                Long w=inner(g,a[i],a[i]);assert(w>0);
                r[i]=1;
                for(Long u=2;u*u<=w;u++)while(w%(u*u)==0){w/=u*u;r[i]*=u;}
                part[i]=w;
            }
            if(part[0]!=part[1]||part[0]!=part[2])continue;
            Long k=lcm(lcm(r[0],r[1]),r[2]);
            for(int i=0;i<3;i++)for(auto& t:a[i])t*=k/r[i];
            for(int i=0;i<3;i++)for(int j=i;j<3;j++)
                assert(inner(g,a[i],a[j])==(i==j?part[0]*k*k:0));
            out.push_back(a);
        }
        return out;
    }
    bool maps_into_box()const{
        for(auto B:uniform()){
            bool works=true;
            for(int i=1;i<=n;i++){
                Vector p{};
                for(int j=0;j<3;j++)p[j]=inner(g,v[i],B[j]);
                for(auto a:reduce_vec(p))if(abs(a)>4)works=false;
                if(!works)break;
            }
            if(works)return true;
        }
        return false;
    }
    set<Row> copies()const{
        set<Row> found;
        for(auto B:uniform())for(int r=0;r<3;r++)for(int s=0;s<3;s++)if(r!=s)
            for(int a:{-1,1})for(int b:{-1,1}){
                Row copy;
                for(Vec p:ck31){
                    Vector y{};
                    for(int i=0;i<3;i++)
                        y[i]=p[0]*B[r][i]+a*p[1]*B[s][i]+b*p[2]*B[3-r-s][i];
                    auto it=id.find(reduce_vec(y));
                    if(it==id.end())break;
                    copy.push_back(it->second);
                }
                if(copy.size()==31){
                    sort(copy.begin(),copy.end());
                    assert(adjacent_find(copy.begin(),copy.end())==copy.end());
                    found.insert(copy);
                }
            }
        return found;
    }
    vector<Row> symmetries()const{
        vector<Row> group;
        Vec p{0,1,2};
        do{
            for(int a:{-1,1})for(int b:{-1,1}){
                auto apply=[&](Vector w){return Vector{w[p[0]],a*w[p[1]],b*w[p[2]]};};
                bool valid=true;
                for(int i=0;i<3;i++)for(int j=0;j<3;j++){
                    Vector x{},y{};x[i]=y[j]=1;
                    if(inner(g,x,y)!=inner(g,apply(x),apply(y)))valid=false;
                }
                if(!valid)continue;
                Row r(n+1);Mask seen;
                for(int i=1;i<=n;i++){
                    r[i]=id.at(reduce_vec(apply(v[i])));
                    assert(!seen[r[i]]);seen.set(r[i]);
                }
                group.push_back(r);
            }
        }while(next_permutation(p.begin(),p.end()));
        assert(!group.empty());
        return group;
    }
    Row missed(Mask m)const{
        for(auto [i,j]:edge)assert(!m[i]||!m[j]);
        Row bad;
        for(int j=0;j<int(base.size());j++){
            auto [a,b,c]=base[j];
            if(!m[a]&&!m[b]&&!m[c])bad.push_back(j);
        }
        return bad;
    }
    Mask decode(string s)const{
        assert(!s.empty()&&4*int(s.size())<=n+3);
        Mask m;
        int k=1;
        for(auto it=s.rbegin();it!=s.rend();it++){
            char c=*it;
            int v=c>='0'&&c<='9'?c-'0':c>='a'&&c<='f'?10+c-'a':-1;
            assert(v>=0);
            for(int j=0;j<4;j++,k++)if(v&(1<<j)){assert(k<=n);m.set(k);}
        }
        return m;
    }
    void tree(const vector<string>& words,const Row& code)const{
        auto CK=copies();
        vector<Row> pending;
        for(const auto& s:words)pending.push_back(missed(decode(s)));
        size_t index=0;
        function<void(Mask)> child=[&](Mask selected){
            int j=code.at(index++);
            if(j==-1){
                Row members;
                for(int a=1;a<=n;a++)if(selected[a])members.push_back(a);
                assert(CK.count(members));
                return;
            }
            assert(0<=j&&j<int(pending.size()));
            for(int i:pending[j]){
                auto add=selected;
                for(int x:base[i])add.set(x);
                assert(add!=selected);
                if(add.count()<=31)child(add);
            }
        };
        child({});
        assert(index==code.size());
    }
    int verify(const vector<string>& marks,istream& data,int steps=-1)const{
        Rup proof;
        auto& F=proof.clauses;
        F.emplace_back();
        vector<Row> incidence(n+1);
        int k=n;
        for(auto b:base){
            int var=++k;
            F.push_back({-b[0],-b[1],-b[2],var});
            for(int i:b){
                F.push_back({-var,i});
                incidence[i].push_back(var);
            }
        }
        for(int i=1;i<=n;++i){
            Row c=incidence[i];c.push_back(-i);F.push_back(c);
            const Row& r=adj[i];
            assert(!incidence[i].empty()&&r.size()>=3);
            for(int a:r)for(int b:r)if(a<b){
                Row d{-i};
                for(int u:r)if(u!=a&&u!=b)d.push_back(u);
                F.push_back(d);
            }
        }
        vector<Row> prefix(n+1,Row(32));
        for(int i=1;i<=n;++i)for(int j=1;j<=min(i,31);++j)prefix[i][j]=++k;
        for(int i=1;i<=n;++i){
            for(int j=1;j<=min(i,31);++j){
                Row c{-i};
                if(j>1)c.push_back(-prefix[i-1][j-1]);
                c.push_back(prefix[i][j]);
                F.push_back(c);
                if(j<i)F.push_back({-prefix[i-1][j],prefix[i][j]});
            }
            if(i>31)F.push_back({-prefix[i-1][31],-i});
        }
        auto excluded=copies();
        for(auto c:excluded){
            for(auto& u:c)u=-u;
            F.push_back(c);
        }
        auto group=symmetries();
        set<Row> seen;
        for(const auto& s:marks){
            Mask m=decode(s);
            for(const auto& perm:group){
                Mask w;
                for(int i=1;i<=n;i++)if(m[i])w.set(perm[i]);
                auto row=missed(w);assert(!row.empty());
                for(auto& i:row)i+=n+1;
                if(seen.insert(row).second)F.push_back(row);
            }
        }
        proof.variables=k;
        cout<<n<<" rays, "<<excluded.size()<<" copies, "<<seen.size()<<" masks, "
            <<k<<" variables, "<<F.size()-1<<" clauses"<<endl;
        return proof.check(data,steps);
    }
};
struct Short {vector<string> words;Row code;};
static void rectangle(string path){
    ifstream f(path);assert(f);
    map<string,Short> table;
    for(int i=0;i<37+5;++i){
        string key;
        assert(f>>key&&!table.count(key));
        int a=1,b=0;
        if(i>=37)assert(f>>a>>b&&a>0&&b>0);
        auto& entry=table[key];entry.words.resize(a);entry.code.resize(b);
        for(auto& s:entry.words)assert(f>>s);
        for(auto& v:entry.code)assert(f>>v);
    }
    string more;assert(!(f>>more)&&f.eof());
    int empty=0,embedded=0,marks=0,trees=0,rups=0;
    for(Vector d:diagonals()){
        Grid g(diagonal(d));
        if(!g.n){empty++;continue;}
        auto key=label(d);
        if(table.count(key)){
            auto& a=table.at(key);
            if(a.code.empty()){
                assert(g.missed(g.decode(a.words.at(0))).empty());++marks;
            }else{
                g.tree(a.words,a.code);++trees;
            }
            table.erase(key);
        }else if(key=="1-1-2"||key=="1-2-2")++rups;
        else {assert(g.maps_into_box());++embedded;}
    }
    assert(empty==485&&embedded==4&&marks==37&&trees==5&&rups==2&&table.empty());
    cout<<"533 diagonal metrics checked. Two RUP streams required separately."<<endl;
}
static void skew(string path){
    ifstream f(path);assert(f);
    set<Gram> seen;
    int steps=0,height=0,rect=0,count=0;
    auto d=diagonals();
    for(int i=0;i<116;i++){
        int k,n,m,t;string kind;Gram q;
        assert(f>>k&&k==i);
        for(auto& v:q)assert(f>>v);
        assert(f>>n>>m>>t>>kind);
        assert(seen.insert(q).second);
        Grid g(q);
        assert(g.n==n&&int(g.edge.size())==m&&int(g.base.size())==t);
        if(kind=="D"){
            assert(!q[1]&&!q[2]&&!q[4]&&d.count({q[0],q[3],q[5]}));++rect;
        }else if(kind=="H"){
            assert(g.maps_into_box());++height;
        }else{
            int j,masks,length;
            assert(kind=="R"&&cin>>j>>masks>>length&&j==i&&masks>0&&length>0);
            vector<string> words;
            for(int k=0;k<masks;k++){
                string x;assert(cin>>x);words.push_back(x);
            }
            cout<<"Case "<<j<<" ";
            steps+=g.verify(words,cin,length);++count;
        }
    }
    string x;
    assert(!(cin>>x)&&cin.eof()&&!(f>>x)&&f.eof());
    assert(steps==41603&&height==52&&rect==11&&count==53);
    cout<<"116 terminal cases verified, "<<steps<<" oblique RUP steps"<<endl;
}
int main(int argc,char**argv){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    assert(argc==3);
    string task=argv[1],path=argv[2];
    if(task=="rect")rectangle(path);
    else if(task=="skew")skew(path);
    else{
        assert(task=="1-1-2"||task=="1-2-2");
        Vector d=task=="1-1-2"?Vector{1,1,2}:Vector{1,2,2};
        ifstream input(path);assert(input);
        string word;vector<string> words;
        while(input>>word)words.push_back(word);
        assert(input.eof());
        int steps=Grid(diagonal(d)).verify(words,cin);
        assert(steps==(task=="1-1-2"?58640:30301));
    }
}
