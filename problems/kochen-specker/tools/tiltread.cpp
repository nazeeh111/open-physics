// Independent grid reduction. Project onto a two-coordinate chart, recover
// the planar form and check the connected component containing the shared ray.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using namespace std;
#ifdef NDEBUG
#error Use assertions
#endif
using Z=long long;
using Point=array<Z,3>;
using Matrix=array<Z,6>;             // upper triangle, row by row
using Fraction=pair<Z,Z>;
using Chart=array<Z,2>;
using Line=vector<int>;
constexpr int maxr=289;
constexpr int h=4;
constexpr int width=2*h*h;
constexpr int limit=width*2+1;
static Z ip(Point a,Point b){return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];}
static Point action(Matrix a,Point v){
    auto [x,y,z]=v;
    return {x*a[0]+y*a[1]+z*a[2],x*a[1]+y*a[3]+z*a[4],x*a[2]+y*a[4]+z*a[5]};
}
static Point minors(Point a,Point b){
    return {a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]};
}
static Point primitive(Point p){
    Z d=gcd(gcd(p[0],p[1]),p[2]);assert(d);
    for(auto x:p)if(x){if(x<0)d=-d;break;}
    return {p[0]/d,p[1]/d,p[2]/d};
}
static Fraction rational(Z a,Z b){
    assert(a>0&&b>0);Z d=gcd(a,b);
    return {a/d,b/d};
}
static vector<Point> points,normal;
static vector<Line> on,through;
static int plane[maxr][maxr],location[limit][limit][limit];
static int lookup(Point p){
    if(abs(p[0])>width||abs(p[1])>width||abs(p[2])>width)return -1;
    return location[p[0]+width][p[1]+width][p[2]+width]-1;
}
static void prepare(){
    set<Point> directions,pencils;
    for(int x=-h;x<=h;x++)for(int y=-h;y<=h;y++)for(int z=-h;z<=h;z++){
        if(x||y||z)directions.insert(primitive({x,y,z}));
    }
    assert(directions.size()==maxr);
    points.assign(directions.begin(),directions.end());
    reverse(points.begin(),points.end());
    for(auto x:points)for(auto y:points)if(x<y)pencils.insert(primitive(minors(x,y)));
    through.resize(maxr);
    for(auto n:pencils){
        Line row;
        for(int i=0;i<maxr;++i)if(!ip(n,points[i]))row.push_back(i);
        if(row.size()<3)continue;
        normal.push_back(n);on.push_back(row);
        auto [a,b,c]=n;
        assert(abs(a)<=width&&abs(b)<=width&&abs(c)<=width);
        location[a+width][b+width][c+width]=int(on.size());
        for(int i:row){
            through[i].push_back(int(on.size())-1);
            for(int j:row)if(i!=j)plane[i][j]=int(on.size());
        }
    }
}
// The last two entries give independent signs and p ranges over all six
// permutations. The omitted simultaneous sign acts trivially on rays.
struct Transform {
    int index[3],sign[3];
    Point image(Point v)const{
        return primitive({v[index[0]]*sign[0],v[index[1]]*sign[1],v[index[2]]*sign[2]});
    }
    Matrix image(Matrix G)const{
        Z a[3][3]={{G[0],G[1],G[2]},{G[1],G[3],G[4]},{G[2],G[4],G[5]}};
        int r=0;
        Matrix T;
        for(int i=0;i<3;i++)for(int j=i;j<3;j++)T[r++]=a[index[i]][index[j]]*sign[i]*sign[j];
        return T;
    }
};
static vector<Transform> changes;
static set<Matrix> survivors;
static long long examined=0,closed=0,painted=0,large=0;
struct Component {
    // A normal that has fewer than three neighbours is stored as -1.
    int pole[maxr],seen[maxr]{};
    Line component;
    Matrix g;
    vector<array<int,3>> triangles;
    bool colour(array<signed char,maxr> state)const{
        int best=4;
        array<int,3> choice{};
        for(auto b:triangles){
            int left=0;
            bool satisfied=false;
            for(int i:b){
                if(state[i]==1){satisfied=true;break;}
                if(!state[i])left++;
            }
            if(satisfied)continue;
            if(!left)return false;
            if(left<best){choice=b;best=left;}
        }
        if(best==4)return true;
        for(int i:choice)if(!state[i]){
            auto next=state;
            next[i]=1;
            for(int j:on[pole[i]]){
                assert(next[j]!=1);
                next[j]=-1;
            }
            if(colour(next))return true;
        }
        return false;
    }
    void add(int i){
        if(seen[i])return;
        seen[i]=1;
        pole[i]=lookup(primitive(action(g,points[i])));
        if(pole[i]>=0)component.push_back(i);
    }
    bool viable(int i)const{
        int deg=0;bool tri=false;
        for(int j:on[pole[i]])if(pole[j]>=0){
            ++deg;
            if(!tri){
                // The common perpendicular is uniquely determined by
                // the intersection of the polar lines.
                auto n=primitive(minors(normal[pole[i]],normal[pole[j]]));
                for(int x:on[pole[i]])if(pole[x]>=0&&n==points[x]){
                    tri=true;
                    break;
                }
            }
        }
        return tri&&deg>=3;
    }
    void check(Matrix m,int root,int line){
        ++examined;
        g=m;
        component.clear();
        triangles.clear();
        fill(seen,seen+maxr,0);
        add(root);assert(pole[root]==line);
        for(size_t k=0;k<component.size();k++){
            int i=component[k];
            for(int j:on[pole[i]])add(j);
        }
        bool changed=true;
        while(changed){
            changed=false;
            for(int i:component)if(pole[i]>=0&&!viable(i)){
                if(i==root){++closed;return;}
                pole[i]=-1;changed=true;
            }
        }
        ++large;
        for(int i:component)if(pole[i]>=0)
            for(int j:on[pole[i]])if(j>i&&pole[j]>=0)
                for(int k:on[pole[i]])if(k>j&&pole[k]>=0&&!ip(normal[pole[j]],points[k]))
                    triangles.push_back({i,j,k});
        if(colour({})){++painted;return;}
        Matrix best=m;
        for(auto t:changes)best=min(best,t.image(m));
        survivors.insert(best);
    }
};
static Component test;
using Pool=vector<Fraction>;
struct Pencil {
    int axis,i,j;
    Point a,x,project[2];
    Z delta;
    Line pts;
    Chart restrict_to(Point v)const{return {v[i],v[j]};}
    // v and its mate are on the same line. If w is another neighbour of
    // the mate, the polar line of w certifies the required scale for v.
    Pool factors(int vert,int mate)const{
        Pool res;
        Point v=points[vert];
        int b=v[i]?0:1;
        Z r=restrict_to(v)[b];assert(r);
        for(int idx:on[plane[axis][vert]-1])if(idx!=axis&&idx!=vert){
            Point w=points[idx];
            Z gain=ip(a,w)*r,p=ip(project[b],w);assert(gain&&p);
            for(int t:through[mate]){
                Z top=ip(normal[t],v)*gain;
                Z bottom=ip(normal[t],x)*p;
                if(top&&bottom&&((top>0)==(bottom>0)))res.push_back(rational(abs(top),abs(bottom)));
            }
        }
        sort(res.begin(),res.end());
        res.erase(unique(res.begin(),res.end()),res.end());
        return res;
    }
    Point relation(int b,int c)const{
        auto [r,s]=restrict_to(points[pts[b]]);
        auto [t,u]=restrict_to(points[pts[c]]);
        return {r*t,r*u+s*t,s*u};
    }
    static Z bilinear(Point h2,Chart r,Chart s){
        return h2[0]*r[0]*s[0]+h2[1]*(r[0]*s[1]+r[1]*s[0])+h2[2]*r[1]*s[1];
    }
    Matrix lift(Point H,Z p,Z q)const{
        Matrix g;
        int k=0;Z common=0;
        for(int b=0;b<3;b++)for(int c=b;c<3;c++){
            Chart u={project[0][b],project[1][b]},v={project[0][c],project[1][c]};
            g[k]=q*a[b]*a[c]+p*bilinear(H,u,v);
            common=gcd(common,g[k]);++k;
        }
        assert(g[0]>0&&common>0);
        for(auto& z:g)z/=common;
        return g;
    }
    void run(int root,int id){
        axis=root;
        a=normal[id];x=points[root];delta=ip(a,x);assert(delta);
        int b=0;while(!a[b])++b;
        i=(b+1)%3;j=(b+2)%3;
        for(int u=0;u<3;u++){
            project[0][u]=(i==u?delta:0)-x[i]*a[u];
            project[1][u]=(j==u?delta:0)-x[j]*a[u];
        }
        pts.clear();
        for(int v:on[id])if(plane[root][v])pts.push_back(v);
        const int n=int(pts.size());
        if(n<4)return;
        vector<vector<Pool>> data(n,vector<Pool>(n));
        for(int u=0;u<n;u++)for(int v=0;v<n;v++)if(u!=v)data[u][v]=factors(pts[u],pts[v]);
        auto try_pair=[&](int r,int s,int t,int u){
            Point h2=minors(relation(r,s),relation(t,u));
            if(h2[0]*h2[2]<=h2[1]*h2[1])return;
            h2=primitive(h2);
            assert(h2[0]>0);
            int order[4]={r,s,t,u};
            const Pool* options[4]={&data[r][s],&data[s][r],&data[t][u],&data[u][t]};
            Z scale[4];
            for(int k=0;k<4;k++){
                Chart v=restrict_to(points[pts[order[k]]]);
                scale[k]=bilinear(h2,v,v);assert(scale[k]>0);
                if(options[k]->size()<options[0]->size()){
                    swap(options[k],options[0]);swap(scale[k],scale[0]);
                }
            }
            for(auto [b,d]:*options[0]){
                auto [p,q]=rational(b,d*scale[0]);
                bool good=true;
                for(int k=1;k<4;k++)if(!binary_search(options[k]->begin(),options[k]->end(),rational(p*scale[k],q))){
                    good=false;break;
                }
                if(good){
                    Matrix m=lift(h2,p,q);
                    assert(ip(action(m,points[pts[r]]),points[pts[s]])==0);
                    assert(ip(action(m,points[pts[t]]),points[pts[u]])==0);
                    test.check(m,root,id);
                }
            }
        };
        for(int u=0;u<n;u++)for(int v=u+1;v<n;v++)for(int w=v+1;w<n;w++)for(int z=w+1;z<n;z++){
            try_pair(u,v,w,z);try_pair(u,w,v,z);try_pair(u,z,v,w);
        }
    }
};
int main(int argc,char**argv){
    assert(argc==2);
    prepare();
    for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i!=j)
        for(int s:{1,-1})for(int t:{1,-1})changes.push_back({{i,j,3-i-j},{1,s,t}});
    Pencil pencil;
    for(int id=0;id<maxr;id++){
        Point x=points[id];
        if(!(x[0]>=0&&x[0]<=x[1]&&x[1]<=x[2]))continue;
        for(int k=0;k<int(normal.size());k++)if(on[k].size()>=4&&ip(x,normal[k])){
            bool skip=false;
            for(auto a:changes)if(a.image(x)==x&&a.image(normal[k])>normal[k]){
                skip=true;break;
            }
            if(!skip)pencil.run(id,k);
        }
        cout<<"Shared ray "<<x[0]<<' '<<x[1]<<' '<<x[2]<<" candidates "<<examined
            <<" removed "<<closed<<" marked "<<painted<<" remaining classes "<<survivors.size()<<endl;
    }
    assert(examined==3349407&&large+closed==examined);
    ifstream list(argv[1]);assert(list);
    set<Matrix> given;
    for(int k=0;k<116;k++){
        int j,n,e,t;Matrix g;string mode;
        assert(list>>j&&j==k);
        for(auto& u:g)assert(list>>u);
        assert(list>>n>>e>>t>>mode);
        assert(given.insert(g).second);
    }
    string more;assert(!(list>>more)&&list.eof());
    assert(given==survivors);
    cout<<"All 116 surviving classes verified independently"<<endl;
}
