// Finite matrix tests for the two perturbations and the three comparison systems.
// All indices in this file start at zero.
#pragma once
#include "disk.hpp"
namespace certificates {
constexpr Z mesh=100000000,den=100000000000;
using A=array<J,7>;
using B=array<array<J,9>,9>;
using Three=array<array<J,3>,3>;
struct Spec{Z d=0,s=0;};
struct Atom{
    string tag;
    Spec x,z;                  // Spectral centers and enlargement (B)
    Z endpoint=0;              // Spectral center for V (U,T)
    array<R,29> coefficients;
};
using Data=vector<Atom>;
int failure;
bool accept(J a,int id) {
    if(a.range().l>=0)return true;
    failure=id;return false;
}
// Bernstein controls of a quadratic jet on the square.
R control(const J& a,int i,int j){
    must(a.d[2]==0&&a.h[3]==0&&a.h[4]==0&&a.h[5]==0,"unexpected third variable");
    return pt(a.a+i*a.d[0]+j*a.d[1]+(i?1:-1)*a.h[0]+i*j*a.h[1]+(j?1:-1)*a.h[2])+a.rem;
}
bool nonnegative(const J& a,int id){
    if(a.range().l>=0)return true;
    for(int i=-1;i<=1;i++)for(int j=-1;j<=1;j++)
        if(control(a,i,j).l<0){failure=id;return false;}
    return true;
}
bool pd(const B& x,int n,int id){
    // Each underlying symmetric matrix belongs to the convex hull
    // of nine interval matrices. Range-test by Schur complementation.
    for(int k=-1;k<=1;k++)for(int j=-1;j<=1;j++){
        R m[9][9];
        for(int a=0;a<n;a++)for(int b=0;b<=a;b++)m[a][b]=m[b][a]=control(x[a][b],k,j);
        for(int r=0;r<n;r++){
            int p=r;
            for(int i=r+1;i<n;i++)if(m[i][i].l>m[p][p].l)p=i;
            if(m[p][p].l<=0){failure=id*10+r;return false;}
            if(p!=r){
                for(int i=r;i<n;i++)swap(m[r][i],m[p][i]);
                for(int i=r;i<n;i++)swap(m[i][r],m[i][p]);
            }
            for(int i=r+1;i<n;i++){
                R f=m[i][r]/m[r][r];
                for(int a=r+1;a<=i;a++)m[a][i]=m[i][a]=m[i][a]-f*m[a][r];
            }
        }
    }
    return true;
}
void addSym(B& q,int i,int j,J val){
    q[i][j]=q[i][j]+val;
    if(i!=j)q[j][i]=q[j][i]+val;
}
// j, l and upper triangle of W_0. V initially represents W_1.
// After both Schur tests V contains the indicated cross correction.
struct Moment{
    A j,l;
    Three W,V;
    explicit Moment(const J* p){
        for(int i=0;i<3;i++){j[i]=p[i];l[i]=p[i+3];}
        int n=6;for(int i=0;i<3;i++)for(int k=i;k<3;k++)W[i][k]=W[k][i]=p[n++];
    }
    bool bound(J h,J first,int id){
        for(int sign:{1,-1}){
            B m;
            for(int i=0;i<3;i++){
                for(int k=0;k<3;k++)m[i][k]=W[i][k]+V[i][k]*sign;
                m[i][3]=m[3][i]=j[i];m[i][4]=m[4][i]=l[i];
            }
            m[3][3]=h*rat(45,11);
            m[3][4]=m[4][3]=h*rat(-sign*45,11);
            m[4][4]=h*rat(675,44);
            if(!pd(m,5,id+(sign>0)))return false;
        }
        for(int i=0;i<3;i++)for(int k=0;k<3;k++)
            V[i][k]=first*V[i][k]+((!i?j[k]:J(0))+(!k?j[i]:J(0)))/3;
        return true;
    }
};
pair<J,J> curvature(J x){
    J t=sq(x);
    R r=pt(t.range().mag());
    int n=support::terms(r);
    J d,e;
    for(int i=n-1;i>=0;i--){
        R b=rat(1,2*i+3);
        d=d*t+J(b);
        e=e*t+J(b/3-rat(1,2*i+5));
    }
    R err=ipow(r,n)/(one-r);
    d.rem=d.rem+R(0,err.r);e.rem=e.rem+R(-err.r,0);
    return {d,x*e};
}


constexpr int pairs[29][2]={
    {0,0},{1,1},{0,1},{0,2},{1,3},{2,2},{3,3},{0,4},{1,4},{4,4},
    {0,0},{0,1},{0,2},{0,3},{0,4},{1,1},{1,2},{1,3},{1,4},{2,2},
    {2,3},{2,4},{3,3},{3,4},{4,4},{0,5},{0,6},{1,5},{1,6}};
constexpr int sw[7]={1,0,3,2,4,6,5};
// Parameters denote the certified interval [-1-d-s,1-d+s].
J ratio(J w,Z lower,Z upper,Spec sp){
    Z d=sp.d,s=sp.s,b=Z(W(d)*mesh/(mesh+s));
    must(lower>=b||upper<=b,"split at pivot");
    // Move the switch by at most 1/mesh, shrinking the scale to compensate.
    R f=rat(mesh+s,mesh);
    Z cap=W(d)*mesh==W(b)*(mesh+s)?mesh:mesh-50;
    f=f*rat(cap,mesh);
    R lo=f*rat(mesh+b,mesh),hi=f*rat(mesh-b,mesh);
    for(int i:{-1,1})must(W(mesh+s)*cap*(mesh+i*b)<=W(mesh)*mesh*(mesh+s+i*d),"invalid spectral scale");
    return lower>=b?J(lo)/(J(1)+w):J(hi)/(J(1)-w);
}
constexpr int pos[8][2]={{0,0},{1,1},{0,1},{1,3},{3,3},{0,4},{1,4},{4,4}};
constexpr int neg[14][2]={{0,0},{0,1},{0,3},{0,4},{1,1},{1,2},{1,3},{1,4},{3,3},{3,4},{4,4},{0,6},{1,5},{1,6}};
constexpr int dega[7]={1,0,2,0,1,2,1};
constexpr int degb[7]={0,1,0,2,1,1,2};
// B uses both orders, U permits an unbounded first score, and
// T uses the second order and the one-coordinate loss bound.
struct Proof {
    vector<J> y;
    J x,z;
    Z u,v,t,r;
    Proof(J a,J b,Z l,Z h,Z k,Z m,vector<J> g)
        :y(std::move(g)),x(a),z(b),u(l),v(h),t(k),r(m){}
    bool bounded(const Data& atoms)const{
        failure=0;must(y.size()==2*atoms.size()+54,"wrong trial dimensions");
        B Q,D;
        int m=0;
        for(const auto& atom:atoms)for(int k:{0,1}){
            J a=ratio(x,u,v,k?atom.z:atom.x),b=ratio(z,t,r,k?atom.x:atom.z);
            J s[7]={a,b,sq(a),sq(b),a*b,sq(a)*b,a*sq(b)};
            J h=y[m++];
            // Weights are nonnegative by the corner tests.
            for(int j=0;j<29;j++){
                int l=pairs[j][0],n=pairs[j][1];
                if(k){l=sw[l];n=sw[n];}
                addSym(j<10?Q:D,l,n,(j<10?-h:h)*s[l]*s[n]*atom.coefficients[j]);
            }
        }
        auto p=y.data()+m;
        J h=p[0],k=J(2)-h;
        if(!accept(h,1)||!accept(k,2))return false;
        for(int l=2;l<6;l++)if(!nonnegative(p[l],1+l))return false;
        J M[2][7];
        J K=sq((J(1)+x)*(J(1)+z))*rat(9,4);
        vector<support::Model> models;
        for(int l:{0,1}){
            const J* d=p+6+24*l;
            J w=l?k:h,X=l?z:x,Z=l?x:z;
            Moment trial(d);
            auto& V=trial.V;
            V[0][0]=d[12];V[0][1]=V[1][0]=d[13];V[0][2]=V[2][0]=d[14];
            V[1][1]=d[15];V[1][2]=V[2][1]=d[16];
            if(!trial.bound(w,J(1),10+2*l))return false;
            auto [D0,E0]=curvature(Z);
            J p1=d[17],p2=d[18],mu=d[19],nu=d[20],P=d[21],Y=d[22],U=d[23];
            models.emplace_back(X,Z,w,p2/Z,P/sq(Z),Y/sq(Z),U/sq(Z));
            models.back().free_linear(p1/Z);
            int i=l,j=1-l;
            J g=p[2+l],be=p[4+l];
            int ix[3]={i,j,4};
            for(int a=0;a<3;a++)for(int b=0;b<3;b++){
                J& entry=Q[ix[a]][ix[b]];
                entry=entry-c*(trial.W[a][b]+Z*V[a][b]);
            }
            addSym(Q,i,i,P-g*(J(1)-sq(X))-K*be);
            addSym(Q,j,j,w-2*mu);
            addSym(Q,i,i+2,Y/2+g*X);
            addSym(Q,j,j+2,-nu);
            addSym(Q,i+2,i+2,U+g);
            addSym(Q,4,4,-be);
            addSym(D,i,i,K*be);
            addSym(D,4,4,sq(X)*be);
            addSym(D,4,5+i,X*be);
            addSym(D,5+i,5+i,be);
            M[l][i]=-p1;M[l][j]=w-mu;
            M[l][i+2]=-p2+c*V[0][0]/2;
            M[l][j+2]=-nu+c*V[1][1]/2;
            M[l][4]=c*V[0][1];M[l][5+i]=c*V[0][2];M[l][5+j]=c*V[1][2];
            for(int a=0;a<3;a++){
                J& o=M[l][ix[a]];
                o=o+c*X*(D0*(trial.j[a]-(a?J(0):w*Z))+E0*trial.l[a]);
            }
        }
        // Retain a strict measured-variance term.
        for(int j:{0,1})Q[j][j]=Q[j][j]-J(rat(1,100000000));
        if(!pd(Q,5,15))return false;
        B G;
        for(int i=0;i<7;i++){
            for(int j=0;j<7;j++)G[i][j]=Q[i][j]+D[i][j];
            for(int l=0;l<2;l++)G[i][7+l]=G[7+l][i]=M[l][i];
        }
        G[7][7]=h;G[8][8]=k;
        if(!pd(G,9,16))return false;
        for(int l:{0,1}){
            failure=17+l;
            if(!support::check(models[l],14))return false;
        }
        failure=0;return true;
    }
    void unbounded_comparison(const Data& atoms,B& N,B& D,J& mixed,int& m,bool tail)const{
        for(const auto& atom:atoms){
            if(tail)must(atom.coefficients[13].zero()&&atom.coefficients[20].zero(),
                         "forbidden tail coordinate");
            Z a=atom.endpoint;
            must(a>=0&&a<mesh&&(t>=a||r<=a),"split at spectral endpoint");
            R b=rat(a,mesh);
            J scale=t>=a?J(one+b)/(J(1)+z):J(one-b)/(J(1)-z);
            array<J,5> power={J(1),scale,sq(scale),sq(scale)*scale,sq(sq(scale))};
            auto add=[&](B& a,int i,int j,int k){
                addSym(a,i,j,y[m+dega[i]+dega[j]]*power[degb[i]+degb[j]]*atom.coefficients[k]);
            };
            for(int k=0;k<8;k++)add(N,pos[k][0],pos[k][1],k);
            for(int k=0;k<14;k++)add(D,neg[k][0],neg[k][1],8+k);
            mixed=mixed+y[m+2]*power[2]*atom.coefficients[22];
            m+=3;
        }
    }
    bool scaled(const Data& atoms)const{
        failure=0;
        must(y.size()==3*atoms.size()+47,"wrong trial dimensions");
        B N,D;
        J mixed;
        int m=0;
        unbounded_comparison(atoms,N,D,mixed,m,false);
        auto v=y.data()+m;
        J h=v[0],k=J(2)-h,f=v[2],lam=v[3],kap=v[4],beta=v[6],g2=v[7];
        if(!accept(h,1)||!accept(k,2)||!accept(lam,3)||!accept(kap,4)||
             !accept(beta,6)||!accept(g2,7)||!accept(mixed,8))return false;
        J overlap=sq((J(1)+x)*(J(1)+z));
        J budget=h*2/3-mixed*(J(1)+x*2/3+sq(x))-beta*overlap*3/2;
        if(!nonnegative(budget,9))return false;
        auto [d,e]=curvature(z);
        auto [dx,ex]=curvature(x);
        J mu=v[39],nu=v[40],p2v=v[41],mr=v[42],r2=v[43],r2v=v[44],r3v=v[45],r4v=v[46];
        Moment a(v+8),b(v+23);
        a.V[0][0]=v[20];a.V[0][1]=a.V[1][0]=v[21];
        a.V[0][2]=a.V[2][0]=D[1][5]/c-a.j[2]/3;a.V[1][1]=v[22];
        b.V[0][0]=v[35];b.V[0][1]=b.V[1][0]=v[36];
        b.V[2][0]=b.V[0][2]=v[37];b.V[1][1]=v[38];
        if(!a.bound(h,J(1),10)||!b.bound(k,x,12))return false;
        J p2=a.V[0][0]*c/2-D[1][2];
        support::Model first(x,z,h,p2/z,p2v/sq(z),c*v[38]/sq(z),J(0));
        support::Model second(z,x,k,r2,r2v,r3v,r4v);
        J p1=p2+h*z*first.c0.w;
        J r1=z*(r2+k*second.c0.w);
        A T,M;
        T[0]=c*(d*(a.j[0]-h*z)+e*a.l[0])-p1;
        T[1]=c*(d*a.j[1]+e*a.l[1])-mu;
        T[2]=D[1][2];T[3]=c*a.V[1][1]/2-nu;
        T[4]=c*(d*a.j[2]+e*a.l[2]+a.V[0][1]);T[5]=D[1][5];
        M[0]=k-mr+c*z*(dx*b.j[1]+ex*b.l[1]);
        M[1]=c*z*(dx*(b.j[0]-k)+ex*b.l[0])-r1;
        M[3]=c*b.V[0][0]/2-r2;
        M[4]=c*(z*(dx*b.j[2]+ex*b.l[2])+b.V[0][1]);
        M[6]=c*b.V[0][2];
        A K,E;
        K[0]=T[2];K[1]=f;K[4]=T[5];
        E[0]=T[0]-K[0];E[1]=T[1]-f;E[3]=T[3];E[4]=T[4]-f-K[4];
        J w1=K[0]-z*K[4],w2=x*(f-K[4]),w3=x*(z*K[4]-K[0]-z*f);
        for(int i:{1,-1})for(int j:{1,-1})for(int l:{1,-1})
            if(!nonnegative(kap*lam-sq(K[4]+i*w1+j*w2+l*w3),14))return false;
        B Z;
        Z[0][0]=p2v+k-2*mr-kap*9/4;
        Z[1][1]=r2v-2*mu-g2*(J(1)-sq(z));
        Z[1][3]=Z[3][1]=r3v/2-nu+g2*z;
        Z[3][3]=r4v+g2;Z[4][4]=-beta;
        for(int i=0;i<2;i++)Z[i][i]=Z[i][i]-J(rat(1,100000000));
        const int p[3]={0,1,4},q[3]={1,0,4};
        for(int i=0;i<3;i++)for(int j=0;j<3;j++){
            auto& l=Z[p[i]][p[j]];l=l-c*(a.W[i][j]+z*a.V[i][j]);
            auto& r=Z[q[i]][q[j]];r=r-c*(b.W[i][j]+b.V[i][j]);
        }
        B Q,G;
        for(int i=0;i<5;i++)for(int j=0;j<5;j++)Z[i][j]=Z[i][j]-N[i][j];
        for(int i=0;i<7;i++) {
            // The two mixed cubic entries are matched by construction.
            D[1][i]=D[1][i]-T[i];D[i][1]=D[i][1]-T[i];
        }
        D[0][0]=D[0][0]+kap*9/4;

        D[4][4]=D[4][4]+sq(z)*beta;
        D[4][6]=D[4][6]+z*beta;D[6][4]=D[4][6];
        D[6][6]=beta;
        const int index[5]={0,1,3,4,6};
        for(int i=0;i<5;i++){
            int l=index[i];
            for(int j=0;j<5;j++){
                int r=index[j];
                G[i][j]=Z[l][r]+D[l][r];
                if(i<4&&j<4)Q[i][j]=Z[l][r];
            }
            if(i<4)Q[4][i]=Q[i][4]=K[l];
            G[5][i]=G[i][5]=K[l];
            G[6][i]=G[i][6]=x*E[l];
            G[7][i]=G[i][7]=M[l];
        }
        Q[4][4]=lam;G[5][5]=lam;G[6][6]=h-lam;G[7][7]=k;
        // Congruence by diag(1,x,1,1,1), continued at zero.
        for(int i=0;i<5;i++){
            Q[1][i]=Q[1][i]*x;
            Q[i][1]=Q[i][1]*x;
        }
        Q[1][1]=Q[1][1]+budget*3/2;
        if(!pd(Q,5,15)||!pd(G,8,16))return false;
        {
            failure=17;if(!support::check(first,13))return false;
            failure=18;if(!support::check(second,13))return false;
        }
        failure=0;return true;
    }
    bool tail(const Data& atoms)const{
        failure=0;
        must(y.size()==3*atoms.size()+24,"wrong trial dimensions");
        B N,D;
        J mixed;
        int m=0;
        unbounded_comparison(atoms,N,D,mixed,m,true);
        auto v=y.data()+m;
        J sk=v[1],beta=v[2],g2=v[3];
        if(!accept(sk,2)||!accept(beta,3)||!accept(g2,4)||!accept(mixed,5))return false;
        J overlap=sq((J(1)+x)*(J(1)+z));
        J h=(mixed*(J(1)+x*2/3+sq(x))+beta*overlap*3/2+sq(x)*sk)*3/2;
        auto [dx,ex]=curvature(x);
        J mr=v[19],r2=v[20],P=v[21],Y=v[22],F=v[23];
        Moment b(v+4);
        b.V[0][0]=v[16];b.V[0][1]=b.V[1][0]=v[17];b.V[0][2]=b.V[2][0]=v[18];
        if(!b.bound(J(1),x,12))return false;
        support::Model second(z,x,J(1),r2,P,Y,F);
        J r1=z*(r2+second.c0.w);
        A M;
        M[0]=J(1)-mr+c*z*(dx*b.j[1]+ex*b.l[1]);
        M[1]=c*z*(dx*(b.j[0]-J(1))+ex*b.l[0])-r1;
        M[3]=c*b.V[0][0]/2-r2;
        M[4]=c*(z*(dx*b.j[2]+ex*b.l[2])+b.V[0][1]);
        M[6]=c*b.V[0][2];
        B Z;
        Z[0][0]=J(1)-2*mr-rat(214,1000)*h-J(rat(1,1000000));
        Z[1][1]=P+sk*3/2-g2*(J(1)-sq(z))-J(rat(1,1000000));
        Z[1][3]=Z[3][1]=Y/2+g2*z;
        Z[3][3]=F+g2;Z[4][4]=-beta;
        const int q[3]={1,0,4};
        for(int i=0;i<3;i++)for(int j=0;j<3;j++){
            auto& r=Z[q[i]][q[j]];r=r-c*(b.W[i][j]+b.V[i][j]);
        }
        B Q,G;
        for(int i=0;i<5;i++)for(int j=0;j<5;j++)Z[i][j]=Z[i][j]-N[i][j];
        D[1][1]=D[1][1]-sk*3/2;
        D[4][4]=D[4][4]+sq(z)*beta;
        D[4][6]=D[4][6]+z*beta;D[6][4]=D[4][6];
        D[6][6]=beta;
        const int index[5]={0,1,3,4,6};
        for(int i=0;i<5;i++){
            int l=index[i];
            for(int j=0;j<5;j++){
                int r=index[j];
                G[i][j]=Z[l][r]+D[l][r];
                if(i<4&&j<4)Q[i][j]=Z[l][r];
            }
            G[5][i]=G[i][5]=M[l];
        }
        G[5][5]=1;
        if(!pd(Q,4,15)||!pd(G,6,16))return false;
        {
            failure=18;
            if(!support::check(second,15))return false;
        }
        failure=0;return true;
    }
};
} // namespace certificates
