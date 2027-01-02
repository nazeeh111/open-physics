// Compare signed Hessian second derivatives with divided differences of
// the second-order point evaluator. The two computations share raw data.
namespace differences {
int entries=0,rejected=0;
void compare(V3 a,V3 b,V3 c,V3 predicted,I step){
    bool detects=false;
    for(int i=0;i<3;i++){
        I quotient=(a[i]-2*b[i]+c[i])/square(step);
        auto overlaps=[&](I x){return x.a<=quotient.b && quotient.a<=x.b;};
        if(!overlaps(predicted[i])){
            cerr<<"mismatch "<<i<<" divided difference "<<quotient<<" fourth-order "<<predicted[i]<<endl;
        }
        assert(overlaps(predicted[i]));
        entries++;
        if(!overlaps(-predicted[i])){rejected++;detects=true;}
    }
    assert(detects);
}

V3 values(Jet q){return {q.c,q.d,q.e};}

void check(fourth::Arc& job,fourth::Arc::Point a,bool end){
    int n=job.n;
    auto point=[&](fourth::Arc::Point sample){
        V3 x=sample.X;
        for(int i=0;i<3;i++){
            Section z(job.c,midpoint(x),false);
            Mat J=z.regular(job.c,radius(x));
            x=z.X+solve(J,z.errors(sample.s));
        }
        Section r(job.c,x);
        State p{};p.s=sample.s;
        job.base.recover(p,r,false);
        return gauge::Point(job.c,p);
    };
    I h=frac(end?-1:1,1<<18);
    auto c=job.step(a,a.s+2*h);
    assert(job.n==n+1);
    V3 prediction[3];
    for(int i=0;i<3;i++)prediction[i]=job.signed_second[i];
    auto b=job.step(a,a.s+h);
    auto x=point(a),y=point(b),z=point(c);
    for(int i=0;i<x.count;i++)compare(values(x.J[i]),values(y.J[i]),values(z.J[i]),prediction[i],h);
}

State advance(Check& job,State a,I s,int depth=0){
    assert(depth<20);
    auto split=[&](){
        auto m=advance(job,a,(a.s+s)/2,depth+1);
        return advance(job,m,s,depth+1);
    };
    if((s-a.s).abs()>frac(3,100).a)return split();
    try{return job.step(a,s);}
    catch(Divide&){return split();}
}

void arc(int family){
    fourth::Arc job(family);
    int start=entries,fail=rejected;
    auto p=job.base.startCone(job.base.vertex(false),grid[1]);
    check(job,p,false);
    // Visit radial blends and the outer polynomial away from a tip.
    for(int i=2;i<=9;i++){
        p=advance(job.base,p,grid[i]);
        if(i==4 || i==5 || i==6 || i==9)check(job,p,false);
    }
    if(family!=12){
        auto q=job.base.startCone(job.base.vertex(true),grid[19]);
        check(job,q,true);
        for(int i=18;i>=14;i--){
            q=advance(job.base,q,grid[i]);
            if(i==15 || i==14)check(job,q,true);
        }
    }
    cout<<"Family "<<family<<" checked "<<entries-start<<" signed entries, "<<rejected-fail
        <<" incompatible with sign reversal."<<endl;
}
void axis(I x){
    I w=faces[1].m[2].origin[1],h=frac(1,1<<15);
    I y=x+2*h;
    I R=lower(frac(14,100),w*(1-y))/8;
    auto q=fourth::raw(faces[1],0,w*x.hull(y),R);
    V3 pred={4*q[2][2]*square(w)/square(square(R)),
             6*q[1][3]*square(w)/square(square(R)),0};
    auto point=[&](I s){return values(gauge::Point(s,w).J[0]);};
    compare(point(x),point(x+h),point(y),pred,h);
}
}
int main(){
    init();separation();
    for(int f:{12,24,48})differences::arc(f);
    for(I x:{I(0),frac(1,4),frac(1,2),frac(2,3),frac(4,5),frac(9,10),frac(99,100)})
        differences::axis(x);
    cout<<"Axis checked 21 signed entries."<<endl;
    assert(differences::entries==132);
    cout<<"All 132 signed intervals overlap. Sign reversal fails on "<<differences::rejected<<" entries."<<endl;
}
