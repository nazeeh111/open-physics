// Independent integer evaluation of the Lean interval formulas.
// No floating point values, optimization, or external arithmetic libraries.
// Compile as C++17. An overflow terminates that test with no certificate.
#pragma once
#include <algorithm>
#include <array>
#include <cstdint>
#include <limits>
#include <stdexcept>

namespace readback {
using Z = int64_t;
using Wide = __int128;
constexpr Z unit = Z(1) << 43;
constexpr Z cap = std::numeric_limits<Z>::max();
static_assert(sizeof(Wide)==16 && sizeof(Z)==8);
inline void require(bool ok, const char* reason) {
    if (!ok) throw std::runtime_error(reason);
}
inline Z exact(Wide n) {
    require(-Wide(cap) <= n && n <= cap, "integer outside representable range");
    return Z(n);
}
inline Z ab(Z n) {
    require(n != std::numeric_limits<Z>::min(), "negative endpoint");
    return n < 0 ? -n : n;
}
inline Z floorQ(Wide n, Z d) {
    require(d > 0, "divisor");
    return exact(n < 0 ? -((-n + d - 1) / d) : n / d);
}
inline Z mulQ(Z n, Z d) { return floorQ(Wide(n)*unit,d); }
struct I {
    Z a, b;
    explicit I(Z l=0, Z h=0): a(l), b(h) {
        require(l <= h && l >= -cap,"interval");
    }
    static I point(Z x) {return I(x,x);}
    static I frac(Z n, Z d) {
        require(n >= -cap, "input integer");
        return I(mulQ(n,d),-mulQ(-n,d));
    }
    static I sym(Z h) {return I(-h,h);}
    Z absmax() const {return std::max(-a,b);}
    Z mid() const {return floorQ(Wide(a)+b,2);}
    I half(bool right) const {return right ? I(mid(),b) : I(a,mid());}
    I operator-() const {return I(-b,-a);}
    I operator+(I v) const {return I(exact(Wide(a)+v.a),exact(Wide(b)+v.b));}
    I operator-(I v) const {return *this + (-v);}
    I operator*(I v) const {
        std::array<Wide,4> pairs{{Wide(a)*v.a,Wide(b)*v.a,Wide(a)*v.b,Wide(b)*v.b}};
        auto it=std::minmax_element(pairs.begin(),pairs.end());
        return I(floorQ(*it.first,unit),-floorQ(-*it.second,unit));
    }
    I over(Z d) const {return I(mulQ(a,d),-mulQ(-b,d));}
    bool positive() const {return a>=0;}
};

// Indices in the quadratic part are xx, xy, yy, xz, yz, zz.
struct J {
    std::array<Z,10> c{};
    I rem;
    explicit J(I r=I()) {
        c[0]=r.mid();
        rem=r-I::point(c[0]);
    }
    static J point(Z x) {return J(I::point(x));}
    static J frac(Z n,Z d) {return J(I::frac(n,d));}
    static J var(I x, int i) {
        J z;
        z.c[0]=x.mid();
        z.c.at(i)=(x-I::point(z.c[0])).absmax();
        return z;
    }
    Wide norm(int i,int j) const {
        Wide t=0;
        while(i<j)t+=ab(c[i++]);
        return t;
    }
    I range() const {
        Wide t=norm(1,4)+ab(c[5])+ab(c[7])+ab(c[8]);
        Wide l=c[0]-t, u=c[0]+t;
        for(int i : {4,6,9}) {
            if(c[i]<0)l+=c[i]; else u+=c[i];
        }
        return I(exact(l+rem.a),exact(u+rem.b));
    }
    bool positive() const {return range().positive();}
    J operator-() const {
        J z;
        for(int i=0;i<10;i++)z.c[i]=-c[i];
        z.rem=-rem;
        return z;
    }
    J operator+(const J& b) const {
        J z;
        for(int i=0;i<10;i++)z.c[i]=exact(Wide(c[i])+b.c[i]);
        z.rem=rem+b.rem;
        return z;
    }
    J operator-(const J& b) const {return *this + (-b);}
    J operator*(const J& b) const {
        const Wide l=norm(1,4),q=norm(4,10),s=ab(c[0])+l+q,r=rem.absmax();
        const Wide L=b.norm(1,4),Q=b.norm(4,10),S=ab(b.c[0])+L+Q,R=b.rem.absmax();
        // Each raw coefficient and the sum of discarded absolute products
        // is bounded by (s+r)*(S+R) < 2^126. The 5*unit allowance still fits.
        require(s+r<=cap && S+R<=cap,"product norm");
        auto round=[](Wide t){return floorQ(t+unit/2,unit);};
        J z;
        z.c[0]=round(Wide(c[0])*b.c[0]);
        auto linear=[&](int j){
            return Wide(c[j])*b.c[0]+Wide(c[0])*b.c[j];
        };
        int k=4;
        for(int j=1;j<=3;j++){
            z.c[j]=round(linear(j));
            for(int i=1;i<=j;i++){
                Wide t=linear(k)+Wide(c[i])*b.c[j];
                if(i!=j)t+=Wide(c[j])*b.c[i];
                z.c[k++]=round(t);
            }
        }
        const Wide lost=l*Q+q*(L+Q)+s*R+(S+R)*r+5*unit;
        z.rem=I::sym(-floorQ(-lost,unit));
        return z;
    }
    J widen(I err) const {
        J z=*this;
        z.rem=z.rem+I(0,err.b);
        return z;
    }
};
inline J sq(const J& a){return a*a;}
inline J integer(Z n){return J::point(exact(Wide(n)*unit));}
inline const J one=integer(1),two=integer(2),discount=J::frac(79,100);
inline I power(Z a,int n) {
    I z=I::point(unit);
    for(int j=0;j<n;j++)z=z*I::point(a);
    return z;
}
inline I slope_tail(Z a,int n) {
    Z d=exact(Wide(unit)-a);
    I u=I::point(exact(Wide(n)*unit))+I::point(unit).over(d);
    return (power(a,std::max(0,n-1))*u).over(d);
}
} // namespace readback
