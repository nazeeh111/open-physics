"""Compile the existing cubic clipper with unequal periods and shape derivatives."""
from pathlib import Path
from tempfile import TemporaryDirectory
import ctypes,os,subprocess
import numpy as np

def source():
    text=Path(__file__).parent.joinpath('../lattices/poly.cpp').read_text()
    def swap(old,new,count=1):
        nonlocal text
        assert text.count(old)==count,old
        text=text.replace(old,new)
    swap('double period,','const double *period,',2)
    swap('int cols=4*n+1;', 'int cols=4*n+3;')
    swap('out+2*k*(1+4*n)','out+2*k*(3+4*n)')
    swap('const double a=period*.5;',
         'const double a[3]={period[0]*.5,period[1]*.5,period[2]*.5};')
    swap('V u=ax[k]*s,b=ax[(k+1)%3],c=u.cross(b);',
         '''V u=ax[k]*s,b=ax[(k+1)%3]*a[(k+1)%3],c=u.cross(ax[(k+1)%3])*a[(k+2)%3];
        V center=u*a[k];''')
    swap('planes.push_back({u,a,period,i});','planes.push_back({u,a[k],period[k],i});')
    for signs in ('-b-c','+b-c','+b+c','-b+c'):
        swap('(u'+signs+')*a','(center'+signs+')')
    swap('period*1.5','1.5*min({period[0],period[1],period[2]})')
    swap('d-period*nearbyint(d/period)','d-period[k]*nearbyint(d/period[k])')
    swap('p*period,t[1]+q*period,t[2]+r*period','p*period[0],t[1]+q*period[1],t[2]+r*period[2]')
    swap('a*sqrt(3.)','sqrt(a[0]*a[0]+a[1]*a[1]+a[2]*a[2])')
    swap('V u=y*c, z=P.n*factor-u;', '''V u=y*c, z=P.n*factor-u;
        // Two traceless diagonal strains act on all image displacements.
        V D=P.n*P.d;
        v[4*n+1]+=z.x*D.x-z.z*D.z;
        v[4*n+2]+=z.y*D.y-z.z*D.z;''')
    return text

def compile_kernel():
    with TemporaryDirectory(dir='.') as tmp:
        file=Path(tmp)/'box.cpp'
        output=Path(tmp)/'box.so'
        file.write_text(source())
        subprocess.run([os.environ.get('CXX','c++'),'-std=c++17','-O3','-shared','-fPIC',
                        str(file),'-o',str(output)],check=True)
        fn=ctypes.CDLL(str(output.resolve())).compute
    ptr=ctypes.c_void_p
    fn.argtypes=[ctypes.c_int,ptr,ptr,ptr,ctypes.c_int,ptr,ptr]
    fn.restype=ctypes.c_int
    return fn

class Diagram:
    def __init__(self,L,fn):
        self.length=np.linalg.norm(L,axis=1)
        self.frame=L/self.length[:,None]
        self.fn=fn
        self.fail=0
        assert np.max(abs(self.frame@self.frame.T-np.eye(3)))<1e-10

    def parameters(self,X):
        return np.r_[(X@self.frame.T).ravel(),0.,0.]

    def projected(self,u):
        a,b=u[-2:]
        scale=np.exp([a,b,-a-b])
        X=u[:-2].reshape(-1,3)*scale
        period=self.length*scale
        return np.ascontiguousarray(X),period,scale

    def physical(self,u):
        X,L,_=self.projected(u)
        return X@self.frame,L[:,None]*self.frame

    def solve(self,u):
        X,L,scale=self.projected(u)
        n=len(X);ids=np.arange(n,dtype=np.int32)
        assert abs(np.prod(L)-n)<1e-8
        h=np.zeros(n)
        result=np.empty((n,2,4*n+3))
        for it in range(14):
            code=self.fn(n,X.ctypes.data,h.ctypes.data,L.ctypes.data,n,ids.ctypes.data,result.ctypes.data)
            if code:raise ArithmeticError('clipper '+str(code))
            V,A=result[:,:,0].T
            D=result[:,:,1:-2].reshape(n,2,n,4)
            J=D[:,:,:,3]
            if np.max(abs(V-1))<1e-11:break
            h[1:]+=np.linalg.solve(J[1:,0,1:],1-V[1:])
        if np.max(abs(V-1))>=1e-10:raise ArithmeticError('volume convergence')
        multiplier=np.r_[0.,np.linalg.solve(J[1:,0,1:].T,J[:,1,1:].mean(axis=0))]
        # dA/dx - multiplier . dV/dx, with the same projection on shape.
        d=D[:,1,:,:3].mean(axis=0)-np.einsum('i,ijk->jk',multiplier,D[:,0,:,:3])
        e=result[:,1,-2:].mean(axis=0)-multiplier@result[:,0,-2:]
        return float(A.mean()),np.r_[(d*scale).ravel(),e],h

    def value(self,u):
        try:return self.solve(u)[:2]
        except (ArithmeticError,np.linalg.LinAlgError):
            self.fail+=1
            return 1e3,np.zeros_like(u)
