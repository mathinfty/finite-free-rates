"""Exact cross-check of the upper-bound certificates in rates.tex. No third-party dependencies.

The norm calculation uses cofactor evaluation as a polynomial in the
omitted root, then its Newton moments through degree six. The sign
calculation works in Q[s]/(s^2-3) and uses a rational substitution.
"""
from fractions import Fraction as F
from math import comb

if not __debug__:
    raise RuntimeError("Please enable assertions.")


class Poly(dict):
    """Monomials r^i b^j v^k z^l s^t with s^2=3. Reuse r for u below."""
    origin = (0,0,0,0,0)

    def __init__(self, p=0):
        if isinstance(p,dict):
            super().__init__((m,F(a)) for m,a in p.items() if a)
        else:
            super().__init__({self.origin:F(p)} if p else {})

    def __neg__(self):
        return Poly({m:-a for m,a in self.items()})

    def __add__(self,p):
        w = dict(self)
        for m,a in Poly(p).items():
            w[m] = w.get(m,0)+a
        return Poly(w)

    __radd__ = __add__

    def __sub__(self,p):
        return self+(-p)

    def __rsub__(self,p):
        return -self+p

    def __mul__(self,p):
        w = {}
        p = Poly(p)
        for (i,j,k,l,t),a in self.items():
            for (I,J,K,L,T),b in p.items():
                m = i+I,j+J,k+K,l+L,(t+T)%2
                w[m] = w.get(m,0)+a*b*(3 if t+T>=2 else 1)
        return Poly(w)

    __rmul__ = __mul__

    def __pow__(self,n):
        assert isinstance(n,int) and n>=0
        q = Poly(1)
        for _ in range(n):
            q *= self
        return q

    def diff(self):
        return Poly({(i-1,j,k,l,t):i*a for (i,j,k,l,t),a in self.items() if i})

    def shift(self,h):
        assert all(i>=h for i,j,k,l,t in self)
        return Poly({(i-h,j,k,l,t):a for (i,j,k,l,t),a in self.items()})

    def deg(self):
        assert all(not (j or k or l) for i,j,k,l,t in self)
        return max(i for i,j,k,l,t in self)

    def pair(self,i=0):
        self.deg()
        return tuple(self.get((i,0,0,0,t),F(0)) for t in (0,1))


def positive(a,b):
    if b==0:
        return a>0
    if b>0:
        return a>=0 or a*a<3*b*b
    return a>0 and a*a>3*b*b


def moments(coeff):
    # coeff[j-1] is the coefficient of X^(n-j). Starting index 1.
    p = [None]
    for k in range(1,7):
        t = -k*coeff[k-1] if k<=len(coeff) else 0
        t -= sum(coeff[j-1]*p[k-j] for j in range(1,min(k,len(coeff)+1)))
        p.append(t)
    return p


def cov(u,v,p,r):
    return sum(a*b*(p[i+j]-r*p[i]*p[j])
               for i,a in enumerate(u,1) for j,b in enumerate(v,1))


def ingredients(r,b,v,z):
    w,c,g = 1-r,1-2*r,1-3*r
    P,S = b*b-v,c*b*b+v
    H = 2*S+w
    Y,L = P+g*z,w*(1+2*b)-g*z
    aa = 2*w*(v+r*b*b)+2*w*g*(z-b)**2-r*g*z*z
    bb = c*v*L*L+(w*Y-b*c*L)**2+2*w*v*Y**2
    return w,c,g,P,S,H,Y,L,aa,bb


r,b,v,z,s = [Poly({tuple(int(i==j) for i in range(5)):1}) for j in range(5)]


def raw_norms():
    w,c,g,P,S,H,Y,L,aa,bb = ingredients(r,b,v,z)
    a0,E = 2*b-1,P-2*w*b
    pf = moments([a0,E,-c*P])
    pa = moments([2*b,P])
    pb = moments([-Poly(1)])
    # Omission of a root x in a monic polynomial with leading coefficients
    # 1,A,B,C has next coefficients x+A, x^2+A*x+B, x^3+A*x^2+B*x+C.
    # Coefficients in x are listed from x^1 to x^3. Constants vanish under centering.
    f = [z*E-P*a0,z*a0-P,z]
    u = [z*P-(g*z+P)*2*b+c*P,z*2*b-(g*z+P),z]
    # w times the right-hand contrast is the coefficient functional on
    # the normalized second derivative multiplied by w.
    wv = [P*c*(g*z-2*w*b)]
    ff = cov(f,f,pf,r)
    wwQQ = w*w*cov(u,u,pa,r)+cov(wv,wv,pb,r)
    wRQ = w*cov([1],u,pa,r)+cov([1],wv,pb,r)
    assert cov([1],[1],pa,r)==2*S and cov([1],[1],pb,r)==w
    assert ff==P**2*(3*c*c*z*z+4*c*z*E+2*E*E+2*a0*c*P-r*(3*c*z+2*E)**2)
    assert w*w*ff-wwQQ==2*r*w*c*P**2*aa
    assert H*wwQQ-wRQ**2==2*w*c*P**2*bb
    assert H*w*w*ff-wRQ**2==2*w*c*P**2*(bb+r*H*aa)
    print("PASS  Newton cofactor identities, radial correction and N+D")


def chart(poly,shift=4):
    # Homogenize at u=y/(1+shift*y). Positive coefficients imply
    # positivity for 0<u<1/shift.
    deg = poly.deg()
    q = Poly()
    for i in range(deg+1):
        a,b = poly.pair(i)
        q += (a+b*s)*r**i*(1+shift*r)**(deg-i)
    return q


def trial():
    u = r
    a = (1+s)*F(1,2)
    m = 6*(s-1)
    k = 4-2*s
    b = a*(1-u)
    v = a*a*u*(1-2*u)
    z = b+(F(2,3)*s-1)*u
    t = m*u*u
    w,c,g,P,S,H,Y,L,aa,bb = ingredients(t,b,v,z)
    assert P==a*a*(1-3*u+3*u*u)
    assert positive(*(m-4).pair())
    top = H**3*aa
    den = 8*S*w*(bb+t*H*aa)
    excess = top-k*(1+m*u)*den
    assert positive(*den.pair(1))
    T = F(9,10)*t*den-excess
    assert T.deg()==19 and T.shift(3).deg()==16
    transformed = chart(T.shift(3))
    floors = []
    for i in range(17):
        a_i,b_i = transformed.pair(i)
        assert positive(a_i,b_i)
        lo = a_i + min(b_i*F("1.7320"),b_i*F("1.7321"))
        floors.append(lo//(4**i*comb(16,i)))
    assert floors==[2071,1762,1460,1180,929,712,531,386,272,186,123,79,48,28,14,6,1]
    print("PASS  u^3..u^19 and all 17 coefficient floors",floors)
    # The trial's 1/n coefficient is monotone in u.
    ep = excess.shift(3)
    dn = (t*den).shift(3)
    assert (ep-dn*(6997*s-12091)*F(1,108)).pair(0)==(0,0)
    h = ep.diff()*dn-dn.diff()*ep
    ch = chart(h)
    bad = [i for i in range(ch.deg()+1) if not positive(*ch.pair(i))]
    assert ch.deg()==30 and not bad
    print("PASS  the original trial remainder is strictly increasing in u")
    # Optional tighter rational bound on 0 < u < 6/25.
    assert positive(*(4*m*F(6,25)**2-1).pair())
    T2 = (F(17,20)*t*den-excess).shift(3)
    q2 = chart(T2,F(25,6))
    fail = [i for i in range(q2.deg()+1) if not positive(*q2.pair(i))]
    assert not fail
    print("PASS  optional 17/20 bound for the original trial")
    # Check n=3 constant without using approximate square roots.
    low = 6*(F("1.7320")-1)
    high = 6*(F("1.7321")-1)
    assert F("1.7320")**2<3<F("1.7321")**2
    assert F("3.62")**2<3*low<3*high<F("3.64")**2
    assert F(9,2)-(4-2*F("1.7320"))*(3+F("3.64"))>F(".90")
    assert F(9,2)-(4-2*F("1.7321"))*(3+F("3.62"))<1
    print("PASS  degree three, 0.9 < C3 < 1")


def refined_trial():
    # A nearby trial matching the next coefficient of the long manuscript.
    u = r
    a = (1+s)*F(1,2)
    m = 6*(s-1)
    kap = 4-2*s
    t = m*u*u
    b = a-(2+s*F(1,2))*u+6*u**2
    v = a*a*u*(1-4*u+8*u**2)
    z = b+(F(2,3)*s-1)*u+2*u**2
    C0 = (6619*s-11443)*F(1,108)
    w,c,g,P,S,H,Y,L,aa,bb = ingredients(t,b,v,z)
    num = H**3*aa
    den = 8*S*w*(bb+t*H*aa)
    assert positive(*(4*m*F(6,25)**2-1).pair())
    assert positive(*(m*F(25,16)-F(157,60)**2).pair())
    assert positive(*(F(1,5)-C0).pair())
    assert F(9,2)-F(".536")*F("6.64") > F(".94")
    assert F("1.732")*(F(".94")-F(".20"))>F(5,4)
    assert all(positive(*chart(P,F(25,6)).pair(i)) for i in range(P.deg()+1))
    assert den.pair(0)==(0,0) and positive(*den.pair(1))
    gap = den*(kap*(1+m*u)+t*(C0+F(157,60)*u))-num
    assert gap.deg()==26 and gap.shift(4).deg()==22
    chart_poly = chart(gap.shift(4),F(25,6))
    lower, upper = F("1.73205"), F("1.73206")
    assert lower**2<3<upper**2
    floors = []
    for j in range(23):
        p0,p1 = chart_poly.pair(j)
        assert positive(p0,p1)
        floors.append((p0+min(p1*lower,p1*upper))//(comb(22,j)*F(25,6)**j))
    assert floors==[1431,1153,925,739,588,467,369,291,229,180,141,111,88,69,55,43,34,26,20,14,9,5,1]
    print("PASS  strengthened trial and all 23 exact floors",floors)

if __name__ == "__main__":
    raw_norms()
    trial()
    refined_trial()
