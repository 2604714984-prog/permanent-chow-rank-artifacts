"""Standalone exact rational certificate for Theorems 1 and 2.
Uses Python standard library integer/Fraction/isqrt arithmetic only.
No external files, floating-point arithmetic, network, solvers, or subprocesses."""
import ast
import sys
from fractions import Fraction as Q
from itertools import combinations
from math import comb, isqrt, prod

if not __debug__:
    raise RuntimeError("Run without -O")
sys.stdout.reconfigure(encoding="utf-8", newline="\n")


def ast_zero_float_guard():
    """Verify statically that this script contains zero float/complex literals or int/int true-divisions."""
    with open(__file__, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read())
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ in ("float", "complex"):
            raise AssertionError(f"Forbidden literal {node.value!r} at line {node.lineno}")
        if isinstance(node, ast.Name) and node.id in ("float", "complex", "Decimal"):
            raise AssertionError(f"Forbidden type {node.id} at line {node.lineno}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            if isinstance(node.right, ast.UnaryOp) and isinstance(node.right.op, ast.USub):
                raise AssertionError(f"Forbidden negative power at line {node.lineno}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            if (isinstance(node.left, ast.Constant) and isinstance(node.left.value, int)
                    and isinstance(node.right, ast.Constant) and isinstance(node.right.value, int)):
                raise AssertionError(f"Forbidden int/int division at line {node.lineno}")
SCALE = 10**14
ONE = Q(1)
HALF = Q(1, 2)


def down(x):
    return (x.numerator * SCALE) // x.denominator


def up(x):
    return -down(-x)


def root(x, high=True):
    assert x >= 0
    a, b = x.numerator * SCALE**2, x.denominator
    h = isqrt(a // b)
    return Q(h + (high and b * h**2 < a), SCALE)


def show(x, precision=9):
    r = x.numerator * 10**precision // x.denominator
    return ("-" if r<0 else "") + f"{abs(r) // 10**precision}.{abs(r) % 10**precision:0{precision}d}"


def ex(x):
    # enclosure for exp(x), x >= 0
    x = Q(x)
    assert 0 <= x < 20
    a = t = ONE
    for i in range(1, 61):
        t *= x / i
        a += t
    return a, a + t*x/(61-x)


def show_up(x, precision=9):
    unit = 10**precision
    return show(Q((x.numerator*unit+x.denominator-1)//x.denominator,unit),precision)


def polynomial(a,u,b):
    assert u>=a>0 and b>=0
    D=2*(u+b)
    c=a*D-u*u
    assert (ONE,2*b-D,a*D-c)==(1,-2*u,u*u)
    return D,c


def tangent(a,v,tail=False,infect=False,extra=False):
    # Only the root belonging to this same numerator is admissible.
    assert not (tail and extra)
    b,c=(2*v,v) if tail else (3*v,5*v/8) if extra else (4*v,v/2)
    rad=a*a+2*a*b-c
    if infect:
        assert tail
        rad+=2*v  # Adversarial invalid branch injection; must be rejected by the exact identity
    assert rad==a*a+2*a*b-c, "invalid-branch numerator/denominator mismatch"
    assert rad>0 and (tail or (a>=Q(1,16) and 8*a>=HALF))
    lo,hi=root(rad,False),root(rad)
    assert lo**2<=rad<=hi**2
    # c=2a(u+b)-u^2 in the quadratic algebra u=a+w, w^2=rad.
    assert (2*a*(a+b)-a*a-rad,2*a-2*a)==(c,0)
    return 2*(a+b+lo),2*(a+b+hi),b,c


def quartic(a,u,v,R,h):
    assert h*h*v<=R and v>0 and u>=a>0
    L=(2*u+a-h)*v+a*u*u
    M=v*v+R-4*u*h*v+6*u*u*v+u**4
    assert M>0
    t=min(1/(2*u),max(Q(0),L/M))
    def value(z):
        return v+a*a-2*z*L+z*z*M
    assert value(t)<=min(value(0),value(1/(2*u)))
    return t,value(t)


def jacobi(a,v,R,h,u,pts):
    # Monic basis (1,x,x^2-hx-v), similar to the symmetric Jacobi matrix.
    F=u*u-h*u-v
    delta=R-h*h*v
    assert u>a and delta>0 and F>0
    assert F*(u*u-2*a*u+a*h+v)==delta*(1+a*u/v)
    b=(u*(u*u-2*a*u+v)-h*v)/(2*(v+a*u))
    D,c=polynomial(a,u,b)
    assert (2*b,-c)==(delta*u/(v*F)-h,delta/F-v)
    M=((0,v,0),(1,h,delta/v),(0,1,u-delta*u/(v*F)))
    def mul(y):
        return tuple(sum(p*q for p,q in zip(row,y)) for row in M)
    e=(ONE,0,0)
    K=1+u*u/v+F**2/delta
    assert set(pts)=={u,*[x for x in pts if x*x+2*b*x-c==0 and x<a]}
    assert pts[u]*K==1 and len(pts)==3 and min(pts.values())>0
    for i,z in enumerate((1,0,v,h*v,v*v+R)):
        assert e[0]==z==sum(p*x**i for x,p in pts.items())
        e=mul(e)
    for x in pts:
        y=(ONE,x/v,(x*x-h*x-v)/delta)
        assert mul(y)==tuple(x*z for z in y)
    optimum=sum(p*max(0,x-a)**2 for x,p in pts.items())
    assert optimum==(u-a)**2/K==(R+(v-c)**2+4*b*v*(b+h))/D**2
    assert quartic(a,u,v,R,h)==(1/D,optimum)
    return optimum


def anti_bug():
    # Safe-truncation checks. Exact u_old is bracketed, no rounded atoms.
    a=Q(17,117)
    for v in (Q(".001"),Q(".01"),Q(".05")):
        rad=a*a+(4*a+1)*v
        l,r=a+root(rad,False),a+root(rad)
        assert 0<l-a and (l-a)**2<=rad<=(r-a)**2
        # X=u or -v/u. k=u-v/u, R=k^2 v.
        kl,kr=l-v/l,r-v/r
        assert kl>0
        lower=v*(l-a)**2/(r*r+v)
        upper=v*(r-a)**2/(l*l+v)
        wrong=v*(kr+4*v)**2/(4*(l+2*v)**2)
        assert lower>wrong
        try:
            tangent(a,v,True,True)
        except AssertionError as er:
            assert str(er)=="invalid-branch numerator/denominator mismatch"
        else:
            raise AssertionError("infection was accepted")
        _,D,b,c=tangent(a,v)
        assert upper<(v*(kl+2*b)**2+(v-c)**2)/D**2
        print("invalid-branch rejected",v,"old failure factor >",show(lower/wrong),"safe-truncation-2 OK")
    s=Q(1,5)
    a,v,h,R=4*s/5,s*s,s,2*s**4
    opt=jacobi(a,v,R,h,2*s,{-s:Q(1,3),Q(0):HALF,2*s:Q(1,6)})
    assert opt==Q(".0096")
    wrong=(R+16*v**3+8*v*v*h)/(2*(a+root(a*a+(4*a+1)*v,False)+2*v))**2
    assert wrong<Q(".005774")<opt
    # Boundary optimizer (Prop. 4): h=1 is slack, attained skew 7/8.
    a,v,u=Q(73,64),ONE,Q(2)
    R=(u*u-v)*(u*u-2*a*u+v)
    hs=u*(u*u-2*a*u+v)/v
    assert hs==Q(7,8)<1 and R>1
    def eq(x):
        return (x*x-x-v)*(x*x-2*a*x+a+v)-(R-v)*(1+a*x/v)
    assert eq(Q("1.8"))<0<eq(u)
    assert u*(u*u-2*a*u+1)<1
    p=(v-Q(9,16))/(4-Q(9,16))
    jacobi(a,v,R,hs,u,{u:p,Q(-3,4):(1-p+8*p/3)/2,Q(3,4):(1-p-8*p/3)/2})
    print("Jacobi (Prop. 4): 3-atom equality",opt,"=0.0096; b=0 optimum OK")



def geometry(start,end,mode):
    u=Q(1,start)
    t=root(u)
    lo=Q(0) if end is None else root(Q(1,end),False)
    if mode in ('rate','infty','wide'):
        off={'infty':Q('1.6'),'rate':Q('1.25'),'wide':Q('.83')}[mode]
        K,ku=HALF-off*t-u,HALF-off*lo
        rho0=rho1=ONE
        v=Q(".42") if mode=='wide' else Q(".95")
    else:
        drop=0 if mode in ('balanced','strong') else 8 if start>=400 else 5
        K,ku=HALF-Q(drop+1,2)*u,HALF-Q(drop,2*end)
        k0,k1=Q(start-drop-1,2),Q(end-drop,2)
        assert k0>=135
        rho0=1+(2*root(k1,False)-3)/(k1-1)
        rho1=1+(2*root(k0)-3)/(k0-1)
        v=Q(0) if mode in ('balanced','strong','second') else rho1*(
            Q(".137") if 400<=start and end<=465 else Q(".15") if start>=497 else Q(".14"))
    return u,t,lo,K,ku,rho0,rho1,v


def joint_cost(gap,lim,delta,ell,eps,cross):
    r=min(ONE,lim*ell/delta) if min(ell,delta)>0 else ONE
    assert 0<r<=1 and gap>0
    # Lemma 5 (two-term residual bound): take upper bounds on the TWO terms of the original objective first.
    c0=lim*root(delta**2+lim**2*ell**2+(
        r*delta**2+lim**2*ell**2/r+2*(1+r)*lim*cross)/(2+r))
    ce=root(lim**3)*eps
    assert min(c0,ce)>=0
    C=c0+ce
    if not C:
        return Q(0)
    chi=c0/C/(1+1/(r*(2+r)))
    assert 0<=chi<=1
    return C*C/(2*(gap+root(gap**2+chi*C*C,False)))


def signed_skew(cap,end,q,al,ah,gq,u):
    lower=1/(end*q*ah)
    upper=u*gq/al
    assert 0<lower<=upper
    value=(lower if cap<0 else upper)*cap
    assert value==max(lower*cap,upper*cap)
    return value


def price_table(start,end,top,grids,mode):
    far=mode=='infty'
    rate_window=mode=='rate'
    assert far==(end is None)
    strong=mode=='strong'
    u,t,lo,K,ku,rho0,rho1,v=geometry(start,end,mode)
    ah=rho1/16
    al = rho0*K*(K-u)/4-u*u
    th = rho1*ku/4
    assert 0<al<rho1/16 and 0<th<HALF
    D=1-2*al
    l = (1-u)/(1-2*u)**2
    m = (1-u)/((1-2*u)*(1-3*u))
    g = (1-u)/(1-2*u)
    lim=(Q("1.09") if far else Q("1.12") if start>=7653 else
         Q("1.20") if start>=386 else Q("1.22"))
    a = 1-1/lim
    pj = [ONE]
    for i in range(3):
        pj.append(pj[-1]*(1-2*i*u)/(4*(1-(2*i+1)*u)))
    p,p22 = pj[1:3]
    T,R,B = root(th*(1-th)),root(2*th),root(th)*t
    rt2,rt3 = root(2),root(3)
    # D-down, G-down and I, all divided by n. (0,1,I) depends on coherence.
    dk = [[0,0,0,0],[th+u,R*t,0],[rt2*R*t,0]]
    gg = [[0,T+root(th),R*t,0],[1+t+R,R,0],[R,0]]
    ii = [[0,0,rt2*(T+B),rt3*R*t],[0,T+u+R*t,rt2*R*t],[0,R*t]]
    ans = {}
    if not far:
        ii[0][2]=rt2*(th+B)
        gg[1][1]=t*(1+R)
    denx=32 if far or rate_window else 128
    hits=[0,0,0,0]
    for i in range(1 if far or rate_window else 19, top+1+int(far)):
        x,xlo=Q(i,denx),Q(i-1,denx)
        outer=i>top
        if outer:
            x,xlo,rate=Q("1.62"),Q(0),Q(130)
        elif rate_window or far:
            rate=10+20*xlo**2+10*xlo**4+30*xlo**6 if far else 12+75*xlo**2
        else:
            ra,rb=(Q(".30"),Q("3.2")) if start<=325 else (Q(".355"),Q("2.75"))
            rate=ra+rb*((x+xlo)/2)**2
            assert x+t<Q(".80")
        j,q = HALF-x*t-u,HALF+x*t+u
        qmin = HALF+xlo*lo
        gp,gq = g/(HALF-x*t),g/(qmin+lo**2)
        z = q*(q-u)/(j*(j-u))
        uw = HALF+(x*t+u)/(1-8*u)
        diff = (2*x*t+2*u)/(1-6*u)
        def weight(r,y,extra=0):
            k = 2-r+extra-y
            return uw**k if k>=0 else Q(0)
        def summand(r,y,last):
            return pj[r+y]*(weight(r,y)*(dk[r][y]+diff*gg[r][y])
                             +2*weight(r,y,1)*last)**2
        ell_scale = t*gp/(qmin*(qmin+lo**2))/al
        delta0 = l*v/(j*q)
        delta1 = p*(2*x*g/(Q(1,4)-(x*t)**2))**2
        delta2 = m*(z+1/z+2)
        eps0 = HALF/al**2*u*(l*q/j)*8*v/(1-4*(x*t+u)**2)
        eps1 = HALF/al**2*u*m*z*16/(1-4*(x*t+2*u)**2)
        R4a = 2*p22/(j*q)**2
        R4b = (p+2*p22+(p*((2*x*t+2*u)/(1-2*u))**2+2*p22)*th)*gq**2/al**2/(j*q)
        all_prices = []
        for zeta in range(grids):
            low,high = (Q(0),ONE) if outer else (Q(zeta,grids),Q(zeta+1,grids))
            h,Z = D*high,D*(1-low)
            hmin = (1-2*u)*(1-rho1/(8*(1-u)))*low
            proj = root(th*(1-th)-al*hmin)
            hits[0]+=1
            V=gq**2*h*p/al
            res=root((l*v+m*Z)/al)
            eps=root(eps0+eps1*Z)
            mu=gp*h*2*x*t/al/(1-2*u)
            gap=(rate if far or rate_window else rate/t)-mu*lim**2
            assert gap>0 and j*q>0 and 0<=hmin<=h and 0<Z<=D
            if far:
                # Prop. 3 (first safe-truncation bound): b=2r, c=r. D_true decreases on the full box.
                den,du,b,c=tangent(a,u*V,True)
                assert 0<a< Q(1,8) and 2*u*V<a and du<4*a
                assert 4*a-1< -4*a and c==u*V and b==2*c
                poly=R4a*V**2+u*(R4b*V+16*V**3+8*gq*th*V**2/al)
                terms=sum(summand(r,y,proj if (r,y)==(0,1) else ii[r][y])
                          for r in range(3) for y in range(4-r) if r+y)
                ell=ell_scale*root(h/al*terms)
                delta=root((delta0+delta1*h+delta2*Z)/al)
                C=lim*delta+lim**2*ell+root(lim**3)*eps
                eta_n2=lim**2*(root(poly)/den+res)**2
                if outer:
                    assert C<=21*Q("1.5") and mu*lim**2<1 and eta_n2<6000
                    print("outer n^2 eta^2 <=",show_up(eta_n2),"2D_true >=",show(den))
                    break
                all_prices.append(up(u*eta_n2+C*C/(4*gap)))
                continue
            # Fixed-projection cubic trace bounds corresponding to Lemma 5 (scaled form).
            for _ in range(5 if hmin else 0):
                trim=al*max(0,root(hmin,False)-proj*root((D-hmin)/(al*hmin)))**2
                proj=min(proj,root(max(0,th*(1-th)-al*hmin-trim)))
            first=min(T,root(proj**2+ah*h))
            scale=ell_scale*root(h/al)
            rr=(2*x*t+u)/(1-3*u)
            terms={(r,y):summand(r,y,proj if (r,y)==(0,1) else
                         first+u+R*t if (r,y)==(1,1) else ii[r][y])
                         for r in range(3) for y in range(4-r) if r+y}
            Rm=R
            if strong:
                Rm,terms[0,1],terms[1,0]=tighten(R,ah,Z,D,hmin,t,proj,uw,diff,p,th,u)
            mean=root(th**2*(1+2*rr)+rr**2)+2*u+rr*(t+Rm)
            terms[1,0]=min(terms[1,0],p*uw**2*mean**2)
            ell=scale*root(sum(terms.values()))
            sign_term=min(th-al*hmin/th,th-hmin+root(2*(ah*(D-hmin)+u)))
            skew=signed_skew(sign_term,end,q,al,ah,gq,u)
            hits[1]+=int(sign_term<0)
            # Prop. 3 (second safe-truncation bound). The complete square quotient has the outside 1/n factor.
            den,_,b,c=tangent(a,u*V)
            assert 4*u*V<a and a>=Q(1,16) and 2*c==u*V and b==8*c
            assert a-4*u*V>0 and R4b>0
            coeff=R4a+Q(1,4)+16*skew
            assert coeff>0
            poly=coeff*V**2+u*(R4b*V+64*V**3)
            # Lemma 5 (cross-term bound); keep the original residual majorant for the cross term.
            orient=(z-1)/(z+1)
            cross=root(delta0/al)*scale*root(terms[0,1])
            arm0=root(terms[1,1]+orient**2*(terms[2,0]+terms[0,2]))
            co=1+1/(1-2*u)
            v0=root(summand(1,1,u+R*t)+orient**2*(terms[2,0]+terms[0,2]))
            arm0=min(arm0,v0+2*uw*root(p22*u*h/Z)*co)
            cross+=root(delta2*Z/al)*scale*arm0
            pos=root(terms[1,0])
            c10=-2*al+2*u+rr*(1+t+Rm)
            if hmin:
                c10+=proj*root(u*v/hmin)
                pos=min(pos,root(p)*uw*max(0,c10))
            cross+=root(delta1*h/al)*scale*pos
            if strong:
                assert v==0
                prices=refined_costs(u,lo,xlo,j,q,al,ah,gq,th,h,hmin,
                      sign_term,skew,poly,den,V,m,Z,delta1,delta2,
                      res,lim,gap,ell,eps,cross,c10,hits,
                      root(delta1*h/al)*scale*root(p)*uw)
                all_prices.append(prices)
            else:
                delta=root((delta0+delta1*h+delta2*Z)/al)
                eta2=u*lim**2*(root(poly)/den+res)**2
                charge=joint_cost(gap,lim,delta,ell,eps,min(cross,delta*ell))
                all_prices.append(up(eta2+charge))
        if not outer:
            ans[i]=(rate.numerator,rate.denominator,max(all_prices),all_prices)
    if strong:
        assert min(hits)>0
    print("TABLE",mode,start,end,"x",len(ans),"zeta",grids,
          "cells / skew- / c10- paid / coupled",*hits)
    return ans



def capacity_facts():
    n = 32768
    assert 181**2 < n < 182**2
    assert Q(129*comb(128, 64)**2, 2**256) < Q(".64")
    assert Q(n, 2*(n+1)) > Q(".70")**2
    k = Q(".485")-Q(1, n)
    assert Q(".09")*k*181 > 1
    assert k*(k-Q(1, n))/4-Q(1, n*n) > Q(".058")
    assert ex("10.4")[0] > n
    # Single-slice and independent-set constants, valid for n >= 676.
    n = 676
    assert 26**2 == n and HALF+Q(".8")/26 < Q(".531")
    assert (Q(".70")*(Q(".83")-Q(1, 26))-Q(".432"))*26 > 3
    assert Q(".531")+Q(".432")/(Q(".70")*26) < Q(".56")
    assert Q(".0525")*n/((n-1)*Q(".432")**2)+Q(".56")**5 < Q(".34")
    assert HALF-Q(1,n)-Q(1,202) > Q(".49") and Q(".531")+Q(1,202)<Q(".54")
    assert Q(".25")/(Q(".54")*Q(".46"))*ex(Q(2,12*202)+Q(4,12*300))[1]<Q("1.01")**2
    assert Q(".531")**10 < HALF**9
    assert Q(".34")*Q(".66")*(ex(Q("2.8")/n)[1]-1) < Q(".031")**2
    assert Q(".34")**2*Q(".30") > (Q(".18")*Q("1.01"))**2
    for z in [Q(".18"), Q(".34")]:
        assert z**10 < (z-Q(".031"))**9
    assert (Q("1.01")/Q(".34"))**10 < (8*Q(".42"))**9
    for z in [Q(".6889")/Q(".70"), Q(".42")+Q(".70")*Q(".6889")]:
        assert Q(".42")**9 < z**9*Q(".30")**5
    print("SLICE n>=676 | capacity>17/50 | k=floor(n/2-83*sqrt(n)/100)",
          "| V1/d<=21/50 | degree<=d/k (arbitrarily small slack)")
    N=4096
    assert HALF+Q("1.5")/64+Q(1,N)<Q(".524")
    assert (Q(".70")*(Q("1.6")-Q(1,64))-Q(".88"))*64 >14
    assert Q(".524")+Q(".88")/(Q(".70")*64)<Q(".56")
    assert Q(".0525")*N/((N-1)*Q(".88")**2)+Q(".56")**16<Q(".085")
    assert Q(".4")**2*N/(N-1)<Q(".401")**2


def root_n_rate():
    # The outer window x <= sqrt(log n)/2 is *not* a fixed 1.62-window.
    # The bound 1.62 is used for x/sqrt(n), only after extracting x in delta.
    N=32768
    y=Q(1,181)
    assert ex("10.24")[1]<N<ex("10.4")[0]
    assert Q("1.613")**2>Q("10.4")/4 and Q(".08")*8*Q("1.6")>1
    assert Q("1.613")*y<Q(".009")
    assert Q(".085")*(2+4*(1+Q(1,N))*(Q("1.5")+y)**2)+Q(".055")<1
    assert Q("1.613")-Q("1.5")+y<Q(".12")
    assert 52*y*max(Q(".12"),Q(".08")/Q(".45"))<Q(".055")
    # Low middle capacity, appreciable outer capacity: independent-set entropy.
    U=Q(1,N)
    r=Q("10.4")
    assert (1+2*y/Q("3.2"))**2 < Q("1.01")
    assert (2*root(r)*y+2*U+Q(".505")*r*r*U)/(1-Q("1.01")*r*U)<Q(".04")
    assert Q(".70")/ex(".04")[1]>Q(".5")
    assert ex(2*Q(".015")**2*N)[0]*Q(".015")>N
    assert 181*(Q(".485")-U)*(Q(".5")*Q(".055")-Q(".015"))>1
    a=Q("1.01")*r*U
    z=Q(".018")
    assert Q("1.01")*r*U < z*z
    assert (1+z)/(1-z)/(1-2*U)**2 < Q("1.04")
    assert ((1+z)/(1-z-2*U))**2/(1-3*U)**2 < Q("1.08")
    assert 4/(1-2*U)**2/(1-a)<Q("4.01")
    assert Q("4.04")/(1-2*U)/(1-a)<Q("4.1")
    assert (Q("4.01")*Q(".75")+Q("4.1")*Q(".884"))/Q(".058")<11**2
    assert 8/(1-a)<Q("8.01") and Q("8.01")+8/(1-z-2*U)**2<Q("16.5")
    u1=Q("1.04")*(Q(".884")+Q(".75")*r*U)/Q(".058")
    u2=Q("1.08")*Q(".884")*U/Q(".058")
    assert u1+u2<16 and Q("8.01")*u1+Q("16.5")*u2<132
    assert 132/Q(".116")<35**2 and 32+35+11*root(r)<104
    # Discrete two-tail bound and integration. Rounded *against* the claim.
    assert (r/2+HALF)*U < Q(".0002")
    assert Q("1.6")*(Q(".25")+Q(".51")*Q(".009"))*ex(".0002")[1]<Q(".42")



def uniform_rate():
    root_n_rate()
    for N,p,offset,gamma,x0,err,A,B,L,band in [
        (1024,Q(".54"),Q("1.25"),Q(".14"),Q(".075"),Q(".019"),8,7,32,Q("1.20")),
        (32768,Q(".507"),Q("1.60"),Q(".118"),Q(".063"),Q(".005"),21,20,181,Q("1.10"))]:
        assert HALF+band/L+Q(1,N)<p and p**A<HALF**B
        assert Q(".70")*(offset-Q(1,L))>Q(".67")+Q(5,L)
        assert p+Q(".67")/(Q(".70")*L)<Q(".57")
        if N==1024:
            assert Q(".0525")*N/((N-1)*Q(".67")**2)+Q(".57")**7<gamma
        else:
            # use the already verified .88 test and .56^16 for the narrower window
            assert p<Q(".524") and gamma>Q(".085")
        assert HALF-Q(1,N)-Q(1,307)>Q(".49") and p+Q(1,307)<Q(".55")
        assert Q(".25")/(Q(".55")*Q(".45"))*ex(Q(2,12*307)+Q(4,12*450))[1]<Q("1.01")**2
        assert gamma*(1-gamma)*(ex(Q("2.8")/N)[1]-1)<err*err
        assert gamma**2*Q(".30")>(x0*Q("1.01"))**2
        for base in (x0,gamma):
            assert base**A<(base-err)**B
        assert (Q(3,32)/Q(".95")**2)**B<(gamma/Q("1.01"))**A
        assert Q(".95")**7 < (Q(".30")**2)*(Q(".95")+Q(".70")*Q("1.25")**2)**7
        assert Q(".95")**7 < (Q(".30")**2)*(Q("1.25")**2/Q(".70"))**7
    center=SCALE
    prev=0
    peak=(0,0)
    start=1025
    while start<=32767:
        end=min(32767,5*start//4)
        rates=price_table(start,end,38,24,"rate")
        local=(0,0)
        for n in range(start,end+1):
            for i in range(prev+1,n+1):
                if i%2:
                    center=center*i//(i+1)
            prev=n
            s=n//2
            wl,wh=[SCALE]*2,[SCALE]*2
            mass=center*(1+n%2)
            cost=small=0
            cc=center
            for j in range(s-1,s-isqrt(4*n)-1,-1):
                q=n-j
                cc=cc*(j+1)//q
                bnum,bden=(j+1)*(j+2),q*(q-1)
                b=j&1
                num,den=bnum,bden
                y=16*(n-2*j-2)
                if 0<y*y<=38*38*n:
                    r0,r1,price,_=rates[isqrt((y*y-1)//n)+1]
                    diff=(n*r1-r0)*bden-bnum*n*r1
                    if diff*SCALE>price*r1*bden:
                        num,den=n*r1-r0,n*r1
                        cost+=(price*wh[b]+SCALE*n-1)//(SCALE*n)
                        small+=(wh[b]*diff+den*bden-1)//(den*bden)
                wl[b]=wl[b]*num//den
                wh[b]=(wh[b]*num+den-1)//den
                mass+=2*(cc*wl[b]//SCALE)
            assert wh[0]<=SCALE and wh[1]<=SCALE and min(wl)>=0
            worst=max(50*(SCALE+cost),7*(2*SCALE+small))
            loss=max(0,SCALE-50*SCALE*mass//worst)
            assert loss*loss*n<Q("7.68")**2*SCALE*SCALE
            local=max(local,(loss*loss*n,n))
        peak=max(peak,local)
        print("UNIFORM",start,end,"sqrt(n)*deficit <=",show_up(root(Q(local[0],SCALE*SCALE))))
        start=end+1
    assert prev==32767 and 32767-1025+1==31743
    rate=root(Q(peak[0],SCALE**2))
    assert rate<Q("7.68")
    print("UNIFORM finite 31743 max <=",show_up(rate,12),"at",peak[1])
    y=Q(1,181)
    t=price_table(32768,None,64,32,"infty")
    cells=[v[2] for v in t.values()]
    # Total upward jumps also pays the first point of each active superlevel interval.
    inner=Q(sum(cells),32*SCALE)+y*Q(cells[0]+sum(max(0,b-a) for a,b in zip(cells,cells[1:])),SCALE)
    outer=Q(6000,32768)*Q(".12")+Q(21**2,4*29)*(Q(1,24)+y/16)
    assert Q("1.613")-Q("1.1")+Q(1,181)<Q(".52")
    assert Q(".118")*(2+4*(1+Q(1,32768))*(Q("1.1")+y)**2)+52*y*Q(".52")<1
    assert Q(".08")<Q(".45")*Q(".52") and Q(".055")<52*y*Q(".52")
    # Prove the normalized sign-moment recurrences on each parity.
    # After clearing n they are polynomials of degree <=4, five points suffice.
    def moment_ratios(n):
        b=2*n-n%2
        c=8*n*n-8*n if n%2==0 else 8*n*n-12*n+5
        d=48*n**3-128*n*n+96*n if n%2==0 else 48*n**3-152*n*n+166*n-61
        return (b,c,d)
    assert moment_ratios(1)==(1,1,1)
    for n in range(1,11):
        b,c,d=moment_ratios(n)
        e=1-n%2
        assert tuple((n+e)*x for x in moment_ratios(n+1))==(
            n*(b+3)+e,n*(c+10*b+5)+e,n*(d+21*c+35*b+7)+e)
    moment=[Q(".401"),Q(".2005"),Q(".2005"),Q(".30075")]
    drop=sum(c*(m+y**(2*r+1))/(2*(2*r+1)) for r,(c,m) in enumerate(zip((10,20,10,30),moment)))
    loss=inner+outer+drop+Q(".42")/Q("1.6")
    print("UNIFORM infinite | inner",show_up(inner),"outer",show_up(outer),
          "weight drop",show_up(drop),"total <=",show_up(loss))
    assert loss<=Q("7.6777")<Q("7.68")
    for N,bar in [(4096,".88"),(8192,".915147"),(16384,".94"),(32768,".95757359")]:
        assert Q("7.68")**2<=N*(1-Q(bar))**2
        print("smooth_tail via uniform",N,"strictly above",bar)
    return max(loss,rate)


def slice_profiles(first,N,pts,cap):
    """All scalar rank constraints. Pascal triangle, streamed endpoints."""
    slopes=[Q(v-y,k-x) for (x,y),(k,v) in zip(pts,pts[1:])]
    assert pts[0]==(0,0) and pts[-1][0]==N and slopes[-1]==0
    assert pts[-2][0]<=first
    assert all(0<=q<=p<=1 for p,q in zip(slopes,slopes[1:]))
    var=sum(Q((v-y)**2,4*(k-x)) for (x,y),(k,v) in zip(pts,pts[1:]))-Q(pts[-1][1]**2,4*N)
    if pts[-1][1]==5:
        assert var<Q(".14")
    else:
        assert var<Q(".15") and var+Q(16,N)-Q(16,465)<Q(".137")
        assert var+Q(16,N)-Q(16,496)<Q(".14")
    assert (first-pts[-1][1])//2>=(94 if first<298 else 135)
    pas=[[1]]
    for n in range(1,N+1):
        pas.append([1]+[x+y for x,y in zip(pas[-1],pas[-1][1:])]+[1])
    worst,location=0,None
    count=0
    u=1
    for a in range(1,N+1):
        while pts[u][0]<a:
            u+=1
        x,y=pts[u-1]
        k,v=pts[u]
        r=((a-y)*(k-x)-(v-y)*(a-x)-1)//(2*(k-x))
        if r<1:
            continue  # all labels are nonzero
        assert 1<=r<a
        # u is the unselected count within the a-set.
        poly=[pas[a][z] if z<r else pas[a-z+r-1][r-1] for z in range(a+1)]
        for n in range(max(first,a),N+1):
            row=pas[n-a]
            for q in ((n-1)//2,(n+isqrt(64*n//25))//2):
                low=max(0,q-n+a)
                high=min(a,q)
                val=sum(map(int.__mul__,poly[low:high+1],
                            row[n-a-q+low:n-a-q+high+1]))
                den=pas[n][q]
                assert 2000*val<=cap*den
                rate=(val*SCALE+den-1)//den
                if rate>worst:
                    worst,location=rate,(n,a,r,q)
                count+=1
    print(f"PROFILE n={first}..{N} | endpoints",count,"max <=",show_up(Q(worst,SCALE)),
          "at (n,a,r,q)",location,"centered variance <=",show_up(var))


def profile5(start,end,cap):
    slice_profiles(start,end,[(0,0),(3,1),(8,2),(31,3),(68,4),(127,5),(end,5)],cap)


def endpoints(start,end,drop,bar):
    # Both B's must be strictly smaller; outside [r,a-r] the summand is zero.
    C=[[1]]
    for n in range(1,end+1):
        C.append([1]+[x+y for x,y in zip(C[-1],C[-1][1:])]+[1])
    best=(ONE,)
    count=0
    for n in range(start,end+1):
        k=(n-drop)//2
        for a in range(1,n+1):
            r=(k*a-1)//n
            assert n*r<k*a<=n*(r+1)
            if r==0:
                continue
            savings=[]
            for e in (n//2,n//2+1):
                num=0
                for i in range(max(r,e-n+a),min(a-r,e)+1):
                    num+=C[n-a][e-i]*max(0,C[a][i]-C[r+i-1][i]-C[r+a-i-1][a-i])
                savings.append(Q(num,C[n][e]))
            best=min(best,(sum(savings)/2,n,a,r))
            count+=1
    assert best[0]>=Q(bar)
    print("Lemma 2",start,end,"drop",drop,"tests",count,"avg >=",show(best[0],12),"n,a,r",*best[1:])


def settle(n,rates,grids,top,cap,discount):
    # Same exact weight ratios for every parent in the interval.
    s=n//2
    wl,wh=[SCALE]*2,[SCALE]*2
    cc=comb(n,s)*SCALE//(1<<n)
    mass=cc*(1+n%2)
    shared=[0]*grids
    small=0
    for j in range(s-1,s-isqrt(4*n)-1,-1):
        q=n-j
        cc=cc*(j+1)//q
        bnum,bden=(j+1)*(j+2),q*(q-1)
        b=j&1
        y=64*(n-2*j-2)
        if 18**2*n<y*y<=top**2*n:
            idx=isqrt((y*y-1)//n)+1
            r0,r1,upper,prices=rates[idx]
            step=isqrt(((SCALE*r0)**2-1)//(n*r1*r1))+1
            assert (step-1)**2*n*r1*r1<(SCALE*r0)**2<=step**2*n*r1*r1
            num,den=SCALE-step,SCALE
            diff=num*bden-den*bnum
            assert 0<diff and num<=den and 3<=j and 3<=q and len(prices)==grids
            for zeta,price in enumerate(prices):
                shared[zeta]+=(price*wh[b]+SCALE*n-1)//(SCALE*n)
            small+=(wh[b]*diff+den*bden-1)//(den*bden)
        else:
            num,den=bnum,bden
        wl[b]=wl[b]*num//den
        wh[b]=(wh[b]*num+den-1)//den
        mass+=2*(cc*wl[b]//SCALE)
    assert wh[0]<=SCALE and wh[1]<=SCALE and min(wl)>=0
    good=SCALE-up(discount)+max(shared)
    assert up(discount)==down(discount)
    bad=cap*(2*SCALE+small)
    cert=2000*SCALE*mass//max(2000*good,bad)
    return cert,shared.index(max(shared)),mass,good,Q(bad,2000)


def bands(plan,mode,discount,bar):
    worst=(SCALE,0)
    count=0
    for start,end,grids in plan:
        assert count+plan[0][0]==start
        top=89 if start>=386 else 87
        cap=722 if start<386 else 719 if start<400 else 690 if start<777 else 680
        use="wide" if start>=777 else mode
        table=price_table(start,end,top,grids,use)
        local=(SCALE,0)
        for n in range(start,end+1):
            row=settle(n,table,grids,top,cap,Q(discount))
            cert,cell,mass,good,bad=row
            if n in (298,299,300,326,327,386,387,777,1024) or n<298:
                print("ARMS",n,mode,"worst cell",cell,"mass >=",show(Q(mass,SCALE)),
                      "good <=",show_up(Q(good,SCALE)),"low <=",show_up(bad/SCALE),
                      "ratio >=",show(Q(cert,SCALE),12))
            local=min(local,(cert,n))
            count+=1
        print("CERT",start,end,"min >=",show(Q(local[0],SCALE),12),"n",local[1],flush=True)
        assert Q(local[0],SCALE)>Q(bar)
        if start>=777:
            assert Q(local[0],SCALE)>Q(".7714")
        worst=min(worst,local)
    print(mode,count,"min >=",show(Q(worst[0],SCALE),14),"n",worst[1])
    return worst


def reserve386():
    profile5(386,399,719)
    slice_profiles(400,776,[(0,0),(3,1),(8,2),(25,3),(56,4),(101,5),
                            (165,6),(263,7),(380,8),(776,8)],690)
    return bands([(386,399,96),(400,413,96),(414,435,48),(436,465,32),(466,496,24),
                  (497,569,32),(570,776,24),(777,1024,24)],'profile',0,'.75')


def reserve326():
    profile5(320,385,722)
    endpoints(320,385,0,'.04')
    plan=[(326,331,128),(332,339,80),(340,359,48),(360,385,32)]
    return min(bands(plan,'balanced',0,'.75'),bands(plan,'profile','.04','.75'))



XI=tuple(Q(i,1000) for i in (0,25,65,120,215,320,450,600,780,1000))


def tighten(R,ah,Z,D,hmin,t,proj,uw,diff,p,th,u):
    # Four distinct indices: 4 D2, hence 2 sqrt(alpha_+ Z).
    Rm=min(R,2*root(ah*Z))
    z01=proj+root(ah*(D-hmin))
    z10=1+t+Rm
    return Rm,p*(uw*diff*z01+2*uw**2*proj)**2,p*(uw*(th+u+diff*z10))**2


def negative_factor(j,q,hmin,ah,xlo,u,lo):
    return (j*q*hmin/ah)*(2*xlo/(HALF+u)**2)*lo/((HALF+u)*q*q*ah)/2


def refined_costs(u,lo,xlo,j,q,al,ah,gq,th,h,hmin,
                  cap,skew,poly,den,V,m,Z,delta1,delta2,
                  res,lim,gap,ell,eps,cross,c10,hits,nf_high):
    # p2/p1=(j-1)(q-1)/((n-2)(n-3)); p2/p1^2 maximal at j=q.
    assert (j-u)*(q-u)>=Q(1,8)
    ratio=(1-2*u)/(4*(1-3*u))
    A=2+6*u*u/(1-3*u)
    H=1+2*ratio
    assert 0<al<=ah and 1/q<=gq and cap<=th
    # Uniform bound Tr H^4 <= n^2 c_H^2, or couple via the quartic trace bound.
    ca=A+Q(1,4)+16*skew
    assert ca>0
    poly=min(poly,ca*V**2+u*(H*(gq/al)**2*V+64*V**3))
    if 16*j*q*hmin/q>=H*(1-th):
        # 4b>=beta over the ENTIRE box, theta can be n*Theta.
        hits[3]+=1
        assert hmin>0 and th-(1-th)*cap>=0
        plus=H*(th-(1-th)*cap)/(j*q*hmin)
        signed=16*(gq if cap>=0 else 1/q)*cap
        assert signed==16*max(gq*cap,cap/q)
        top=plus+signed
        signed_top=(u/al if top>=0 else lo*lo/ah)*top
        assert signed_top==max(u*top/al,lo*lo*top/ah)
        coeff=A+Q(1,4)+signed_top
        assert coeff>0
        poly=min(poly,(coeff+64*u*V)*V**2)
    perp=A*V**2+u*2*ratio*(gq/al)**2*V
    if c10<0:
        nf=negative_factor(j,q,hmin,ah,xlo,u,lo)
        assert 0<=nf<=nf_high and nf*c10==max(nf*c10,nf_high*c10)<=0
        cross+=nf*c10
        hits[2]+=int(nf>0)
    upper=0
    for left,right in zip(XI,XI[1:]):
        assert 0<=left<right<=1 and delta2>=4*m
        delta=root((delta1*h+(delta2-4*m*left)*Z)/al)
        eta2=u*lim**2*(res**2+poly/den**2+2*res*root(right*perp)/den)
        charge=joint_cost(gap,lim,delta,ell,eps,min(cross,delta*ell))
        upper=max(upper,up(eta2+charge))
    return upper


def assault298():
    profile5(298,325,722)
    endpoints(298,325,0,'.04')
    endpoints(298,325,5,'.055')
    plan=[(298,305,64),(306,313,48),(314,325,40)]
    two=bands(plan,'second','.04','.75')
    three=bands(plan,'profile','.055','.75')
    one=bands([(298,300,224),(301,305,160),(306,313,96),(314,325,64)],'strong',0,'.75')
    return min(one,two,three)


# Complex rational matrices represented exactly by 2-by-2 real blocks.
def clean(row):
    return {j:x for j,x in row.items() if x}


def Id(size):
    return [{i:ONE} for i in range(size)]


def T(A,m=None):
    B=[{} for _ in range(len(A) if m is None else m)]
    for i,row in enumerate(A):
        for j,x in row.items():
            B[j][i]=x
    return B


def add(*terms):
    B=[{} for _ in terms[0][1]]
    for c,A in terms:
        assert len(A)==len(B)
        for r,row in zip(B,A):
            for j,x in row.items():
                r[j]=r.get(j,0)+c*x
    return list(map(clean,B))


def mm(A,B):
    C=[]
    for row in A:
        z={}
        for k,x in row.items():
            for j,y in B[k].items():
                z[j]=z.get(j,0)+x*y
        C.append(clean(z))
    return C


def tr(A):
    return sum((row.get(i,0) for i,row in enumerate(A)),Q(0))/2


def tau(A):
    return 2*tr(A)/len(A)


def square(A):
    return sum((x*x for row in A for x in row.values()),Q(0))/len(A)


def psd(A):
    assert A==T(A)
    B=[dict(row) for row in A]
    for i,row in enumerate(B):
        d=row.get(i,0)
        assert d>=0
        if not d:
            assert not row
        else:
            for j,x in row.items():
                if j!=i:
                    assert j>i
                    for k,y in row.items():
                        B[j][k]=B[j].get(k,0)-x*y/d
                    B[j]=clean(B[j])


def spectral(A,candidates):
    # Derive and certify a full orthogonal spectral resolution; reject missed roots.
    assert A==T(A)
    I=Id(len(A))
    vals=sorted(set(map(Q,candidates)))
    # Newton annihilator, then synthetic division by each possible eigenvalue.
    factors=[add((1,A),(-x,I)) for x in vals]
    pref=[I]
    for F in factors:
        pref.append(mm(F,pref[-1]))
    assert not any(pref[-1])
    R=I
    pieces={}
    for i in reversed(range(len(vals))):
        E=mm(pref[i],R)
        if any(E):
            v=vals[i]
            P=add((ONE/prod(v-w for w in vals if v!=w),E))
            assert mm(P,P)==P and P==T(P) and mm(A,P)==add((v,P))
            assert tr(P)>0 and tr(P).denominator==1
            pieces[v]=P
        R=mm(R,factors[i])
    assert add(*[(1,P) for P in pieces.values()])==I
    return pieces


def apply_function(spec,fn):
    return add(*[(fn(x),P) for x,P in spec.items()])


def entry(A,r,c):
    return A[2*r].get(2*c,Q(0)),A[2*r+1].get(2*c,Q(0))


def put(A,r,c,xy):
    x,y=xy
    for i,j,z in ((2*r,2*c,x),(2*r+1,2*c+1,x),(2*r+1,2*c,y),(2*r,2*c+1,-y)):
        if z:
            A[i][j]=A[i].get(j,0)+z


def frame(n,kind,imag):
    # Physical F = product of n independent cells of row 1.
    # d/dx_{1,i} -> z_i, every row-pair differential annihilates the target.
    vec=[]
    pairs=list(combinations(range(n),2))
    if kind in ('three','flip'):
        for a,b in combinations(range(n//2),2):
            vec.append({(2*a+i,2*b+j):(-1 if kind=='flip' and i and a==0 and b==1 else 1)
                        for i in range(2) for j in range(2)})
        vs={Q(0)}
        for i in range(n//2):
            h=Q(n//2-1,2)-int(kind=='flip' and i==0)
            vs={v+s*h for v in vs for s in (-1,0,1)}
        vb=list(map(Q,range(len(vec)+1)))
    elif kind=='phase':
        assert imag
        # Relative phase (-7+24i)/25 cannot be removed by any vertex rephasing.
        vec=[{(0,2):1,(1,2):1},{(0,3):25,(1,3):(-7,24)},{(4,5):1}]
        vs=[0,Q(3,5),Q(-3,5)]
        vb=[x+b for b in (0,1) for x in (0,1,2,Q(2,5),Q(8,5))]
    elif kind=='oblique':
        vec=[{(0,2):3,(1,2):4},{(0,3):1},{(4,5):1}]
        vs=[0,Q(12,25),Q(-12,25)]
        vb=[x+b for b in (0,1) for x in (0,1,2,Q(2,5),Q(8,5))]
    else:
        assert kind=='triangle'
        vec=[{(0,3):1,(1,3):1,(2,3):1},{(4,5):1}]
        vs=[0,Q(2,3),Q(-1,3)]
        vb=[x+b for b in (0,1) for x in (0,Q(1,3),1,Q(4,3))]
    def phase(e,a):
        if kind=='phase':
            return tuple(map(Q,a)) if isinstance(a,tuple) else (Q(a),Q(0))
        return (0,Q(a)) if imag and 1 in e else (Q(a),0)
    polys=[({e:phase(e,a) for e,a in row.items()},sum(a*a+b*b for e,x in row.items() for a,b in [phase(e,x)]))
           for row in vec]
    def multiplier(L,ix,poly):
        A=[{} for _ in range(2*len(ix))]
        for i,S in enumerate(L):
            for (a,b),z in poly.items():
                if a not in S and b not in S:
                    put(A,ix[tuple(sorted((*S,a,b)))],i,z)
        return A
    def operators(j):
        L=list(combinations(range(n),j))
        ix={s:i for i,s in enumerate(combinations(range(n),j+2))}
        return [(multiplier(L,ix,p),norm) for p,norm in polys]
    P=add(*[(Q(1,r),mm(M,T(M,2))) for M,r in operators(0)])
    assert P==T(P)==mm(P,P) and tr(P)==len(vec)
    if imag:
        assert any(j%2!=i%2 for i,row in enumerate(P) for j in row)
    if kind=='phase':
        z,w=[entry(P,pairs.index((0,i)),pairs.index((1,i))) for i in (2,3)]
        assert z[0]*w[1]!=z[1]*w[0]
    return pairs,P,operators,vs,vb


def invariants(n,pairs,P):
    d=tr(P)
    H=[{} for _ in range(2*n)]
    deg=[Q(0)]*n
    D=[Q(0)]*3
    for i,e in enumerate(pairs):
        for a in e:
            deg[a]+=entry(P,i,i)[0]
        for j,f in enumerate(pairs):
            x,y=entry(P,i,j)
            diff=set(e)-set(f)
            D[len(diff)]+=x*x+y*y
            if len(diff)==1:
                put(H,next(iter(diff)),next(iter(set(f)-set(e))),(x,y))
    H=list(map(clean,H))
    assert H==T(H) and sum(D)==d
    C=tr(mm(H,H))
    V1=sum((x-2*d/n)**2 for x in deg)
    Z2=D[0]-d*d/comb(n,2)-V1/(n-2)+D[2]
    H0=D[1]-C/(n-2)
    assert min(V1,Z2,H0)>=0 and H0+Z2+C/(n-2)+V1/(n-2)==d-d*d/comb(n,2)
    return H,C,max(deg),V1,Z2,H0


def swap(n,j,H):
    ix={s:i for i,s in enumerate(combinations(range(n),j))}
    S=[{} for _ in range(2*len(ix))]
    for L,i in ix.items():
        for v in L:
            for w in range(n):
                if w not in L:
                    put(S,ix[tuple(sorted(set(L)-{v}|{w}))],i,entry(H,w,v))
    assert S==T(S)
    return S


def matrix_round(n,kind,imag):
    pairs,P,ops,vs,vb=frame(n,kind,imag)
    d=tr(P)
    H,C,theta,V1,Z2,H0=invariants(n,pairs,P)
    H2=mm(H,H)
    DH=sum(entry(H2,i,i)[0]**2 for i in range(n))
    UH=sum((x*x+y*y)**2 for i in range(n) for j in range(n) for x,y in [entry(H,i,j)])
    h3,h4=tr(mm(H2,H)),tr(mm(H2,H2))
    assert UH<=DH and h4<=(n-theta)*h3+n*theta*C
    psd(mm(add((1,H),(theta,Id(2*n))),mm(add((n,Id(2*n)),(-1,H)),H2)))
    raw=star_diagnostics(n,pairs,P,H,C,theta,V1,h3,h4)
    counts=[0]*6
    for j in range(2,n-1):
        q=n-j
        f=d*q*(q-1)/(n*(n-1))
        g=Q(n*(n-1),q*(n-2))/d
        p=Q(j*q,n*(n-1))
        z=p*Q((j-1)*(q-1),(n-2)*(n-3))
        assert p<=8*z
        arrows=ops(j)
        B=add(*[(1/(f*r),mm(T(M,2*comb(n,j)),M)) for M,r in arrows])
        S=swap(n,j,H)
        X=add((-g,S))
        I=Id(len(X))
        Y=add((1,I),(-1,B),(-1,X))
        X2=mm(X,X)
        v=tau(X2)
        x3=tau(mm(X2,X))
        x4=square(X2)
        assert tau(X)==0 and v==g*g*p*C and x3==-p*g**3*h3
        assert x4==g**4*(3*z*C**2+(p+2*z)*h4+8*z*(UH-2*DH))  # fourth-moment identity (Lemma 6)
        beta=(1+2*z/p)*g*(n-theta)
        gamma=(1+2*z/p)*g*g*n*theta
        assert x4<=3*z/p**2*v*v+gamma*v-beta*x3  # fourth-moment bound (Lemma 6)
        assert tau(Y)==tau(mm(X,Y))==0
        nu=square(Y)
        L=Q(n*(n-1)*j,q*(n-2)**2)
        Mq=Q(n*(n-1)*j*(j-1),q*(q-1)*(n-2)*(n-3))
        assert nu==(L*V1+Mq*(Z2+H0))/d**2
        # Y_(1,1) against X^2_(1,0), even when V1 is nonzero.
        labels=list(map(set,combinations(range(n),j)))
        check_conditioned(n,j,arrows,S,H,B,f,raw,labels)
        def one(A):
            return [{k:x for k,x in row.items() if len(labels[k//2]-labels[i//2])==1}
                    for i,row in enumerate(A)]
        T1=one(X2)
        Y1=one(Y)
        assert square(T1)==g**4*p*(h4-DH) and square(Y1)==Mq*H0/(d*d)
        assert tau(mm(Y1,T1))==0
        rp=x4-v*v-square(T1)
        assert 0<=rp<=g**4*((3*z-p*p)*C**2+2*z*n*n*C)
        yx=tau(mm(Y,X2))
        assert yx*yx<=(nu-square(Y1))*rp
        if V1==0:
            xi=Z2/(Z2+H0) if Z2+H0 else Q(0)
            assert yx*yx<=nu*xi*rp
        sx=spectral(X,[-g*v0 for v0 in vs])
        sb=spectral(B,[v0/f for v0 in vb])
        assert min(sb)>=0
        counts[0]+=1
        counts[1]+=int(0 in sb)
        counts[2]+=int(mm(X,B)!=mm(B,X))
        counts[3]+=int(V1==0 and square(Y1)>0 and yx!=0)
        counts[4]+=int(x3!=0)
        if not V1:
            assert h4<=(n-1-2*theta)*h3+(n-1-theta)*theta*C
            assert -h3<=C*(theta-C/d+1-2*theta)+n*theta**2*(n+1-theta)
        for lim in map(Q,('1.09','1.12','1.20','1.22','1.28')):
            a=1-1/lim
            W=apply_function(sb,lambda x:min(lim,1/x) if x else lim)
            for ev in sb:
                g0=min(lim*ev,ONE)
                u0=ONE if ev==0 else min(ONE,1/(lim*ev))
                # Direct scalar functional calculus check for the noncommutative spectral shift lemma.
                assert lim*u0*g0*(ev-1)<=1-lim*u0**2+(lim-1)*(1-g0)**2
                if lim==Q('1.28'):
                    for w0 in (Q(1,2),ONE,Q(7,4)):
                        test_tail(lim,ev,w0)
            if 0 in sb:
                assert mm(W,sb[0])==add((lim,sb[0]))
            loss=add((1,I),(-1,mm(W,B)))
            assert loss==apply_function(sb,lambda x:max(0,1-lim*x))
            eta=square(loss)
            pos=apply_function(sx,lambda x:max(0,x-a))
            actual=square(pos)
            assert actual<=x4/(16*a*a)
            k=x3/v if v else Q(0)
            for u,b in ((2*a,4*v),(a+v,0),(3*a,beta/4+v)):
                den,c=polynomial(a,u,b)
                PX=add((1,X2),(2*b,X),(-c,I))
                A=add((1,X),(-u,I))
                Z=add((1,PX),(-den,X),(a*den,I))
                assert Z==mm(A,T(A))
                val=square(PX)
                assert val==x4-v*v+(v-c)**2+4*b*v*(b+k)
                assert actual*den**2<=val
                if 4*b>=beta:
                    assert val<=(3*z/p**2-1)*v*v+(v-c)**2+(gamma+4*b*b+(4*b-beta)*k)*v
                direct=square(add((1/den,PX),(1,Y)))
                assert direct==nu+val/den**2+2*yx/den and eta<=lim**2*direct
                counts[5]+=1
            # Second safe-truncation bound (Prop. 3), with outward brackets in the direction that
            # makes each direct comparison harder, including the signed term.
            dl,du,b,c=tangent(a,v)
            val=x4-v*v+v*v/4+64*v**3+16*k*v*v
            assert val==square(add((1,X2),(2*b,X),(-c,I)))
            assert actual*du**2<=val
            assert eta<=lim**2*(nu+val/du**2+2*yx/(du if yx>=0 else dl))
            if lim==Q('1.28'):
                dl,du,b,c=tangent(a,v,extra=True)
                value=square(add((1,X2),(2*b,X),(-c,I)))
                assert value==x4-v*v+(v-c)**2+4*b*b*v+4*b*x3
                assert actual*du**2<=value
                assert eta<=lim**2*(nu+value/du**2+2*yx/(du if yx>=0 else dl))
                if q>j+2:
                    centered_matrix(n,j,ops,H,d,B,I,W,loss,V1,Z2,H0)
                    A=add(*[(Q(n*(n-1),j*(j-1))/(d*r),mm(M,T(M,2*comb(n,j-2))))
                            for M,r in ops(j-2)])
                    shift=(Q(q,j+2)-1)/2
                    gj2=Q(n*(n-1),(j+2)*(n-2))/d
                    gj=Q(n*(n-1),j*(n-2))/d
                    Dp=add((1,A),(gj2-gj,S),(-1-shift,B),(shift,I))
                    mr=Q(q*(q-1),j*(j-1))
                    exact=(L*(Q(q,j)+1+shift)**2*V1+Mq*((mr-1-shift)**2*Z2+
                            (mr+1+shift)**2*H0))/d**2+p*(gj2-(1+shift)*g)**2*C
                    assert tau(Dp)==0 and square(Dp)==exact
            if n==6 and kind=='three' and j==2 and lim==Q(6,5):
                assert {x:tr(E) for x,E in sx.items()}=={Q(-5,4):3,0:9,Q(5,4):3}
                assert {x:tr(E) for x,E in sb.items()}=={0:3,Q(5,6):9,Q(5,2):3}
                assert -max(sx)==Q(-5,4)<-g*theta==Q(-5,8)
                assert (actual,eta,nu)==(Q(169,720),Q(1,5),Q(1,24))
                print("six slots complex",imag,"Tmin=-5/4 < -5/8 | positive^2, eta^2, nu^2",actual,eta,nu)
    return counts


def matrices():
    for imag in (False,True):
        rows=[matrix_round(n,kind,imag) for n in range(6,10)
              for kind in ('three','flip','oblique','triangle')]
        if imag:
            rows.extend(matrix_round(n,'phase',True) for n in range(6,10))
        stats=list(map(sum,zip(*rows)))
        print("matrix_round complex",imag,"arrows/kernel/noncommuting/Y11+YX2/skew/identities",*stats)
        assert min(stats)>0
        negative_matrix(imag)



def gaussian(x,y):
    a,b=x
    c,d=y
    return a*c-b*d,a*d+b*c


def negative_matrix(imag):
    # The same physical row model, n=32. Pair blocks of 4 full directions
    # on distances 1..3 and the symmetric rank-one direction on distance 4.
    n,j=32,14
    q=n-j
    edges=list(combinations(range(n),2))
    index={e:i for i,e in enumerate(edges)}
    def edge(i,k):
        return index[tuple(sorted((i,k)))]
    P=[{} for _ in range(2*len(edges))]
    for a,b in combinations(range(n//2),2):
        dist=min(b-a,n//2-b+a)
        block=[(edge(2*a+i,2*b+k),i+k) for i in range(2) for k in range(2)]
        if dist<=3:
            for r,_ in block:
                put(P,r,r,(ONE,0))
        elif dist==4:
            for r,s in block:
                for l,h in block:
                    z=((1,0),(0,1),(-1,0),(0,-1))[(s-h)%4 if imag else 0]
                    put(P,r,l,(Q(z[0],4),Q(z[1],4)))
    assert T(P)==P==mm(P,P) and tr(P)==208
    H,C,theta,V1,Z2,H0=invariants(n,edges,P)
    d=tr(P)
    assert V1==0 and theta==13 and mm(H,H)==Id(2*n)
    assert (entry(H,0,1)[1]!=0)==imag
    # Rebuild the (1,0) part of M* S' M - F S by conditional matrix entries.
    # For v occupied, u empty, R=L-v+u. Only Huv != 0 is needed.
    p=Q(j*q,n*(n-1))
    g1=Q(n*(n-1),(j+2)*(n-2))/d
    g2=Q(n*(n-1),q*(n-2))/d
    f=d*q*(q-1)/(n*(n-1))
    E=Q(q-1,n-2)
    EE=E*Q(q-2,n-3)
    OE=E*Q(j-1,n-3)
    direct=[{} for _ in range(2*n)]
    implied=[{} for _ in range(2*n)]
    four=Q(0)
    for i,e in enumerate(edges):
        for r,x in P[2*i].items():
            if set(e).isdisjoint(edges[r//2]):
                four+=4*x*x
    ordered=Q(0)
    for i,(a,b) in enumerate(edges):
        for (c,k),r in index.items():
            if a not in (c,k) and b not in (c,k):
                for ii,uu in ((a,b),(b,a)):
                    for vv,kk in ((c,k),(k,c)):
                        x,y=entry(P,edge(ii,uu),edge(vv,kk))
                        ordered+=x*x+y*y
    assert 0<ordered==four
    for v in range(n):
        u=v^1
        h=entry(H,u,v)
        ev=Q(0)
        free=Q(0)
        R=[i for i in range(n) if i not in (v,u)]
        for i in R:
            ev+=entry(P,edge(v,i),edge(v,i))[0]
        for i,k in combinations(R,2):
            free+=entry(P,edge(i,k),edge(i,k))[0]
        link=[Q(0),Q(0)]
        for k in R:
            l=k^1
            w=gaussian(entry(H,l,k),entry(P,edge(u,k),edge(v,l)))
            for t in range(2):
                link[t]+=w[t]
        # Multiplication on both sides with the switch in the target first,
        # then separately switching the input before applying F.
        left=[EE*(free*x+y) for x,y in zip(h,link)]
        right=[(EE*free+E*ev)*x+OE*y for x,y in zip(h,link)]
        put(direct,u,v,tuple(x-y for x,y in zip(left,right)))
        put(implied,u,v,tuple(E*(-x*ev+Q(q-j-1,n-3)*y) for x,y in zip(h,link)))
    assert direct==implied
    mixed=n*n*p*(g1-g2)*g1/f*tr(mm(T(H),direct))
    U=Q(1,n)
    al=d/n**2
    h=C/(n*d)
    th=theta/n
    Z=(Z2+H0)/d
    t,lo=root(U),root(U,False)
    x,xlo=(q-j-2)*t/2,(q-j-2)*lo/2
    J=HALF-x*t-U
    Qh=1-J
    c10=-2*al+2*U+(2*x*t+U)/(1-3*U)*(1+t+min(root(2*th),2*root(al*Z)))
    nf=negative_factor(J,Qh,h,al,xlo,U,lo)
    physical=n*n*p*(g1-g2)*g1/f*E*n*C
    assert 0<nf<physical and c10<0
    assert mixed<=physical*c10<nf*c10<0
    # Flipping the endpoint at a negative coefficient gives an invalid
    # bound for the same physical mixed trace if the upper factor is loose.
    assert 16*physical*c10<mixed
    print("matrix_round signed complex",imag,"4D2",four,"mixed",mixed,"<= bound <",show_up(nf*c10))


def flow(cells):
    # Adversarial capacitated bipartite instances. Round total demand UP.
    k=len(cells)
    slots=set(cells)
    assert len(slots)==k and k>=94
    scale=1000
    h=(k-4)*scale+1+isqrt(4*k*scale**2-1)
    adj=[[] for _ in range(2*k+2)]
    source,sink=2*k,2*k+1
    def connect(a,b,z):
        adj[a].append([b,z,len(adj[b])])
        adj[b].append([a,0,len(adj[a])-1])
    C=[]
    for i,(x,y) in enumerate(cells):
        C.append([])
        for j,(v,w) in enumerate(cells):
            z=0 if i==j else 1+int(x==v or y==w or (x,w) not in slots or (v,y) not in slots)
            C[i].append(z*scale)
            connect(i,k+j,z*scale)
        assert sum(C[i])>h
    for i in range(k):
        connect(source,i,h)
        connect(i+k,sink,h)
    total=passes=0
    while total<k*h:
        depth=[-1]*len(adj)
        depth[source]=0
        queue=[source]
        for i in queue:
            for j,z,_ in adj[i]:
                if z and depth[j]<0:
                    depth[j]=depth[i]+1
                    queue.append(j)
        assert depth[sink]>0
        ptr=[0]*len(adj)
        def send(i,budget):
            if i==sink:
                return budget
            while ptr[i]<len(adj[i]):
                e=adj[i][ptr[i]]
                j,z,r=e
                if z and depth[j]==depth[i]+1:
                    amount=send(j,min(z,budget))
                    if amount:
                        e[1]-=amount
                        adj[j][r][1]+=amount
                        return amount
                ptr[i]+=1
            return 0
        while (inc:=send(source,h)):
            total+=inc
        passes+=1
    F=[[C[i][j]-adj[i][j][1] for j in range(k)] for i in range(k)]
    assert total==k*h and all(sum(row)==h for row in F)
    assert all(sum(col)==h for col in zip(*F))
    assert all(0<=F[i][j]+F[j][i]<=2*C[i][j] for i in range(k) for j in range(k))
    return passes


def flow_checks():
    # Lemma 4 flow check: r>=.4k >=54. Smaller r forces ab>=k^2/20.
    k=135
    assert Q(2,5)*k==54 and (54-9)**2>36*54
    assert Q(1,2)*(Q(3,5)-HALF)==Q(1,20)
    assert 2*(root(Q(2,5)*k)+3)<root(Q(1,20),False)*k
    tests=[[(i//w,i%w) for i in range(k)] for k,w in
           [(135,135),(135,15),(135,12),(136,17),(144,12),(167,13)]]
    tests.append([(i,j) for i in range(12) for j in range(12) if i!=j or i>=9])
    tests.append([(i,j) for i in range(11) for j in range(11)]+[(11,i) for i in range(14)])
    print("Lemma 4 k>=135 | maximum flows (k, phases)",[(len(S),flow(S)) for S in tests])
    for n in (6,10,135):
        words={}
        for i in range(1,n+1):
            for j in range(1,n+1):
                wt=2**i+2**(n+1+j)
                assert wt not in words
                words[wt]=i,j
        assert len(words)==n*n
        assert 2**(n+1)<2**(n+2)
    # The finite scaling is epsilon-accurate in BOTH V1 and theta.
    assert (53-9)**2>36*53 and 2*(root(52)+3)<21 and 94-52==42
    assert flow([(i//10,i%10) for i in range(94)])>0
    for k in range(94,389):
        d=((k*(k-4))+isqrt(4*k**3))//4
        assert 4*d<=k*(k-4)+2*k*root(k) and 4*d<k*k*(1+(2*root(k,False)-3)/(k-1))
        # (B) finite degree error ||g|| <= h implies both desired slacks.
        err=Q(1,10**8)
        h=err/(2*d+1)
        assert Q(2*d,k)*HALF+h<=Q(d,k)+err
        assert 2*d*h+h*h<=err  # ideal centered degree norm <= d in these windows


def bridge():
    starts=[]
    for n in range(2,326):
        k=(n-1)//2
        D=comb(n,k)
        G=2**(n-1)
        t0=D*D+sum(comb(n,j)**2 for e in (k,n-k) for j in range(e-2,-1,-2))
        assert 2*t0==comb(2*n,n)-(0 if n%2 else comb(n,n//2))
        bound=(t0+D-1)//D
        if n<=12:
            starts.append(bound)
        assert 2*bound**2>=G**2
    assert starts==[2,4,8,13,31,50,115,193,440,764,1707]
    base=max(root(325)*(1-root(HALF,False)),root(776)/4,32*(1-Q(".7714")))
    assert base<Q("7.68") and root(1025,False)*(1-Q(".75019"))>Q("7.68")
    print("D_n n=2..12",starts,"| low-order rate bridge n<=1024 C <=",show_up(base))
    return base



# Second kernel. Compute a single arrow in the original, unscaled units.
# No position envelope, no division by n^-1/2, no call to price_table.
def local_arrow(n,j,d,balanced,Vbar,boxes,s,lim,shift,side):
    dual=side is not None
    assert (not balanced) or Vbar == 0
    if dual:
        assert shift and n<216 and side in ("low","high","plain")
    q=n-j
    d=Q(d)
    theta=2*d/n if balanced else d/((n-5)//2)
    a=1-1/lim
    slope,intercept=(Q(3),Q(5,8)) if shift else (Q(4),HALF)
    step_rad=2*slope*a-intercept
    assert step_rad>0
    points=[ONE]
    for i in range(3):
        points.append(points[-1]*Q((j-i)*(q-i),(n-2*i)*(n-2*i-1)))
    p,z=points[1:3]
    assert 3<=j<q-1 and 8*z>=p and a>=Q(1,16)
    f=d*q*(q-1)/(n*(n-1))
    gj=Q(n*(n-1),(j+2)*(n-2))/d
    gq=Q(n*(n-1),q*(n-2))/d
    sigma=gj/gq-1
    def L(r):
        return Q(n*(n-1)*(n-r),r*(n-2)**2)
    def M(r):
        return Q(n*(n-1)*(n-r)*(n-r-1),r*(r-1)*(n-2)*(n-3))
    def fall(x,i):
        return prod(range(x-i+1,x+1))
    def u(r,k,l):
        return Q(0) if k<l else Q(fall(q-r-l,k-l),fall(n-2*r-2*l,k-l))
    coeff={}
    for r in range(3):
        for l in range(4-r):
            if r+l:
                t,v=u(r,2-r,l),u(r,3-r,l)
                coeff[r,l]=t,abs(2*v-t),2*v
    def term(r,l,A,B,D):
        t0,t1,t2=coeff[r,l]
        return points[r+l]*(t0*A+t1*B+t2*D)**2
    R=root(2*theta)
    rn=root(n)
    t2=theta*(n-theta)
    fixed=[term(0,2,0,R,root(2)*(theta+root(theta))),term(0,3,0,0,root(3)*R),
           term(1,2,0,0,root(2)*R),term(2,0,root(2)*R,rn*R,0),term(2,1,0,0,R)]
    a11err=term(1,1,R,rn+R,1+R)
    Bsum=d-d*d/comb(n,2)
    out=[]
    neg=0
    peak=n-1-theta if balanced and shift else Q(n)
    assert theta<peak
    beta=(1+2*z/p)*gq*(peak-theta)
    gamma=(1+2*z/p)*gq*gq*peak*theta
    mr=Q(q*(q-1),j*(j-1))
    assert mr>=1+sigma and M(j)==mr**2*M(q)
    for k in range(boxes):
        Cl=Bsum*(n-2)*k/boxes
        Ch=Bsum*(n-2)*(k+1)/boxes
        Z=Bsum-Cl/(n-2)
        # X second moment interval and Lemma 6 fourth-moment bounds
        vl,vh=p*gq*gq*Cl,p*gq*gq*Ch
        assert a+a*a/root(a*a+step_rad*vh)>slope*vh
        den,_,b0,c0=tangent(a,vl,extra=shift)
        assert b0==slope*vl and c0==intercept*vl
        S=min(theta-Cl/(n*theta),
              theta-Cl/d+root(2*d+2*n-4*d*d/n**2-2*Cl/n))
        if balanced and shift and Cl:
            S=min(S,theta-Cl/d+1-2*theta+n*theta**2*(n+1-theta)/Cl)
        if balanced and shift and side=='high':
            S=min(S,-Q(56,100)*n)
        kap=gq*S
        A=3*z/(p*p)-1
        assert A+(1-intercept)**2+4*slope*kap>0
        base=(A+(1-intercept)**2+4*slope*kap)*vh**2+4*slope**2*vh**3
        rp=A*vh**2+2*z/p*(gq*peak)**2*vh
        raw=base+(1+2*z/p)*(gq*peak)**2*vh
        if 4*slope*vl>=beta:
            assert gamma-beta*kap>=0
            raw=min(raw,base+(gamma-beta*kap)*vh)
        mu=gj*(q-j-2)*Ch/(d*(n-2))
        muE=((L(j+2)+Q(n*(n-1),(n-2)**2))*Vbar+
            (M(j+2)+Q(n*(n-1),(n-2)*(n-3)))*Z)/d**2
        s0=s-lim*muE if dual else s
        gap=s0-lim*lim*mu
        oldden=den
        assert gap>0
        absorb=s0 if dual else gap
        w=min(sigma,Q(7,4)*absorb) if shift else Q(0)
        assert 0<=w<=sigma and lim<=2
        penalty=gap+(lim-1)*w
        extra_tail=Q(0)
        if w>absorb:
            cut=(absorb+(lim-1)*w)/(lim*(w-absorb))
            assert cut>1
            extra_tail=(w-absorb)/(4*cut*(cut-1))
        # Star bound on ||m-C/n||/sqrt(C); scaled edge-variance term.
        em=root(t2-Cl/n)
        if balanced and shift and side=='low':
            em=min(em,root(max(0,theta*(Q(56,100)*n+theta)-Cl/n)))
        if Cl:
            for _ in range(5):
                cauchy=max(0,root(Cl,False)/n-em*root((Bsum-Cl/n)/Cl))
                em=min(em,root(max(0,t2-Cl/n-n*cauchy**2)))
        ts=min(root(t2),root(em**2+Ch/n))
        Rm=min(rn*R,2*root(Z))
        a01=term(0,1,0,em+root(Bsum-Cl/n),em)
        a11=term(1,1,R,rn+R,ts+1+R)
        rho=Q(q-j-1,n-3)
        R10=peak+rn+Rm
        b10=term(1,0,theta+1,R10,0)
        shared=p*Q(q-1,n-2)**2
        b10=min(b10,shared*(root(theta**2*(1+2*rho)+rho**2*peak**2)+2+rho*(rn+Rm))**2)
        F=gj*root(Ch)/f
        ell=F*root(sum(fixed)+a01+a11+b10)
        # (0,1), (1,0), (1,1), (0,2)+(2,0) for D_j-w(B-I).
        D01=root(Vbar*L(q))*(Q(q,j)+1+w)/d
        D10=root(p*Ch)*gq*(sigma-w)
        rem=root(M(q)*Z)*(mr+1+w)/d
        orient=(mr-1-w)/(mr+1+w)
        assert orient>=0 and L(j)==L(q)*Q(q,j)**2
        mix10=D10*F*root(b10)
        if Cl or not Vbar:
            c10=-2*d/n+2+rho*R10+(em*root(Vbar/Cl) if Vbar else 0)
            factor=p*gq*(sigma-w)*gj/f*Q(q-1,n-2)
            signed=factor*c10*(Cl if c10<0 else Ch)
            assert signed==max(factor*c10*Cl,factor*c10*Ch)
            neg+=int(signed<0)
            mix10=min(mix10,signed)
        tail=orient**2*(fixed[0]+fixed[3])
        mrem=min(root(a11+tail),root(a11err+tail)+
                  2*u(1,2,1)*root(z*Ch/Z)*(1+Q(n,n-2)))
        omega=mix10+F*(D01*root(a01)+rem*mrem)
        eps=root(comb(n,2)*((L(j)-L(j+2))*Vbar+(M(j)-M(j+2))*Z)/d**3)
        ce=root(lim**3)*eps
        nu2=(L(q)*Vbar+M(q)*Z)/d**2
        toll=extra_tail*(vh+nu2)
        if w>absorb:
            moment=(A+1)*vh**2+(1+2*z/p)*(gq*peak)**2*vh
            toll=min(toll,2*extra_tail*(root(nu2)+root(moment)/(2*(cut-1)))**2)
        if dual:
            a2=a+(2-lim)*w/(2*lim*(1+w))
            assert a<=a2<1
            den=tangent(a2,vl,extra=True)[0]
            assert den>=oldden
        val=Q(0)
        for xi0,xi1 in zip(XI,XI[1:]):
            # max of eta and growth at opposite ends of the SAME xi cell
            eta=lim**2*(nu2+raw/den**2+
                 2*root((L(q)*Vbar+M(q)*xi1*Z)*rp)/(den*d))
            if dual and balanced:
                er=R
                Ds=root(theta)+HALF
                if Cl:
                    er=min(R,2*root(xi1*Z*t2/Cl))
                mixa=term(1,1,Ds,rn+er,ts+HALF+er)
                err1=term(1,1,Ds,rn+er,HALF+er)
                assert mixa<=a11
                ell=F*root(sum(fixed)+a01+mixa+b10)
                lcap=1+peak/(n-2)
                if Cl:
                    lcap=min(1,theta/(n-1)+theta*root(2*xi1*Z/Cl))+peak/(n-2)
                improved=root(err1+tail)+2*u(1,2,1)*root(z*Ch/Z)*lcap
                omega=mix10+F*rem*min(mrem,improved)
            delta=root(D01**2+D10**2+rem**2*(1-xi0*(1-orient**2)))
            cross=min(omega,delta*ell)
            r=min(ONE,lim*ell/delta)
            assert r>0
            ll=1+1/(r*(2+r))
            c0=lim*root((1+r/(r+2))*delta**2+ll*lim**2*ell**2+
                        2*(1+r)/(2+r)*lim*cross)
            if not dual:
                c=c0+ce
                # Keep the n>=216 and n>=298 checks independent of the Segment 5 two-mean coupling.
                part=c**2/(2*(penalty+root(penalty**2+c*c0/ll,False)))
                val=max(val,(1+(lim-1)*w)*eta+part+toll)
                continue
            # Segment 5: center the E test as well, keeping the two means coupled.
            eta0=lim**2*(nu2+raw/oldden**2+
                 2*root((L(q)*Vbar+M(q)*xi1*Z)*rp)/(oldden*d))
            f1=Q(3,5)
            f2=Q(4,5)
            d0=1+f1/(1-f1)*eta0
            d1=1+f2/(1-f2)*eta0/lim
            # Only form the weighted square with upper bounds in BOTH summands.
            c0p=c0*root(d0)
            cep=ce*root(d1)
            tau0=(1/ll+f1/(1+r)**2)/d0
            tau1=f2/(lim*d1)
            assert 0<=tau0<=1 and 0<=tau1<=1
            c=c0p+cep
            part=c*c/(2*(penalty+root(penalty**2+c*(c0p*tau0+cep*tau1),False)))
            val=max(val,(1+w)*eta+part+toll)
        out.append(Q(up(val),SCALE))
    return out,neg


def direct(n,mode,boxes,discount,shift,cap=Q(".361"),first=19,last=87,
           lim=Q("1.22"),ra=Q(".30"),rb=Q("3.2")):
    k=n//2 if mode=='strong' else (n-5)//2
    assert k>=(94 if shift else 135)
    d=(k*(k-4)+isqrt(4*k**3))//4
    assert (4*d-k*(k-4))**2<=4*k**3<(4*d+4-k*(k-4))**2
    balanced=mode!='profile'
    Vbar=Q(0) if balanced else Q(".14")*4*d**2/(k*k)
    sides=(None,) if n>=216 else ('high','low') if balanced else ('plain',)
    cost=[Q(0)]*(len(sides)*boxes)
    weights={n//2:ONE,n//2+1:ONE}
    small=Q(0)
    test=neg=0
    for j in range(n//2-1,-1,-1):
        bi=Q(comb(n,j),comb(n,j+2))
        y=64*(n-2*j-2)
        # Search by squared inequalities, independent of the grid lookup.
        idx=next((i for i in range(first,last+1) if (i-1)**2*n<y*y<=i*i*n),0)
        frac=bi
        if idx:
            assert 25*(n-2*j)**2<=64*n
            rate=ra+rb*Q(2*idx-1,256)**2
            step=root(rate*rate/n)
            frac=1-step
            assert 1>=frac>bi
            prices=[]
            counter=0
            for side in sides:
                part,hits=local_arrow(n,j,d,balanced,Vbar,boxes,step,lim,shift,side)
                prices.extend(part)
                counter+=hits
            assert len(prices)==len(cost)
            cost=[x+weights[j+2]*v for x,v in zip(cost,prices)]
            small+=weights[j+2]*(frac-bi)
            test+=1
            neg+=counter
        weights[j]=frac*weights[j+2]
    mass=sum(comb(n,j)*weights[min(j,n-j)] for j in range(n+1))/(1<<n)
    assert all(0<=x<=1 for x in weights.values())
    good=1-Q(discount)+max(cost)
    bad=cap*(2+small)
    score=mass/max(good,bad)
    if not shift or 216<=n<=219 or n in (200,201,209) or score<Q(".751"):
        print("DIRECT",n,mode,boxes,"shift",int(shift),"arrows",test,"signed",neg,
              "mass",show(mass),"prices",show_up(good),show_up(bad),"min",show(score,12),flush=True)
    return score



def test_tail(lam,b,w,s0=ONE):
    # Pointwise inequality in the B eigenbasis at general positive scale s0.
    assert s0>0 and w>=0 and ONE<lam<2
    U=ONE if b==0 else min(ONE,ONE/(lam*b))
    G=min(ONE,lam*b)
    lhs=w*G*lam*U*(b-1)-s0
    rhs=-(s0+(lam-1)*w)*U**2+(lam-1)*w*(1-G)**2
    rem=Q(0)
    if w>s0:
        H=(s0+(lam-1)*w)/(lam*(w-s0))
        assert H>1
        rem=(w-s0)*max(0,b-H)/b if b>0 else Q(0)
        assert rem<=(w-s0)*(b-1)**2/(4*H*(H-1))
        assert rem<=(w-s0)*max(0,b-(1+H)/2)**2/(2*H*(H-1))
        rhs+=rem
    assert lhs<=rhs
    delta=(2-lam)*w/(2*(1+w))
    assert lhs+(1-G)**2<=-(s0+(lam-1)*w)*U**2+(1+w)*max(0,1-G-delta)**2+rem

def extension():
    profile5(216,297,726)
    for lo,hi,one,two in ((216,241,'.05','.064'),(242,297,'.046','.058')):
        endpoints(lo,hi,0,one)
        endpoints(lo,hi,5,two)
    for s0 in (Q(1,100),Q(1,50),Q(1,10),ONE):
        for b0 in (Q(0),Q(25,32),Q(1),Q(3,2),Q(2),Q(10),Q(1000)):
            test_tail(Q(32,25),b0,Q(7,4)*s0,s0)
    worst=(ONE,0)
    summary={}
    for n in range(216,298):
        early=n<=241
        boxes=192 if n<=219 else 112 if n<=225 else 56 if n<=233 else 36 if early else 24 if n<=257 else 16
        for mode,b,discount in [('strong',boxes,0),('second',16 if early else 12,'.05' if early else '.046'),
                                ('profile',28 if early else 20 if n<=257 else 14,'.064' if early else '.058')]:
            ans=direct(n,mode,b,discount,True,Q('.363'),last=92 if n<=237 else 87,
                       lim=Q('1.28'),rb=Q('3.4') if n<=237 else Q('3.2'))
            worst=min(worst,(ans,n,mode))
            summary[mode]=min(summary.get(mode,(ONE,0)),(ans,n))
            assert ans>Q('.75019')
    for mode,(val,n) in summary.items():
        print("DIRECT 216..297",mode,"82 min",show(val,14),"at",n)
    print("EXTENDED 216..297 worst",show(worst[0],14),worst[1:])


def star_diagnostics(n,pairs,P,H,C,theta,V1,h3,h4):
    # From P_{ab,cd} with directed complex indices. No contraction table input.
    ix={e:i for i,e in enumerate(pairs)}
    def at(a,b,c,d):
        return entry(P,ix[tuple(sorted((a,b)))],ix[tuple(sorted((c,d)))])
    def sq(z):
        return z[0]**2+z[1]**2
    def plus(*vals):
        return tuple(map(sum,zip(*vals)))
    def neg(z):
        return -z[0],-z[1]
    def conj(z):
        return z[0],-z[1]
    def inner(z,w):
        return z[0]*w[0]+z[1]*w[1]
    HH=mm(H,H)
    m=[entry(HH,i,i)[0] for i in range(n)]
    assert C>0 and sum(m)==C
    em2=sum((val-C/n)**2 for val in m)/C
    g01=[]
    deg=[]
    D1=four=lc=lc2=Q(0)
    for i in range(n):
        neighbors=[u for u in range(n) if u!=i]
        deg.append(sum(at(i,u,i,u)[0] for u in neighbors))
        ss=outside=Q(0)
        z=t=Q(0)
        for u in neighbors:
            for k in neighbors:
                if k==u:
                    continue
                xy=at(i,u,i,k)
                ss+=sq(xy)
                outside+=sq(at(i,u,k,u))
                z+=gaussian(entry(H,i,k),at(k,u,i,u))[0]
                t+=gaussian(entry(H,u,k),at(k,i,u,i))[0]
                h=entry(H,u,i)
                w=entry(H,i,k)
                l=tuple(a-b/(n-2) for a,b in zip(xy,entry(H,u,k)))
                lc+=inner(l,gaussian(h,w))
                lc2+=gaussian(gaussian(conj(h),xy),conj(w))[0]
        assert z==m[i] and m[i]/(n-2)<=outside
        assert ss+outside<=deg[-1]-sum(at(i,u,i,u)[0]**2 for u in neighbors)
        D1+=ss
        g01.append(z+t)
    assert sum(g01)==2*C and lc==lc2-h3/(n-2)
    assert abs(lc)<=(1+Q(n,n-2))*C
    assert sum((z-2*C/n)**2 for z in g01)<=C*(root(em2)+root(D1-C/n))**2
    D2=sum(sq(entry(P,i,j)) for i,e in enumerate(pairs)
           for j,f in enumerate(pairs) if not set(e).intersection(f))
    assert sum(x*x for x in m)<=theta*(h3+theta*C)
    if not V1:
        ZZ=tr(P)-tr(P)**2/comb(n,2)-D1
        assert -lc<=(theta/(n-1)+theta*root(2*ZZ/C)+(n-1-theta)/(n-2))*C
    raw={}
    corr2=link2=g102=d102=Q(0)
    link_k2=link_i2=off_d2=off_i2=diag_d2=Q(0)
    hD=hG=Q(0)
    for u in range(n):
        for v in range(n):
            if u==v:
                continue
            h=entry(H,u,v)
            rest=[k for k in range(n) if k!=u and k!=v]
            D=G=corr=link=(Q(0),Q(0))
            sub_i={i:(Q(0),Q(0)) for i in rest}
            sub_k=dict(sub_i)
            for k in rest:
                D=plus(D,gaussian(h,at(v,k,v,k)),gaussian(entry(H,k,v),at(v,u,v,k)))
                diag_d2+=sq(gaussian(h,at(v,k,v,k)))
                off_d2+=sq(gaussian(entry(H,k,v),at(v,u,v,k)))
                off_i2+=sq(gaussian(entry(H,u,k),at(k,u,v,u)))
                corr=plus(corr,gaussian(entry(H,u,k),at(k,u,v,u)))
                for i in rest:
                    if i==k:
                        continue
                    z=at(i,u,v,k)
                    four+=sq(z)
                    l=gaussian(entry(H,k,i),z)
                    sub_i[i]=plus(sub_i[i],l)
                    sub_k[k]=plus(sub_k[k],l)
                    link=plus(link,l)
                    G=plus(G,gaussian(entry(H,u,i),at(i,k,v,k)),l)
            link_k2+=sum(map(sq,sub_k.values()))
            link_i2+=sum(map(sq,sub_i.values()))
            assert G==plus(entry(HH,u,v),neg(corr),link)
            d102+=sq(plus(D,neg(tuple(deg[v]*w for w in h))))
            corr2+=sq(corr)
            link2+=sq(link)
            g102+=sq(G)
            hD+=inner(h,D)
            hG+=inner(h,G)
            raw[u,v]=D,G
    peak=n-1-theta if not V1 else n
    assert diag_d2<=theta*C and max(off_d2,off_i2)<=C/4
    assert max(link_k2,link_i2)<=min(2*theta*C,4*theta*(n-theta)*D2)
    assert four==4*D2 and d102<=4*C and corr2<=n*C
    assert link2<=min(4*D2,2*n*theta)*C
    R10=peak+root(n)+min(2*root(D2),root(2*n*theta))
    assert g102<=C*R10**2 and hG<=C*R10
    assert hD>=sum(a*b for a,b in zip(m,deg))-2*C
    assert hD>=(2*tr(P)/n-2)*C-root(em2*C*V1)
    assert h4<=(peak-theta)*h3+peak*theta*C
    return raw


def check_conditioned(n,j,arrows,S,H,B,f,raw,labels):
    # Independently construct both matrix products before conditioning.
    Sp=swap(n,j+2,H)
    A=add(*[(Q(1,r),mm(T(M,len(S)),mm(Sp,M))) for M,r in arrows],
          (-f,mm(B,S)))
    idx={tuple(sorted(L)):i for i,L in enumerate(labels)}
    q=n-j
    for (u,v),(D,G) in raw.items():
        total=[Q(0),Q(0)]
        for col,L in enumerate(labels):
            if v in L and u not in L:
                row=idx[tuple(sorted(L-{v}|{u}))]
                c=entry(A,row,col)
                for i in (0,1):
                    total[i]+=c[i]
        for i in (0,1):
            assert total[i]/comb(n-2,j-1)==Q(q-1,n-2)*(-D[i]+Q(q-j-1,n-3)*G[i])


def centered_matrix(n,j,ops,H,d,B,Ip,W,loss,V1,Z2,H0):
    # Test the Segment 5 two-mean coupling from rectangular multiplication and a non-diagonal projection.
    lam=Q(32,25)
    q=n-j
    f=d*q*(q-1)/(n*(n-1))
    def incoming(l):
        g=Q(n*(n-1),l*(n-2))/d
        e=d*l*(l-1)/(n*(n-1))
        return add(*[(1/(e*r),mm(M,T(M,2*comb(n,l-2)))) for M,r in ops(l-2)],
                   (-g,swap(n,l,H)))
    def L(l):
        return Q(n*(n-1)*(n-l),l*(n-2)**2)
    def M2(l):
        return Q(n*(n-1)*(n-l)*(n-l-1),l*(l-1)*(n-2)*(n-3))
    A=incoming(j)
    Ap=incoming(j+2)
    R=add(*[(1/(r*f),mm(T(M,len(Ip)),mm(Ap,M))) for M,r in ops(j)],
          (-1,mm(B,A)))
    nue=tau(R)
    l0=Q(n*(n-1),(n-2)**2)
    m0=Q(n*(n-1),(n-2)*(n-3))
    assert nue*d**2==(L(j+2)+l0)*V1+(M2(j+2)-m0)*Z2+(M2(j+2)+m0)*H0
    G=mm(B,W)
    V=add((1/lam,W))
    V2=mm(V,V)
    a=add((1,Ip),(-1,G))
    assert a==loss and mm(V,a)==a
    P=[{} for _ in Ip]
    for i in range(0,len(Ip)//2-1,3):
        for t in (i,i+1):
            for l in (i,i+1):
                put(P,t,l,(Q(2**(t+l-2*i),5),Q(0)))
    assert P==mm(P,P)==T(P)
    x=tau(P)
    y=tau(mm(P,V2))
    y1=tau(mm(P,mm(G,V)))
    eta2=square(loss)
    assert 0<=y<=x and 0<=y1<=x and max(0,y-y1)**2<=y*eta2
    U=mm(G,mm(P,V))
    Z=mm(V,mm(P,V))
    assert (tau(U),tau(Z))==(y1,y)
    # Norm of M W Pi W / lam^(3/2), then remove its component along M.
    ZW=mm(W,mm(P,W))
    ce2=tau(mm(ZW,mm(B,ZW)))/lam**3
    assert tau(mm(B,ZW))==lam*y1
    assert 0<=ce2-y1*y1/lam<=(1+4*eta2/lam)*y-Q(4,5)*y*y/lam
    for r in (Q(1,5),Q(2,3),ONE):
        b=r/(1+r)
        ll=1+1/(r*(2+r))
        full=square(add((1,U),(-b,Z)))+square(Z)/ll
        assert full<=y
        centered=full-(y1-b*y)**2-y*y/ll
        assert 0<=centered<=(1+Q(3,2)*eta2)*y-(1/ll+Q(3,5)/(1+r)**2)*y*y


def centered_extension():
    profile5(200,215,726)
    endpoints(200,215,0,'.054')
    endpoints(200,215,5,'.069')
    results={}
    for n in range(200,216):
        for mode,b,discount in (('strong',192 if n<=203 else 112 if n<=207 else 84,0),
                                ('second',24,'.054'),('profile',48,'.069')):
            lb=direct(n,mode,b,discount,True,Q('.363'),last=93,lim=Q('1.28'),rb=Q('3.6'))
            results[mode]=min(results.get(mode,(ONE,0)),(lb,n))
            assert lb>Q('.75019'),(n,mode,show(lb))
    for mode,(lb,n) in results.items():
        print('CENTERED 200..215',mode,'16 min',show(lb,14),'at',n)
    print("THRESHOLD VERIFIED: n>=200 => m/G_n > 0.75019 > 3/4")

def main():
    ast_zero_float_guard()
    anti_bug()
    matrices()
    flow_checks()
    capacity_facts()
    high=uniform_rate()
    c386=reserve386()
    c326=reserve326()
    rate=max(high,bridge())
    assert rate<Q('7.68')
    print("I,II CLOSED C_all <=",show_up(rate,12),"386",c386,"326",c326,flush=True)
    c298=assault298()
    for n in (298,299,300):
        assert direct(n,'strong',32,0,False)>Q('.75')
    assert min(c386,c326,c298)[0]*100000>75019*SCALE
    print("III CLOSED 298",c298)
    extension()
    centered_extension()
    print("ALL EXACT RATIONAL CERTIFICATES PASSED (Theorems 1 & 2, zero floats)")


if __name__=="__main__":
    main()
