"""Exact rational comparisons for Lemmas B.1 and B.3 and the proof of
Proposition 6.1 of 'The Feigenbaum fixed point at the ends of its
parameters' (Appendix B). Standard library only. Run: python -B period_bounds.py
Each upper bound uses a positive exponential majorant or squaring.
No approximate profile or parameter samples enter these calculations.
"""
from fractions import Fraction as Q
if not __debug__: raise RuntimeError('enable assertions')
def exp_up(x):
    assert 0<=x<2
    # 12 terms and geometric upper bound for the remaining positive tail.
    p=s=Q(1)
    for k in range(1,13):
        p=p*x/k
        s+=p
    return s+p*x/13/(1-x/14)
def upper_sqrt(x,u):
    assert u*u>=x>0 and u>0
    return u
def main():
    n=Q('.06'); g=Q('.038'); l=Q('.622'); a=Q('.052')
    for x,y in [(Q('.15'),Q('.080')),(Q('.123'),Q('.065'))]:
        assert (exp_up(x)-1-x)/x<y
    assert n/2*exp_up(Q('.15'))/Q('.92')<g
    assert 2*(1+1/Q('1.05'))*Q('.935')>Q('3.65')
    assert 1/Q('3.65')**3<Q('.0206')
    for left,right,r,der in [('1.5','2.5','.55','.336'),('.94','2.06','1.11','.42'),('.917','2.083','1.133','.426')]:
        x,y,z,der=map(Q,(left,right,r,der))
        # (1/sqrt(x) + g sqrt(y))^2
        sq=1/x+g*g*y+2*g*upper_sqrt(y/x,Q('1.30') if x>1 else Q('1.51'))
        assert Q('1.05')**2/4/Q('1.95')*exp_up(g*z)*sq<der**2
        if x>1: continue
        assert Q('1.05')**2*y/Q('1.95')*exp_up(g*z)<Q('1.13')**2
        re=Q('.67') if x==Q('.94') else Q('.66')
        # arcsin(r) < upper whenever upper - upper**3/6 > r.
        alpha=Q('.061') if x==Q('.94') else Q('.084')
        beta=Q('.026')
        assert alpha-alpha**3/6>1-x and beta-beta**3/6>Q('.025')
        half=Q('.05') if x==Q('.94') else Q('.055')
        assert alpha+beta<=2*half
        assert x/Q('2.05')*(1-half**2/2)**2>re**2
        delta=z/(Q('1.95')*(1+re))+upper_sqrt(y/Q('1.95'),Q('1.04'))*(exp_up(g*z/2)-1)
        assert Q('.05')+Q('1.05')*delta<Q('.50')
    assert (n+Q(1,3)+g/2)/(1-Q('.336'))<l
    assert n+1/Q('1.88')+g/2+Q('.42')*l<Q('.873')
    assert n+1/Q('1.834')+g/2+Q('.426')*l<Q('.90')
    assert Q('.0206')*exp_up(Q('.873')*Q('1.055'))<a
    assert exp_up(l*Q('.05'))<Q('1.032')
    assert (exp_up(Q('.873')*Q('1.105'))-1)/Q('.873')<Q('1.87')
    assert Q('.0206')*Q('1.87')/Q('.968')<Q('.040')
    assert Q('.055')**2*Q('2.5')*exp_up(g*Q('2.51'))<Q('.01')
    assert Q('.055')**2*exp_up(n*Q('2.51'))<Q('.0036')
    assert Q('.055')*Q('.90')+Q('.0036')*(n+l)<Q('.053')
    print('PASS scalar and profile map')
    assert exp_up(Q('.15'))/2/Q('.92')**2<Q('.70')
    assert exp_up(Q('.15'))*Q('2.05')/2/Q('.92')<Q('1.30')
    assert 2*(1+1/Q('3.65'))/Q('.95')<Q('2.69')
    assert 3*(1/(Q('.95')*Q('1.95'))+g+n)<2
    assert Q('3.05')/(2*Q('.95')*Q('1.95'))+g/2<Q('.85')
    assert Q('.05')+Q('.336')*Q('.55')<Q('.235')
    assert Q('.24')+Q(2,9)+Q('.076')+Q('.336')*(n+Q(1,3)+g/2)*l+Q('.336')**2*l/Q('.265')<Q('.91')
    assert Q('.079')/Q('1.417')+1/(2*Q('.917')**2)+Q('.426')*(Q('.079')+1/Q('1.834'))*l+Q('.426')**2*Q('.91')<Q('1.10')
    assert exp_up(Q('.90')*Q('1.078'))<Q('2.65')
    assert exp_up(l*Q('.01'))<Q('1.01')
    for b,h,u in [(1,0,0),(0,1,0),(0,0,1)]:
        def variation(d,r,m):
            d,r,m=map(Q,(d,r,m))
            v=Q('.85')*b+Q('.35')*m*h
            return Q('1.35')*h+l*(d*v+Q('.35')*r*h)+d*Q('.91')*r*v
        V=Q('.78')*b+Q('2.66')*h
        J=Q('1.10')*b+Q('3.20')*h
        assert variation('.336','1.24','.55')<=Q('.664')*V
        assert variation('.426','1.13','1.133')+Q('.426')*V<=J
        B=Q('.04')*(2*b+4*h)+Q('.0206')/Q('.968')*(Q('1.032')*b+Q('2.65')*u+Q('1.94')*Q('1.105')*J)+Q('.04')/Q('.968')*Q('.516')*(Q('.05')*J+l*b)
        A=a*(2*b+4*h+Q('1.055')*J+Q('.90')*u)
        p0=Q('1.01')*(Q('.00011')*J+Q('.0206')*Q('2.65')*(Q('2.5')*u+Q('.14')*(2*b+4*h+Q('1.10')*J)))
        p1=Q('.0036')*(2*b+4*h+Q('1.10')*J+Q('1.35')*u+l*p0)+Q('.0206')*Q('2.65')*Q('1.01')*u
        D=Q('.90')*u+a*(J+Q('1.65')*u)+Q('.71')*p1+Q('.0036')*(h+J+Q('1.2')*p0)
        assert B<=Q('.18')*b+Q('.33')*h+Q('.060')*u
        assert A<=Q('.18')*b+Q('.40')*h+Q('.05')*u
        assert D<=Q('.08')*b+Q('.23')*h+Q('1.10')*u
    print('PASS differentiated scalar, inverse and nonlinearity rows')
    b=Q('.18');h=Q('.24')
    assert Q('.18')*b+Q('.33')*h+Q('.060')<b
    assert (Q('.08')*b+Q('.23')*h+Q('1.10'))/5<h
    assert (Q('.18')*b+Q('.4')*h+Q('.05'))/5+a*Q('1.2')*(Q('2.69')*b+Q('1.30')*h)<Q('.2')
    print('PASS marked eigenvalue')
if __name__=='__main__':main()
