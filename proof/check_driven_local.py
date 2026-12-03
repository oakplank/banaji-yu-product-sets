"""Exact present-law and next-phase moment checks for DrivenLocal.lean."""
from collections import Counter
from fractions import Fraction as F
from math import floor


def local_test(ratio, tail, s, m, a, cells):
    p = Counter()
    for j in range(2**s):
        for x, weight in tail.items():
            p[F(j,2**s)+ratio*x] += weight/2**s
    assert sum(tail.values()) == sum(p.values()) == 1
    L = max(abs(x) for x in tail)
    assert 2*L*abs(ratio) < F(1,2**(s+1))
    assert abs(ratio) <= F(1,2**s)
    assert all(0 <= j < 2**m for j in cells)
    C = F(1,2**s)/abs(ratio)+2
    def moment(law):
        counts = Counter()
        for x,w in law.items(): counts[floor(x*2**m)] += w
        take = floor(C*len(cells))
        return sum(w*w for w in sorted(counts.values(),reverse=True)[:take])
    def local_mass(lo,hi):
        return sum((w for x,w in p.items() if lo <= x < hi), F(0))
    lhs = sum(local_mass(a+F(j,2**(s+m)),a+F(j+1,2**(s+m)))**2 for j in cells)
    coarse = local_mass(a-F(1,2**(s+1)),a+F(3,2**(s+1)))
    rhs = C*C*moment(tail)*coarse**2
    wrong = C*C*moment(p)*coarse**2
    assert lhs <= rhs
    print(f"lambda={ratio} a={a} selected_cells={len(cells)} local={lhs} next-phase bound={rhs} "
          f"present-law substitute={wrong}")
    return lhs,wrong


def window_test(ratio, u, prefix, tail):
    law = Counter()
    for t, weight in prefix.items():
        for x, prob in tail.items():
            law[t + ratio*x] += weight*prob
    assert sum(law.values()) == sum(prefix.values()) == sum(tail.values()) == 1
    def peak(mu, r):
        return max(sum(w for y,w in mu.items() if x <= y <= x+2*r) for x in mu)
    radius = max(abs(x) for x in tail)
    coarse = peak(law, (2*radius+1)*ratio)
    fine = peak(law, ratio*u)
    bound = coarse*peak(tail, u)
    assert fine <= bound
    print(f"ratio={ratio} window={u} fine={fine} coarse={coarse} next-phase bound={bound}")
    return fine, coarse*peak(law, u)


def global_test(s, m, c, prefix, tail, q):
    lam = F(1,2**(s+c))
    assert 4*max(abs(x) for x in tail) < 2**c
    law = Counter()
    for a, p in prefix.items():
        for x, w in tail.items():
            law[a+lam*x] += p*w
    assert sum(law.values()) == 1
    def energy(mu, level):
        cells = Counter()
        for x, w in mu.items(): cells[floor(x*2**level)] += w
        return sum(w**q for w in cells.values())
    fine = energy(law,s+m)
    coarse = energy(law,s)
    constant = (3*(2**c+2))**q
    upper = constant*coarse*energy(tail,m)
    assert fine <= upper
    print(f"s={s} m={m} c={c} q={q} global={fine} next-phase bound={upper}")
    return fine, constant*coarse*energy(law,m)


def main():
    lhs,wrong = local_test(F(1,256),{F(0):F(1)},8,8,F(1,4),[0])
    assert wrong < lhs
    tail = {F(-1,16):F(1,6),F(1,32):F(1,3),F(1,16):F(1,2)}
    for a in [F(1,4),F(201,1024)]:
        lhs,_ = local_test(F(1,300),tail,8,8,a,list(range(0,256,3)))
        assert lhs > 0
    print("The present-law substitute fails on the atomic tail. Both held-out tests passed.")
    signs = {F(-3):F(1,4), F(0):F(1,2), F(4):F(1,4)}
    fine, wrong = window_test(F(1,10), F(1,8), signs, {F(0):F(1)})
    assert wrong < fine
    for radius in (F(1,32), F(1,3), F(1)):
        window_test(F(2,7), radius, signs, tail)
    print("The signed prefix and held-out next-phase windows passed.")
    for q in (2,3):
        prefix = {F(i-128,256):F(1,256) for i in range(256)}
        fine, wrong = global_test(8,8,0,prefix,{F(0):F(1)},q)
        assert wrong < fine
        global_test(4,7,3,signs,{F(-1,2):F(1,6),F(0):F(1,3),F(1,2):F(1,2)},q)
    print("Both global present-law substitutions fail. The signed held-out laws pass.")


if __name__ == "__main__": main()
