"""Exact phase, independent-prefix, and exceptional-orbit controls."""
from collections import Counter
from fractions import Fraction as F
from math import gcd


def cycle(rewards):
    period = len(rewards)
    mean = F(sum(rewards),period)
    target = mean+F(1,period)
    def excess(n,start):
        whole, rem = divmod(n,period)
        return whole*sum(rewards)+sum(rewards[(start+j)%period] for j in range(rem))-n*target
    def good(n):
        return all(excess(n,start) < 0 for start in range(period))
    # Adding one period lowers every excess by exactly one.
    cutoff = next(n for n in range(100*period) if all(good(n+i) for i in range(period)))
    assert all(excess(cutoff+i+period,x) == excess(cutoff+i,x)-1
               for i in range(period) for x in range(period))
    assert not cutoff or not good(cutoff-1)
    print(f"period {period}, mean {mean}, target {target}, first uniform cutoff {cutoff}")


def convolution(mu,nu,sign=1):
    out = Counter()
    for a,p in mu.items():
        for b,q in nu.items(): out[a+sign*b] += p*q
    return out


def boundary(mu,prefix,r):
    def peak(law):
        diff = convolution(law,law,-1)
        return max(sum(p for x,p in diff.items() if a <= x <= a+2*r) for a in diff)
    before = peak(mu)
    after = peak(convolution(prefix,mu))
    assert max(prefix.values())**2 * before <= after <= before
    print(f"radius {r}, peak before {before}, after independent prefix {after}")
    return before


def return_times(period, terminal, cutoffs, multiple):
    allowed = {x for x in range(period) if cutoffs[x] <= cutoffs[terminal]}
    spacing = period*multiple//gcd(period,multiple)
    blocks = []
    for n in range(multiple,2*spacing+1,multiple):
        start = (terminal-n)%period
        if start in allowed:
            assert (start+n)%period == terminal
            blocks.append(n)
    first = [n for n in blocks if n <= spacing]
    assert spacing in first and blocks == first+[n+spacing for n in first]
    print(f"period {period}, terminal {terminal}, multiple {multiple}, recurring residues {first}")


def bounded_jump(period):
    def g(n,x):
        return -3*n + (1 if n else 0) + ((x+n)%period-x)
    # Adding a bounded, phase-dependent correction need not preserve
    # subadditivity. Adding the common upper error once repairs it.
    def corrected(n,x):
        return g(n,x) + (3 if (n+x)%period==0 else 0) + 3
    for x in range(period):
        for m in range(2*period):
            for n in range(2*period):
                assert corrected(m+n,x) <= corrected(m,x)+corrected(n,(x+m)%period)
                assert g(n,x) <= corrected(n,x) <= g(n,x)+6
    # A linear perturbation on the same clock changes the rate.
    assert F(g(100*period,0)+100*period,100*period)-F(g(100*period,0),100*period)==1


def main():
    cycle([-1,-2,0,-3,-1])
    cycle([-3,0,-1,-2,-1,0,-4])
    return_times(5,3,[8,1,7,3,9],4)
    return_times(6,4,[4,2,9,5,3,8],6)
    # Infinitely many good odd times and infinitely many even multiples
    # can have empty intersection. Eventual separation avoids this error.
    assert not set(range(1,100,2)).intersection(range(2,100,2))
    bounded_jump(5)
    bounded_jump(7)
    # An invariant probability can ignore an exceptional fixed phase.
    # An invariant probability of full support can also be nonergodic.
    assert F(-2) < F(-1,2) < 0
    assert F(-2+0,2) < F(-1,2) < 0
    print("An exceptional fixed phase of rate zero violates both invalid uniform conclusions.")
    mu = {F(j,5):F(1,5) for j in range(-2,3)}
    prefix = {F(-1,7):F(2,5),F(2,7):F(3,5)}
    before = boundary(mu,prefix,F(1,100))
    # Perfectly correlated translation -X sends all of the law to zero.
    assert before == F(1,5) < 1
    tail = {F(-1,19):F(1,7),F(1,23):F(2,7),F(2,17):F(4,7)}
    for radius in (F(1,200),F(1,29),F(1,3)): boundary(tail,prefix,radius)
    print("The independent-prefix comparison passes. Cancelling each input with its own translation fails.")


if __name__ == "__main__": main()
