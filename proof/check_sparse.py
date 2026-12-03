"""Exact nearest-integer checks for the finite sparse-frequency cover."""
from fractions import Fraction as Q
from itertools import combinations
from math import ceil, comb, cos, pi, prod


def nearest(x):
    return (2*x.numerator+x.denominator)//(2*x.denominator)


def run(a, n, centers, r):
    eta = 1/(3*(1+a))
    bound = ceil((a+2)/2)
    errors = range(-bound, bound+1)
    covered = set()
    for j in range(2*r+1):
        for exceptional in combinations(range(n), j):
            layer = set(centers)
            for i in range(n):
                allowed = errors if i in exceptional else (0,)
                layer = {nearest(a*k)+e for k in layer for e in allowed}
            covered |= layer
    upper = len(centers)*sum(comb(n,j)*len(errors)**j for j in range(2*r+1))
    assert len(covered) <= upper
    sample = sorted({Q(k)+Q(h,109) for k in centers for h in range(-54,55)}
                    | {Q(k)+Q(h,2*109*a.numerator**n) for k in centers for h in range(-3,4)})
    qualifying = peaks = good_steps = 0
    for x in sample:
        z = [a**j*x for j in range(n+1)]
        k = [nearest(y) for y in z]
        small = [abs(y-i)<=eta for y,i in zip(z,k)]
        for j in range(n):
            assert abs(k[j+1]-nearest(a*k[j])) <= bound
            if small[j] and small[j+1]:
                good_steps += 1
                assert k[j+1] == nearest(a*k[j])
        if sum(not t for t in small) <= r:
            qualifying += 1
            assert k[-1] in covered
        # Rounded phase reduction keeps this auxiliary floating check at low frequency.
        moduli = [abs(cos(pi*float(y-i))) for y,i in zip(z,k)]
        if prod(moduli) > cos(pi*float(eta))**(r+1) + 1e-12:
            peaks += 1
            assert sum(not t for t in small) <= r and k[-1] in covered
    assert qualifying and peaks and good_steps
    print(f"a={a}, n={n}, initial={len(centers)}, tested={len(sample)}, "
          f"good transitions={good_steps}, sparse inputs={qualifying}, "
          f"large cosine products={peaks}, centers={len(covered)} <= {upper}")


def physical_ratio_control(aspect, prefix_x, prefix_y):
    def points(prefix):
        from itertools import product
        result = []
        for bits in product((0,1), repeat=6):
            digits = [Q(b, 5**(j+1)) for j,b in enumerate(bits)]
            result.append((1+sum(digits), 1+sum(digits[:prefix])))
        return result

    xs, ys = points(prefix_x), points(prefix_y)
    prefix = [(aspect*X/Y, aspect*x/y) for x,X in xs for y,Y in ys]
    e = max(abs(f-r) for f,r in prefix)
    u, D = Q(1,1000), Q(5,4)
    radius = D*(u+e)/abs(aspect)
    # For equal masses a densest closed interval can start at a sample point.
    best = max(sum(x0<=x<=x0+2*radius for x,_ in xs) for x0,_ in xs)
    centers = (aspect, Q(1), Q(6,5), Q(17,16))
    counts = [sum(abs(f-t)<=u for f,_ in prefix) for t in centers]
    assert all(count<=len(ys)*best for count in counts)
    assert best < len(xs) and max(counts)>0
    # The true ratio from a diagonal pair equals the aspect everywhere.
    assert all(aspect*x/x == aspect for x,_ in xs)
    print(f"aspect={aspect}, prefix depths={prefix_x},{prefix_y}, "
          f"ratio hits={counts} of {len(prefix)}, independent upper count={len(ys)*best}, "
          f"diagonal count={len(prefix)}")



def simultaneous_prefix_control():
    # For the two-point law on {0,1}, the modulus at 2*pi*a/d is one
    # exactly when d divides a. A threshold between cos(pi/7) and one
    # recognizes precisely those peaks on both of these test bands.
    def check(denominators, rows, expected, separate):
        actual = sum(weight for a,b,weight in rows
                     if any(a % d == b % d == 0 for d in denominators))
        wrong = sum(weight for a,b,weight in rows
                    if any(a % d == 0 for d in denominators)
                    and any(b % d == 0 for d in denominators))
        assert sum(weight for _,_,weight in rows) == 1
        assert actual == expected and wrong == separate
        print(f"Same-frequency exceptional weight {actual}, separate-frequency weight {wrong}")

    check((3,5), ((3,5,Q(1,2)), (15,3,Q(1,3)), (5,10,Q(1,6))), Q(1,2), 1)
    check((5,7), ((5,7,Q(2,7)), (7,5,Q(3,7)), (35,7,Q(1,7)), (5,10,Q(1,7))), Q(2,7), 1)


def sampled_prefix_control(rho, digits, chosen, depths, aspect):
    from itertools import product

    b = rho**2
    displacements = [digits[i]+rho*d for i in chosen for d in digits]
    assert all(1 <= d+b <= d+2*b <= 2 for d in displacements)

    def locations(n):
        return [sum(b**j*d for j,d in enumerate(word))+b**n
                for word in product(displacements, repeat=n)]

    full = locations(3)
    centers_x, centers_y = [locations(n) for n in depths]
    u = Q(1,4096)
    radius = 2*u/abs(aspect)+b**depths[0]
    occupied = max(sum(x <= v <= x+2*radius for v in full) for x in full)
    upper = Q(occupied,len(full))
    targets = [aspect,aspect*min(centers_x)/max(centers_y),Q(1)]
    hits = [Q(sum(abs(aspect*x/y-t) <= u for x in centers_x for y in centers_y),
              len(centers_x)*len(centers_y)) for t in targets]
    assert max(hits) > 0 and max(hits) <= upper < 1
    assert all(aspect*x/x == aspect for x in full)
    sparse = [digits[i]+b*digits[j] for i,j in product(chosen,repeat=2)]
    coincident = [digits[chosen[0]]+b*digits[chosen[0]] for _ in sparse]
    assert len(set(sparse)) == 4 and len(set(coincident)) == 1
    print(f"sample law rho={rho}, {len(chosen)} of {len(digits)} first letters, "
          f"stops={depths}, ratio masses={hits}, numerator upper={upper}, diagonal mass=1")


def block_control(rho, digits, reserve, suffix_size, tail):
    from itertools import product
    words = list(product(range(len(digits)), repeat=suffix_size))
    choices = list(product(reserve, words))
    b = rho**(suffix_size+1)
    tested = wrong = 0
    for paired in product(choices, repeat=2):
        flattened = [i for first, word in paired for i in (first,*word)]
        direct = tail
        for i in reversed(flattened):
            direct = rho*direct+digits[i]
        sparse = sum(b**n*digits[first] for n,(first,_) in enumerate(paired))
        suffix = sum(b**n*sum(rho**j*digits[i] for j,i in enumerate(word))
                     for n,(_,word) in enumerate(paired))
        assert sparse+rho*suffix+b**2*tail == direct
        wrong += sparse+suffix+b**2*tail != direct
        tested += 1
    assert wrong
    print(f"block ratio {rho}, {len(digits)} symbols, suffix length {suffix_size}, "
          f"matched {tested}/{tested}, omitting the suffix contraction failed {wrong}/{tested}")



if __name__ == "__main__":
    run(Q(125), 3, range(-1,2), 1)
    run(Q(7,3), 4, (-81,0,81), 1)
    assert all(cos(pi*0*x)==1 for x in range(1001))
    print("Coincident translations have modulus one at every sampled frequency.")
    physical_ratio_control(Q(1), 4, 4)
    physical_ratio_control(Q(7,6), 4, 5)
    simultaneous_prefix_control()
    sampled_prefix_control(Q(1,5), (Q(4,5),Q(1)), (0,1), (2,2), Q(1))
    sampled_prefix_control(Q(2,7), (Q(5,7),Q(15,14),Q(10,7)), (0,2), (2,1), Q(7,6))
    block_control(Q(1,5), (Q(4,5), Q(1)), (0,1), 2, Q(1))
    block_control(Q(2,7), (Q(5,7), Q(15,14), Q(10,7)), (0,2), 2, Q(3,2))

