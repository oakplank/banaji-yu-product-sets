"""Exact populated-cell checks. No extrapolation from finite levels."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import cos, pi, prod, sin


def prefix_points(depth, shift=1):
    numerators = [shift]
    for _ in range(depth):
        numerators = [5 * p + d for p in numerators for d in (0, 1)]
    return numerators


def clipped_width(cell_counts, sample_count, scale, cap=1):
    return sum(min(F(count, sample_count), F(cap, scale))
               for count in cell_counts.values())


def smoothing_control(depth, prefix_depths, fixed_first=()):
    # Endpoints use one exact lattice. The derivative of each box density is
    # a positive jump followed by a negative jump one box width later.
    den = 5**depth
    width = den**2
    axes = []
    for i, stop in enumerate(prefix_depths):
        stride = 5**(depth-stop)
        points = prefix_points(depth)
        if fixed_first:
            points = [x for x in points if (x-den)*5//den == fixed_first[i]]
        axes.append([(x, x//stride*stride) for x in points])
    jumps = Counter()
    clipped_distance = 0
    for (x,a),(y,b),(z,c) in product(*axes):
        true = x*y*z
        affine = a*b*c+(x-a)*b*c+a*(y-b)*c+a*b*(z-c)
        for center,sign in [(true,1),(affine,-1)]:
            jumps[center] += sign
            jumps[center+width] -= sign
        clipped_distance += min(abs(true-affine),width)
    count = prod(map(len,axes))
    height = previous = integral = 0
    for at,delta in sorted(jumps.items()):
        integral += (at-previous)*abs(height)
        height += delta
        previous = at
    assert height == 0
    variation = F(integral, 2*count*width)
    coupled = F(clipped_distance, count*width)
    assert variation <= coupled
    print(f"box-smoothed true vs affine, {count} physical tuples, prefix={prefix_depths}: "
          f"total variation={variation}, coupling bound={coupled}")


def smoothing_components():
    for r in (F(1,4),F(1,8),F(1,16)):
        def uniform_blur(x, w):
            return max(F(0), min(x, F(1))-max(x-w, F(0)))/w
        # Uniform[0,1] blurred by uniform[0,w] is a trapezoid. The signs
        # of its two-scale difference can change only at these vertices.
        vertices = sorted({F(0),r/2,r,F(1),1+r/2,1+r})
        smooth = sum((b-a)*(abs(uniform_blur(a,r)-uniform_blur(a,r/2))
                            +abs(uniform_blur(b,r)-uniform_blur(b,r/2)))/2
                     for a,b in zip(vertices,vertices[1:]))
        atom = (r/2)*(2/r-1/r)+(r/2)*(1/r)
        assert atom == 1 and smooth == r/2
        mixed = (atom+smooth)/2  # put the atom at -2, disjoint from [0,1+r]
        assert mixed >= F(1,2)
        print(f"dyadic L1 change r={r}: atom={atom}, uniform={smooth}, "
              f"mixture={mixed}, uniform component={smooth/2}")


def check_signed_box_spectrum():
    # A true shift-one cylinder. The held-out displacements occur at three
    # different original digit depths. Its independent bits have unequal weights.
    anchor = (F(1), F(6, 5), F(26, 25))
    dx = (F(1, 25), F(1, 125), F(1, 625))
    one = (F(2, 3), F(3, 5), F(4, 7))
    exact, affine = Counter(), Counter()
    for bits in product((0, 1), repeat=3):
        shift = tuple(b*d for b, d in zip(bits, dx))
        weight = prod(p if b else 1-p for b, p in zip(bits, one))
        exact[prod(x+z for x, z in zip(anchor, shift))] += weight
        affine[prod(anchor)*(1+sum(z/x for z, x in zip(shift, anchor)))] += weight
    assert exact != affine and sum(exact.values()) == sum(affine.values()) == 1
    for name, law in (("atom", {F(0): F(1)}), ("physical", exact), ("affine", affine)):
        for u in (8, 16):
            r = F(1, u)
            jumps = Counter()
            for y, p in law.items():
                for h, sign in ((r, 1), (r/2, -1)):
                    jumps[y-h] += sign*p/(2*h)
                    jumps[y+h] -= sign*p/(2*h)
            value = previous = l1 = l2sq = 0
            for x, jump in sorted(jumps.items()):
                l1 += (x-previous)*abs(value)
                l2sq += (x-previous)*value**2
                previous, value = x, value+jump
            assert value == 0
            # Integrating the squared Fourier transform of the jumps divided
            # by frequency squared gives this exact rational expression.
            spectral = -sum(j*k*abs(x-y) for x,j in jumps.items() for y,k in jumps.items())/2
            assert spectral == l2sq
            if name == "atom":
                assert l1 == 1 and spectral == F(u,2)
            atoms = [(float(x), float(p)) for x,p in law.items()]
            def integrand(t):
                if t == 0:
                    return 0.0
                s = t/u
                multiplier = sin(s)/s - sin(s/2)/(s/2)
                real = sum(p*cos(t*x) for x,p in atoms)
                imag = sum(p*sin(t*x) for x,p in atoms)
                return multiplier**2*(real**2+imag**2)/pi
            def simpson(a, b, count):
                step = (b-a)/count
                weighted = sum((4 if i%2 else 2)*integrand(a+i*step) for i in range(1,count))
                return (integrand(a)+weighted+integrand(b))*step/3
            l, h = u**0.75, u**1.25
            low, middle = simpson(0,l,256), simpson(l,h,256)
            assert abs(low-simpson(0,l,512)) + abs(middle-simpson(l,h,512)) < 1e-8
            high = float(spectral)-low-middle
            assert min(low,middle,high) > 0
            print(f"signed boxes {name} U={u}: exact L1={l1}, exact L2^2={spectral}, "
                  f"approximate low/middle/high={low:.6g}, {middle:.6g}, {high:.6g}")


def check_aligned_frames():
    def depth(block, time):
        scale = F(1, 2**time)
        n = 0
        while block**(n+1) >= scale:
            n += 1
        return n

    def word(rho, bits, x):
        for bit in reversed(bits):
            x = rho*x + (1-rho)*(1+bit)
        return x

    for label, ratios in (
        ("fifths", (F(1,5), F(1,5))),
        ("unequal-three-factor", (F(2,7), F(1,4), F(3,10))),
    ):
        n0, block_length = 5, 2
        reset_misses = 0
        true_changes = 0
        comparisons = 0
        for period in (1, 2):
            X = 2**period
            for j in range(12):
                stop, output = 8*period+j, 12*period+j
                h, r = F(1, 2**stop), F(1, 2**output)
                assert h/F(X**4) == r and h*h/r <= F(1, X**4)
                centers, positions, tails, aspects = [], [], [], []
                for i, rho in enumerate(ratios):
                    b = rho**block_length
                    early, final = depth(b, n0), depth(b, stop)
                    k = final-early
                    crop = [(i+t) % 2 for t in range(block_length*early)]
                    later = [(i+t//2+1) % 2 for t in range(block_length*k)]
                    tail = word(rho, [1, i % 2, 1], F(1))
                    center = word(rho, crop, word(rho, later, F(1)))
                    actual = word(rho, crop, word(rho, later, tail))
                    q = b**final/h
                    assert 1 <= q < 1/b and actual-center == h*q*(tail-1)
                    if early+depth(b, stop-n0) != final:
                        reset_misses += 1
                    centers.append(center)
                    positions.append(actual)
                    tails.append(tail)
                    aspects.append(q)
                P = prod(centers)
                weights = [P*q/y for y,q in zip(centers, aspects)]
                affine = h*sum(v*x for v,x in zip(weights, tails)) + P-h*sum(weights)
                tangent = P*(1+sum((x-y)/y for x,y in zip(positions, centers)))
                assert affine == tangent
                assert weights[1]/weights[0] == aspects[1]/aspects[0]*centers[0]/centers[1]
                actual = prod(positions)
                true_changes += actual != affine
                comparisons += 1
        assert true_changes == comparisons and reset_misses > 0
        print(f"aligned {label}: {comparisons} exact frames and radii, "
              f"{true_changes} nonzero Taylor remainders, {reset_misses} wrong coordinate depths on reset")


def compare(depth, prefix_depths, fixed_first=()):
    # A true sample has only zero digits after its finite prefix.
    scale = 5 ** depth
    axes = []
    for i, d in enumerate(prefix_depths):
        stride = 5 ** (depth - d)
        samples = prefix_points(depth)
        if fixed_first:
            samples = [p for p in samples if (p-scale)*5 // scale == fixed_first[i]]
        axes.append([(p, p//stride * stride) for p in samples])
    target = Counter()
    tangent = Counter()
    mismatch = 0
    worst = 0
    for (x,a),(y,b),(z,c) in product(*axes):
        nonlinear = x*y*z
        affine = a*b*c + (x-a)*b*c + a*(y-b)*c + a*b*(z-c)
        error = abs(nonlinear-affine)
        worst = max(worst,error)
        # Check the sharp finite-product estimate without real arithmetic.
        # The relative width is the largest of the three coordinate increments.
        # Cross multiplication avoids Fraction overhead on each sample.
        num, den = max(((x-a,a),(y-b,b),(z-c,c)), key=lambda t:F(*t))
        assert error*den**2 <= 4*a*b*c*num**2
        key_true, key_affine = nonlinear//scale**2, affine//scale**2
        target[key_true] += 1
        tangent[key_affine] += 1
        mismatch += key_true != key_affine
    total = prod(map(len,axes))
    assert sum(target.values()) == sum(tangent.values()) == total
    print(f"depth={depth} prefix={prefix_depths} input={fixed_first or 'all'} "
          f"tuples={total} true_cells={len(target)} tangent_cells={len(tangent)} "
          f"width={F(len(tangent),scale)} "
          f"capped_true={clipped_width(target,total,scale)} "
          f"capped_affine={clipped_width(tangent,total,scale)} "
          f"moved={mismatch} max_error_in_cells={F(worst,scale**2)}")


def main():
    for depth in (3, 4, 5, 6):
        a = (2*depth+2)//3
        compare(depth,(a,a,a))
    compare(6,(3,4,5),fixed_first=(0,1,0))
    # A pure atom loses all capped mass in the limit. A half-uniform,
    # half-atomic probability has capped mass 1/2 + one cell width.
    for scale in (8,32,128):
        pure = {0:2*scale}
        mixed = {j:1 for j in range(scale)}
        mixed[2*scale] = scale
        assert clipped_width(pure,2*scale,scale) == F(1,scale)
        assert clipped_width(mixed,2*scale,scale) == F(1,2) + F(1,scale)
    print("Atom and half-uniform controls passed at three scales.")
    smoothing_control(4,(3,3,3))
    smoothing_control(5,(2,3,4),fixed_first=(0,1,0))
    smoothing_components()
    check_signed_box_spectrum()
    check_aligned_frames()
    print("Finite scales only. An unbounded sequence of populated grids is required.")


if __name__ == "__main__":
    main()
