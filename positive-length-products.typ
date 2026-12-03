
#set document(title: "Positive length of products and analytic images of self-similar sets", author: "Jacob Branch")
#set page(paper: "us-letter", margin: (x: .89in, top: .79in, bottom: .77in), numbering: "1", number-align: center)
#set text(font: "Libertinus Serif", size: 11.15pt)
#set par(justify: true, leading: .58em, spacing: .68em)
#set heading(numbering: (..nums) => str(nums.pos().last()) + ".")
#show heading.where(level: 2): set text(size: 15pt)
#show heading.where(level: 3): set text(size: 12.5pt)
#show heading.where(level: 3): set heading(numbering: none)
#show link: set text(fill: rgb("#264f65"))
#let sect = $∩$
#align(center)[
  #text(size: 22pt, weight: "bold")[Positive length of products and analytic\ images of self-similar sets]
  #v(5pt)
  Jacob Branch (\@oakplank)\
  #text(size: 9.6pt)[Research preprint · Revised 2 December 2026]
]
#v(6pt)
*Abstract.* Let $K_1,dots,K_k$ be nontrivial real self-similar sets whose Hausdorff dimensions sum to more than one. We prove Banaji and Yu's Conjecture 4.5, which states that their arithmetic product has positive Lebesgue measure. The argument allows overlaps and arbitrary contraction ratios. The analytic step uses Shmerkin's Theorem 1.11 to establish absolute continuity for homogeneous Bernoulli measures under the open set condition. For these measures the sum of their Shannon dimensions suffices. The proof uses a common physical scale for all factors and reserves two sparse digit sequences to control high frequencies. A separate, fully formalized argument proves the set theorem directly. Later sections give written extensions to measures and to curved maps.
More generally, we characterize the real analytic functions on a box with positive-length images for every such input. Their first partial derivatives must be linearly independent over the constants.
== Statements

<statements>

#strong[Set theorem.] Suppose $K_1 \, dots.h \, K_k$ are nontrivial compact self-similar subsets of the real line. If $sum_i dim_H K_i > 1$, then ${ product_i x_i : x_i in K_i }$ has positive Lebesgue measure. This gives the assertion of Banaji and Yu's Conjecture 4.5 for every finite number of factors. Their standing hypotheses exclude a common fixed point of all generators in a factor. A singleton nonzero factor can always be divided out. A singleton zero would annihilate the product. #link("https://arxiv.org/pdf/2503.07508#page=23")[Banaji--Yu, §§2.4, 4.1]



#strong[Measure theorem.] Suppose each $mu_i$ is a nonatomic probability measure defined by independent identically distributed digits in a homogeneous, orientation-preserving similarity system on the line satisfying the open set condition. We allow unequal positive symbol probabilities $w_(i \, j)$. Write $r_i$ for its contraction and $s_i = log \( sum_j w_(i \, j)^2 \) \/ log r_i$ for its correlation dimension. If $sum_i s_i > 1$, the distribution of $product_i X_i$ for independent $X_i tilde.op mu_i$ is absolutely continuous. No assumption is made on the ratios of the logarithms. The Shannon dimension proof in Section 6 strengthens the condition to the sum of the Hausdorff dimensions of the measures exceeding one. This covers the homogeneous open-set case of Conjecture 4.6. The curved-map proof in Section 7 gives positive length for distances from every fixed point to any of the Cartesian products in the set theorem.



We use a physical scale common to every coordinate. This avoids a rational-independence assumption on three or more clocks. The two-factor proof also gives the pinned distance and radial statements by a shorter frequency argument.



== Splitting two digit sequences

<splitting-two-digit-sequences>

Work on a product of cylinders whose closed hulls avoid zero in every coordinate. These cover almost every point because the coordinate laws have no atoms. Use the output $G \( x \) = sum_i log \| x_i \|$ there. Exponentiation followed by the known sign preserves absolute continuity on this cylinder. Its gradient vector is $v \( x \) = \( 1 \/ x_i \)_i$. Its entries are bounded above and bounded away from zero. They are independent under the cylinder product law, and each has a positive Frostman exponent. For the latter fact, the open set condition gives separated translations at each depth, and the largest symbol probability is strictly less than one. Smooth maps with derivative bounded away from zero preserve the bound on the cylinder.



Choose an integer $M$ so large that $s_(*) = sum_i s_i - \( s_1 + s_2 \) \/ M > 1$. Group each coordinate's digits in blocks of length $M$, with common contraction $b_i = r_i^M$ within that coordinate. In coordinates 1 and 2 reserve the first symbol of each block and put the other symbols into a second sum. In the remaining coordinates put every symbol into the second sum. Independence of digit positions splits the full product Fourier transform into the transform of the second sums (called the thick measures below) and the two reserved transforms. Fixing an omitted symbol changes a thick measure only by translation. Its block translations, and those of its level-$n$ words, thus have the same separation as a subset of the original block words. Its correlation dimension equals $s_i \( 1 - 1 \/ M \)$ in coordinates 1,2 and $s_i$ otherwise. Write $eta_i$ for these thick measures and $W_i$ for their block probability vectors. All laws in this splitting describe the independent digits #emph[after] a given prefix.



== The linear projection of the thick measures

<the-linear-projection-of-the-thick-measures>

The following uniform estimate is needed only near almost every physical gradient $v_0 = v \( x \)$. Fix a positive number $a > max_i L_i$, where $L_i = - log b_i$, with $a \/ L_i$ irrational for all $i$. Let $H$ be the compact subgroup of the $k$-torus generated by $\( a \/ L_i \)_i$, meaning the closure of its integer multiples. Represent phase coordinates by $\[ 0 \, 1 \)$. Put $Lambda = e^(- a)$. At scale $Lambda^n$, stop coordinate $i$ after $floor.l n a \/ L_i floor.r$ blocks. Its scale divided by $Lambda^n$ equals $exp \( L_i { n a \/ L_i } \)$. For a real vector $w$ and $theta in H$, let $Y_(theta \, w)$ have the scalar distribution of



$ sum_i w_i e^(L_i theta_i) Z_i \, #h(2em) Z_i tilde.op eta_i med upright("independently") . $



For almost every $v_0$ under the cylinder gradient law, and every $epsilon.alt > 0$, there exists a neighborhood $V$ of $v_0$ such that, for independent copies,



$ sup_(theta in H \, thin w in V \, thin t in bb(R)) Pr { \| Y_(theta \, w) - Y'_(theta \, w) - t \| lt.eq u } lt.double_(V \, epsilon.alt) u^(1 - epsilon.alt) \, #h(2em) 0 < u < 1 . #h(2em) upright("(1)") $



#strong[Fixed vector.] Translation by $\( a \/ L_i \)_i$ on $H$ is uniquely ergodic with Haar probability. On a step from $theta$, coordinate $i$ takes $floor.l theta_i + a \/ L_i floor.r$ blocks. Project all the finite prefix laws, scaled by $w_i e^(L_i theta_i)$, to obtain a discrete step distribution $Delta_w \( theta \)$. The remaining projected tail, after uniform rescaling by $Lambda$, has parameter $T theta$. The supports of the step distributions are uniformly bounded, their sizes bounded, and the only phase discontinuities are at the boundaries of these finitely many floors and of $\[ 0 \, 1 \)$. Each coordinate is Haar-uniform on the circle, so those boundaries have measure zero. The infinite laws are nonatomic for every phase. This gives the pleasant one-dimensional model of Shmerkin's Theorem 1.11. Shmerkin's Theorem 7.5 applies this phase construction to convolutions when the reciprocal logarithms of the contraction ratios are rationally independent. Here the phase group can be a proper subgroup. We obtain separation by varying the gradient. #link("https://arxiv.org/pdf/1609.07802#page=58")[Shmerkin, Theorems 1.11 and 7.5] · #link("https://arxiv.org/html/2409.04608v1#S5")[Corso and Shmerkin, Lemma 5.1]



We verify exponential separation directly for this scalar model. At each phase the number of pairs of length-$n$ joint prefixes is $lt.eq e^(C n)$. Two different joint words differ in some coordinate translation by $gt.eq c e^(- a n)$. The constant is uniform in the phase because the prefix depth there is $floor.l theta_i + n a \/ L_i floor.r$. Under the open set condition, the images of a fixed interval in a feasible open set under distinct equal-depth words are disjoint. This gives the separation of coordinate translations. The factors $e^(L_i theta_i)$ are bounded above and below. For this pair, condition on every other independent component of the gradient $v$. The probability of a projected difference smaller than $e^(- D n)$ is at most $C' \( e^(- \( D - a \) n) \)^zeta$, where $zeta > 0$ is a common Frostman exponent of the gradient marginals. Choose $D$ with $\( D - a \) zeta > C + 1$. Sum over words and levels and integrate over Haar phase. Fubini and Borel--Cantelli imply that for almost every $v_0$, at Haar-almost every phase all sufficiently late discrete convolutions have distinct atoms separated by $e^(- D n)$. An exact coincidence at any earlier step would persist at later levels. This also verifies that no step entropy is lost to coincident tuples at almost every phase.



Shmerkin's Theorem 1.11 at $q = 2$ now gives correlation dimension one for $Y_(theta \, v_0)$, with the finite-scale upper bounds for the cell masses squared uniform in $theta$ (the uniform lower dimension bound suffices). Indeed



$ frac(integral_H log parallel Delta_(v_0) \( theta \) parallel_2^2 thin d theta, log Lambda) = sum_i frac(log parallel W_i parallel_2^2, log b_i) = s_(*) > 1 . $



Here the expected number of blocks taken from coordinate $i$ per step equals $a \/ L_i$. The theorem caps the resulting correlation dimension at one. Shmerkin's Theorem 1.11 gives the finite-scale dimension estimate uniformly in the phase; see the uniformity statement following the theorem. For a measure with this uniform dyadic bound, the probability that two independent samples differ by an element of any prescribed interval of length $u$ is $O \( u^(1 - epsilon.alt \/ 2) \)$. Indeed, bin the line in cells of that length and apply Cauchy--Schwarz to the scalar product of their mass sequence with each of its boundedly many relevant shifts.



#strong[Nearby vectors.] Corso and Shmerkin give a neighborhood estimate for projections of a higher-dimensional model. We give the iteration for the scalar laws in (1). #link("https://arxiv.org/html/2409.04608v1#S3")[Corso and Shmerkin, Proposition 3.2]

Take $m$ large and $b = Lambda^m$. If a prefix difference at depth $m$ lies in an interval of radius $C_0 b$ for $\| w - v_0 \| < b$, then every one of its ended differences at $v_0$ lies in an interval of radius $C_1 b$. The translations and the normalized tails are uniformly bounded over all phases. We choose $C_0$ larger than one plus the supremum of the absolute value of the normalized tail differences over the compact coefficient and phase ranges. Consequently the total mass of the eligible ordered prefix pairs is $O \( b^(1 - epsilon.alt \/ 2) \) lt.eq b^(1 - epsilon.alt)$, after fixing $m$ large enough. This holds at every phase and every center. For a target difference window of radius $b^j$, condition on these first-block pairs. After their translations and common dilation are removed, the tail window has radius $b^(j - 1)$ at phase $T^m theta$, with exactly the same vector $w$. Induct and interpolate between successive $b^j$. This proves (1). In particular, the Gaussian Fourier identity in one dimension gives uniformly



$ integral_(- C U)^(C U) \| accent(cal(L) \( Y_(theta \, w) \), ̂) \( xi \) \|^2 thin d xi lt.double_(epsilon.alt \, C \, V) U^epsilon.alt . #h(2em) upright("(2)") $



== Two sparse digit sequences cancel most high frequencies

<two-sparse-digit-sequences-cancel-most-high-frequencies>

For a fixed homogeneous digit measure $nu$ with contraction $b in \( 0 \, 1 \)$ and two distinct symbols of positive probabilities, the following elementary Erdős--Kahane bound is convenient. For every $delta > 0$ there is $c > 0$ so that in any fixed band $a_0 U lt.eq \| xi \| lt.eq b_0 U$, the set $\| hat(nu) \( xi \) \| > U^(- c)$ is covered by $O \( U^delta \)$ intervals of bounded length. All constants may depend on the measure, band and $delta$. We give the argument since scarcity on each individual band is needed. #link("https://arxiv.org/pdf/1406.0204")[Shmerkin--Solomyak, §3 for the Erdős--Kahane method]



Let $d eq.not 0$ be a difference of two symbols. The modulus of the digit characteristic function at $z$ is $lt.eq 1 - C parallel d z parallel^2$, for the Fourier convention with $2 pi$ in the phase. Fix $eta > 0$ so small that $2 eta \( 1 + 1 \/ b \) < 1$. For $N = floor.l log U \/ \| log b \| floor.r$, at most $tau N$ of the distances $parallel d b^j xi parallel$, $0 lt.eq j < N$, may exceed $eta$ if the product is $> U^(- c)$, with $tau$ arbitrarily small by choosing $c$. Start coding nearest integers at the small end $j = N$, where only boundedly many occur. Given the integer at $j + 1$, at a consecutive pair of small errors the one at $j$ is uniquely determined, since it lies within $eta \( 1 + 1 \/ b \) < 1 \/ 2$ of its successor divided by $b$. At the remaining at most $2 tau N + 2$ steps there are boundedly many choices depending only on $b$. The exceptional sets of positions have $exp \( o_(tau arrow.r 0) \( 1 \) N \)$ choices, by the binomial bound. Each final integer restricts $xi$ to an interval of bounded length. Choose $tau$ to obtain $O \( U^delta \)$.



Apply this to the two reserved laws. At normalized coefficients $a_1 \, a_2$ bounded away from zero and infinity, if for some $\| xi \| asymp U$ both $\| hat(nu)_1 \( a_1 xi \) \|$ and $\| hat(nu)_2 \( a_2 xi \) \|$ exceed $U^(- c)$, then $a_2 \/ a_1$ belongs to $O \( U^(2 delta) \)$ intervals of length $O \( 1 \/ U \)$, by taking ratios of pairs of the two frequency intervals. At every other ratio the product of the two Fourier moduli is at most $U^(- c)$ throughout the band.



== Return to the nonlinear image

<return-to-the-nonlinear-image>

Choose a sufficiently small cylinder rectangle about a point with a good gradient as in (1), including its closure in the local smooth domain and with its full gradient range inside $V$. Use the normalized input probability there. At dyadic $R$ take the master integer $n$ with $h = Lambda^n asymp R^(- 2 \/ 3)$, and stop each original coordinate after $M floor.l n a \/ L_i floor.r$ symbols. At large $R$ these prefixes refine the fixed cylinder. The common normalized tails are the original full product law, with aspect multipliers $e^(L_i theta_i)$, $theta_i = { n a \/ L_i }$. Prefix translations have directions within $O \( h \)$ of the gradients of their cylinder points. Pick the gradient $w_C$ at a point of each cylinder and expand the scalar function there. Translating the common reference tail in this expansion changes only its output translation.



Let $a_i = \( w_C \)_i e^(L_i theta_i)$. After grouping prefix atoms with their probabilities, $a_2 \/ a_1$ puts $O \( U^(- zeta) \)$ mass in every $O \( 1 \/ U \)$ interval, with some $zeta > 0$, where $U = R h$. Indeed before the deterministic aspect change the ratio of the gradients is $x_1 \/ x_2$\; condition on $x_2$, use the Frostman bound for $x_1$, and enlarge the interval by $O \( h \)$. One has $h lt.double U^(- 1)$. Choose $0 < 2 delta < zeta$. Thus the total mass of the exceptional prefix ratios in the preceding section is $O \( U^(2 delta - zeta) \)$.



For each normalized affine output the Fourier transform is the product of the thick transform in (2) and the two reserved transforms. Its squared Fourier integral on $\| xi \| asymp U$, averaged over prefixes, is therefore



$ O #scale(x: 120%, y: 120%)[\(] U^epsilon.alt \( U^(- 2 c) + U^(2 delta - zeta) \) #scale(x: 120%, y: 120%)[\)] . #h(2em) upright("(3)") $



The choice of $delta \, c$ depends only on the fixed laws and the positive exponent $zeta$\; take $0 < epsilon.alt < min \( 2 c \, zeta - 2 delta \)$. The good neighborhood in (1) may be chosen after these exponents. The exponent $zeta$ can be chosen for the original marginals before restricting cylinders; their masses affect constants only. A countable cover by rectangles for this fixed $epsilon.alt$ covers almost every input point.



For a smooth annular convolution kernel $K_R$, Taylor error $O \( h^2 \)$ costs $O \( R h^2 \)$ in output $L^1$. For the affine approximation on a prefix, translation and dilation by $h$ preserve the $L^1$ norm after changing $K_R$ into $K_U$. All normalized affine outputs have support in a fixed bounded interval. There Cauchy--Schwarz and Plancherel bound the averaged $L^1$ norms by a constant times the square root of (3), with rapidly decaying kernel tails outside. The resulting bound is $O \( R^(- b') \)$ for some $b' > 0$, summable on the dyadic frequencies. A smooth low-pass cutoff and its dyadic differences give convergence in $L^1$ to an output density. This proves the measure theorem on all the rectangles and hence globally.



For the set theorem, choose homogeneous strongly separated subsystems of each $K_i$ with dimensions so close to the original that their sum exceeds one. This approximation by subsets is valid for finite similarity systems with overlaps; it is proved in the proof of Peres--Shmerkin's Theorem 2 and also in Banaji--Yu's Lemma 4.15. One can keep many separated cylinder words with the same generator counts. These words have the same slope. Passing to words of length two in this subsystem makes the slope positive if necessary. Use the uniform measure on each subsystem. The correlation dimension equals its Hausdorff dimension. Their product image supports an absolutely continuous probability and is contained in the original arithmetic product. Sections 2–5 give the analytic argument. The formal proof obtains positive length directly for homogeneous subsystems, then applies the set reduction. The final section identifies the Lean statements for this route. #link("https://arxiv.org/pdf/0705.2628#page=14")[Peres--Shmerkin] · #link("https://arxiv.org/pdf/2503.07508")[Banaji--Yu]



Algom, Rodriguez Hertz and Wang give the output-dilation identity and a perturbation estimate for smooth annular kernels. In their planar Proposition 3.1 the decay exponent for $q=2$ is $(S+kappa-2)/2$, where $S$ controls the input correlation sums and $kappa$ controls the mass of intervals of directions. This exponent is positive when $S+kappa>2$. The proof above obtains its decay using two independent sparse digit sequences. #link("https://arxiv.org/html/2609.36035v1#S3")[Algom, Rodriguez Hertz and Wang, Lemmas 2.2 and 2.4 and Proposition 3.1]



== The Shannon dimension threshold

<the-shannon-dimension-threshold>

Let $h_i = - sum_j w_(i j) log w_(i j) \/ \| log r_i \|$. Under the open set condition this is the Hausdorff dimension of the homogeneous Bernoulli measure. The product law in the main theorem is absolutely continuous whenever $sum_i h_i > 1$. All weights are positive and each measure has at least two distinct symbols. The following proof also explains why an $L^2$ conclusion for the output would be too strong.



Choose $M$ so the Shannon dimensions $d_i$ of the thick measures have sum greater than one. Here $d_i = h_i \( 1 - 1 \/ M \)$ for $i = 1 \, 2$, and $d_i = h_i$ otherwise. The two sparse measures stay unchanged from this point on. Each has a positive Frostman exponent, since its maps satisfy the open set condition and its largest symbol probability is less than one. Write $zeta > 0$ for an exponent of the first sparse measure. Its convolution with any probability has the same upper bound on interval masses. On fixed rectangles away from zero, the ratio $x_1 \/ x_2$ inherits this bound by conditioning on $x_2$. It also holds conditional on all the thick environment data below. Choose $2 delta < zeta$ and the associated sparse Fourier exponent $c > 0$. The exponents can be chosen using the band $\[ U \, 2 U \]$. Any fixed larger band away from zero is a finite union of comparable dyadic bands. A fixed reduction of $c$ absorbs the band constants. These exponents are independent of the next block length.



Let $J_i$ be the number of symbols in a thick block, and $L_i = - log r_i^M$. Group $N$ thick blocks into a word. Choose $gamma > 0$ so that $sum_i \( d_i - 2 gamma \) > 1$. Call a word good when its probability is at most $exp \( - N L_i \( d_i - gamma \) \)$. The bad probability $beta_i$ tends to zero as $N$ increases by the law of large numbers for the information of a symbol. Let the stationary reference measure in coordinate $i$ choose good words independently with their normalized probabilities. Its largest word probability is at most $exp \( - N L_i \( d_i - 2 gamma \) \)$ for all sufficiently large $N$. Its second probability moment is at most this maximum, so the correlation dimensions of the reference measures still sum to more than one. Their equal-depth words are separated under the original open set condition.



Fix a small target loss $epsilon.alt_0 < 1 / 4 min \( 2 c \, zeta - 2 delta \)$. Choose $N$ sufficiently large that $2 sum_i beta_i log J_i \/ L_i < epsilon.alt_0$. Use the master step $N a$ with the individual block times $N L_i$. The phase rotation is unchanged. At every prefix, including localizing cylinders and Taylor cutoffs, stop on these $N$-word boundaries. This keeps the law of the unexposed part of each good word out of the conditional tail. The argument for (1) applies to the stationary reference measures, with exponent $1 - epsilon.alt_0$, for almost every gradient under the original physical input law. This event and the neighborhoods of good gradients depend only on the reference laws. They still cover almost every point after disintegration over the environments.



In each independent coordinate disclose the good and bad flags and the values of all bad words. Given these data, every good position has the reference law, every bad position is fixed, and the sparse laws are untouched. Let $B_i \( m \)$ count bad positions in the first $m$ words. Almost surely $B_i \( m \) = beta_i m + o \( m \)$. For $h asymp R^(- 2 \/ 3)$ and $U = R h$, the physical prefix has $m_i tilde.op 2 log U \/ \( N L_i \)$ words. Retain a further $n_i = floor.l log U \/ \( N L_i \) floor.r$ words of its normalized tail. The count $b_i = B_i \( m_i + n_i \) - B_i \( m_i \)$ then satisfies $b_i \/ n_i arrow.r beta_i$. Normalized tails after this second cutoff affect a scalar output by $O_N \( U^(- 1) \)$, uniformly on the fixed rectangle and phase range.



Compare the difference of two independent conditional thick tails to that of two independent reference thick tails. At each disclosed bad position, require the two reference words to be equal. The chance of this event is the sum of their squared probabilities, at least $J_i^(- N)$. Their translations then cancel, exactly as the two copies of the prescribed bad word cancel. The product of all these events costs at most $product_i J_i^(N b_i)$ in the comparison of probabilities. This is at most $U^(epsilon.alt_0)$ for all sufficiently large $R$ in almost every environment. Thus the probability of every interval of length $1 \/ U$ for the conditional difference is $O \( U^(- 1 + 2 epsilon.alt_0) \)$, by (1) for the stationary reference after enlargement by $O_N \( 1 \/ U \)$. Covering larger intervals by intervals of length $1 \/ U$ and summing the Gaussian tails proves (2) at this scale with $U^(2 epsilon.alt_0)$. Constants and starting scales can depend on the environment and rectangle.



The coarse prefix ratio differs by $O_N \( h \)$ from the actual ratio with the same aspect multipliers. On a localizing cylinder, the untouched first sparse tail gives the conditional ratio exponent $zeta$. Thus (3) has right side $O \( U^(2 epsilon.alt_0) \( U^(- 2 c) + U^(2 delta - zeta) \) \)$. Taylor approximation, $L^1$ rescaling and the dyadic sum proceed as in the main proof. Countably many cylinders cover the good gradients. Integrating the absolutely continuous conditional laws proves the assertion.



For a strict test, take three base-five measures with digits zero and one and weights $3 \/ 4 \, 1 \/ 4$. Their Shannon dimensions sum to more than one and their correlation dimensions sum to less than one. Even the supports of each pair have dimension sum below one. For a different test, take two independent middle-thirds measures translated to $\[ 1 \, 2 \]$, each with lower-digit probability $p = 19 \/ 25$. Their Shannon dimensions sum to more than one, since $25^50 > 3^25 19^38 6^12$. Their product has an absolutely continuous law. But mass at least $p^(2 n)$ lies in $\[ 1 \, 1 + 3 dot.op 3^(- n) \]$. Since $3 dot.op 19^4 > 25^4$, this violates the interval-mass estimate from Cauchy--Schwarz for an $L^2$ density.



== Curved maps and prescribed distance pins

<curved-maps-and-prescribed-distance-pins>

The correlation-dimension proof also applies to a real $C^2$ function $G$ on a neighborhood of the product whenever its Hessian is nonsingular at almost every input point. Here the coordinate measures are the nonatomic, homogeneous, orientation-preserving open-set Bernoulli laws of the main theorem. We explain both uses of the gradient, since its coordinates may now be dependent.



Take a small convex rectangle about a point with Hessian $A$ invertible. Write $sigma$ for the least singular value of $A$. Choose the rectangle so that $parallel D^2 G - A parallel < sigma \/ \( 2 sqrt(k) \)$ throughout. For any nonzero vector $d$, some coordinate of $A d$ has absolute value at least $sigma \| d \| \/ sqrt(k)$. Along that coordinate $d dot.op nabla G$ is strictly monotone, with derivative bounded away from zero by $sigma \| d \| \/ \( 2 sqrt(k) \)$. Condition on the other physical coordinates. On any product cylinder in the rectangle, the probability that $d dot.op nabla G$ lies in a given interval of radius $u$ is at most $C \( u \/ \| d \| \)^zeta$. Here $zeta > 0$ is a common interval-mass exponent of the original coordinate marginals. The constant may depend on the cylinder and does not depend on $d$.



Taking coordinate vectors for $d$ shows that each partial derivative vanishes on a null set. Refine the rectangle so the first two partial derivatives are bounded away from zero. Apply the same estimate to each vector of coordinate prefix differences, including its deterministic aspect multipliers. This proves the exponential separation step for the scalar model. For the exceptional ratio estimate, use $d = e_2 - t e_1$ and the upper bound for $\| partial_1 G \|$ on this rectangle. The vector has norm at least one for every real $t$. Restoring the fixed aspect multipliers and enlarging the interval for the $O \( h \)$ Taylor error gives the same $U^(- zeta)$ bound as in (3). The remaining Fourier argument uses only the bounded second derivative. A countable cylinder cover proves absolute continuity.



In particular $G \( x \) = sum_i \( x_i - c_i \)^2$ has Hessian $2 I$ for every fixed point $c$. Taking the square root preserves absolute continuity of this nonnegative distribution. Therefore for every prescribed point $c in bb(R)^k$, the distances from $c$ to a Cartesian product of nontrivial finite real self-similar sets have positive length if their dimensions sum to more than one. For arbitrary set systems use uniform measures on the same homogeneous strongly separated subsets as in the main theorem. The dimension condition is strict. Simon and Taylor give a dimension-one four-corner product with null distance image at almost every planar pin. #link("https://arxiv.org/pdf/1707.01407#page=7")[Simon--Taylor, Corollary 2.8 and Remark 2.9]



== Which analytic functions give positive length?

<which-analytic-functions-give-positive-length>

Let $k gt.eq 2$, let $Omega = product_i I_i$ be a product of open intervals, and let $F : Omega arrow.r bb(R)$ be real analytic. The following properties are equivalent.



+ For every choice of nontrivial compact self-similar sets $K_i subset I_i$ with $sum_i dim_H K_i > 1$, the image $F \( product_i K_i \)$ has positive Lebesgue measure.

+ The functions $partial_1 F \, dots.h \, partial_k F$ are linearly independent over the real constants. Equivalently, there is no fixed nonzero vector $d$ such that $F$ is constant on every line segment in $Omega$ parallel to $d$.



Under condition 2, the pushforward of a product of the homogeneous open-set Bernoulli measures in the main theorem is absolutely continuous whenever their Shannon dimensions sum to more than one. In two variables condition 2 fails exactly for functions of one linear form. The statement concerns a universal choice of input sets.



=== A uniform estimate for the derivative

<a-uniform-estimate-for-the-derivative>

Suppose independent real variables $X_i$ have compact supports in $I_i$ and satisfy an interval bound $Pr \( X_i in J \) lt.eq C \| J \|^zeta$, for some $zeta > 0$ and every interval of length at most one. There are constants $C' \, eta > 0$ such that for unit vectors $d$,



$ Pr #scale(x: 120%, y: 120%)[\(] \| d dot.op nabla F \( X \) \| < u #scale(x: 120%, y: 120%)[\)] lt.eq C' u^eta \, #h(2em) 0 < u < 1 . $



The exponent can be chosen in terms of the compact support box, the function and $zeta$, independently of the mass constants.



For fixed $d$, the analytic function $f_d = d dot.op nabla F$ is not identically zero on the connected domain. At each point some mixed derivative of finite order, including order zero, is nonzero. By continuity and compactness, the product of the unit sphere and the compact support box has a finite cover by products of direction neighborhoods and open rectangles such that one specified mixed derivative has absolute value at least a positive constant throughout each product. All the needed higher derivatives are uniformly bounded on slightly larger compact rectangles. We can sum the estimates on the finitely many rectangles that apply to a given $d$. We only restrict the variables to these rectangles in upper bounds, so their interval estimates still apply.



Here is the required mixed derivative estimate. On a rectangle where $\| partial^alpha f \| gt.eq c$, induct on $\| alpha \|$. For order zero the claim is immediate. If $alpha_j > 0$, apply the inductive estimate to $g = partial_j f$, obtaining a bound $C v^(eta')$ for the event $\| g \| < v$ in the rectangle. On each line in coordinate $j$, split its bounded interval into $O \( 1 \/ v \)$ pieces of length at most $v \/ \( 2 \( 1 + sup \| partial_(j j) f \| \) \)$. If a piece meets $\| g \| gt.eq v$, then $g$ has a fixed sign there and $\| g \| gt.eq v \/ 2$. The portion where $\| f \| < u$ fits in an interval of length at most $4 u \/ v$. Conditioning on the other coordinates and summing the interval bounds gives



$ C v^(eta') + C v^(- 1) \( u \/ v \)^zeta . $



Set $v = u^theta$ with $0 < theta < zeta \/ \( 1 + zeta \)$. Both terms give positive powers of $u$. This proves the uniform estimate without assuming that the Hessian has full rank.



=== Application to the image law

<application-to-the-image-law>

In the proof of (1), let $d$ be a difference of joint prefix coordinates including their phase multipliers. A distinct pair has $\| d \| gt.eq c_1 e^(- a n)$. Apply the uniform estimate to $d \/ \| d \|$ to make the probability of a projected gap $< e^(- D n)$ exponentially small with arbitrarily large exponent as $D$ increases. This is the separation needed at Haar-almost every phase for almost every gradient. The $L^2$ projection theorem and the neighborhood estimate in (1) now apply to the thick reference.



Taking $d = e_i$ also shows that the partial derivatives vanish only on null sets. Localize where the first two are bounded away from zero. The bad-ratio test for $partial_2 F \/ partial_1 F$ in an interval of radius $u$ about $t$ implies $\| \( e_2 - t e_1 \) dot.op nabla F \| lt.eq C u$. The vector in this expression has length at least one. The deterministic factors coming from the physical aspect ratios are bounded at the fixed block size, and the coarse prefix changes the ratio by $O \( h \)$. The uniform estimate therefore supplies the positive exponent for (3). After taking $2 delta$ below this exponent, the Fourier estimate, Taylor approximation and dyadic $L^1$ convergence give absolute continuity under the correlation-dimension hypothesis.



For the Shannon version the exponent for the bad-ratio test must be fixed before the grouping length $N$. In the first two conditional marginals the untouched sparse measures give positive interval exponents independent of $N$. For each other coordinate, use the original notation of the Shannon proof. For almost every disclosed environment, at least half the positions among the first $m$ words are good for all sufficiently large $m$, if $N$ is large enough that $beta_i < 1 \/ 2$. Each good word has conditional mass at most $exp \( - N L_i \( d_i - 2 gamma \) \)$. Bad words have mass one. The open set condition bounds the number of level-$m$ cylinders meeting an interval of length $exp \( - m N L_i \)$ by a constant independent of $m$. Indeed their translations are separated by a fixed multiple of that length and their supports have comparable diameter. Interpolation between successive $m$ shows that $\( d_i - 2 gamma \) \/ 2$ is an interval exponent for this coordinate, with a constant allowed to depend on $N$ and the environment. Choose $gamma < min_i d_i \/ 4$ while keeping $sum_i \( d_i - 2 gamma \) > 1$. We now have one positive $zeta$, independent of $N$, for all conditional coordinates. Conditional on the coordinate environments they remain independent.



Apply the uniform derivative estimate on a fixed compact physical box. Its exponent is independent of $N$. Fix the sparse Fourier exponents using this value before choosing $N$ in the Shannon proof. For exponential separation of the reference thick measures it suffices to use the original gradient distribution and then disintegrate the resulting full-measure event. For the bad-ratio test use the conditional gradient law just established. Localize on the full-word cylinder rectangles of that proof and take their countable union. On an unbounded domain, or for different compact subsets, the proof is made separately on each compact box. This proves the claimed measure statement. Strongly separated homogeneous subset approximation, followed by the uniform measure construction, gives property 1 for all the set systems in the statement.



=== Counterexamples whenever a direction is lost

<counterexamples-whenever-a-direction-is-lost>

Suppose $0 eq.not d$ annihilates the gradient everywhere, and let $m$ be the number of its nonzero coordinates. On the convex domain $Omega$ the function factors through the linear quotient along $d$. Locally the resulting function is smooth, hence Lipschitz on small compact boxes. Work near any interior point and shrink the input sets to fit one such box.



For $m gt.eq 2$ choose $1 \/ m < gamma < 1 \/ \( m - 1 \)$. At a large integer base $b$ put $l = floor.l b^gamma floor.r$. In each coordinate of the support of $d$, use the set with digits $0 \, dots.h \, l - 1$, scaled by $d_i$ and then by a common small constant. In each other coordinate use the same base with digits zero and one. Translations fit the chosen box. The total input dimension is $m log_b l + \( k - m \) log_b 2 > 1$ for large $b$.



After dividing the active coordinates by their respective $d_i$, the quotient takes $m - 1$ differences from one chosen active coordinate. Per level there are at most $\( 2 l - 1 \)^(m - 1) 2^(k - m)$ resulting vectors of digits. Iterating this cover bounds the dimension of the projected product by



$ \( m - 1 \) log_b \( 2 l - 1 \) + \( k - m \) log_b 2 < 1 $



for large $b$. A Lipschitz image of that set has zero length. If $m = 1$, give the ignored coordinate an interval and give the others nontrivial sets with dimension sum strictly between zero and one. The original dimension sum exceeds one and the image still has zero length. Even the ignored interval can be replaced by a separated set of dimension sufficiently close to one.



For $k = 2$ one can make the two input dimensions as close to one as desired. If both entries of $d$ are nonzero, choose $l = floor.l b \/ 3 floor.r$. Their one-dimensional quotient has at most $2 l - 1 < b$ digits. If only one entry is nonzero the function depends on just one coordinate, for which a set of dimension arbitrarily close to one from below suffices.



The polynomial $\( x + 2 y \)^3 + 3 x - y + z^4$ has singular Hessian everywhere. Its gradients at the origin and the first and third unit vectors have determinant 84, so its images satisfy the positive conclusion. In contrast, $\( x - y \)^2 + \( z - y \)^2$ loses the direction $\( 1 \, 1 \, 1 \)$. At base 257 and digits $0 \, dots.h \, 7$, the input dimensions sum to $1.1242 dots.h$. Its quotient has just 169 possibilities per level, and hence dimension at most $0.9245$. Two full digit levels give 262,144 tuples, 28,561 quotient vectors and 5,499 distinct polynomial outputs.



Analyticity is used when nonvanishing of some derivative is inferred at every point. A smooth function can agree with a function of $x + y$ on an open square and change in a different direction elsewhere. Putting the two counterexample sets in that square defeats the global criterion for such a function.


#pagebreak()
== Lean verification of the set theorem

The accompanying formalization proves the exact statement of Conjecture 4.5 for every finite family of admissible sets. It permits arbitrary contraction ratios, reflections, overlapping images and a factor containing zero. Its final declaration is #raw("BanajiYu.Continue45.conjecture45"). The product in that declaration is the image of the full Cartesian product under multiplication. The formal conclusion applies to the set theorem in Section 1. Sections 6–8 give further written results.

The proof first selects a homogeneous separated subsystem from each factor in a positive interval after a possible reflection. The sum of the subsystem dimensions still exceeds one. In long blocks of digits, the suffixes supply a projected Fourier estimate uniformly over the remaining phases. Choosing one cylinder in the resulting open neighborhood lets the same estimate hold at each later stop. Two independent reserved digits control how often both remaining Fourier factors can be large in the same frequency band.

On a cylinder of diameter $h$ the arithmetic product and its affine approximation differ by at most a constant times $h^2$. Smoothing at radius $r$ turns this into a mass error of order $h^2 / r$. At the successive output radii $r = 2^(-(12n+j))$, the proof uses $h = 2^(-(8n+j))$ with $0 lt.eq j < 12$. Both this error and the Fourier error have summable bounds. The smoothed probabilities place mass one arbitrarily close to the compact product. The summable estimate for changes in mass then gives positive Lebesgue measure for that product. This argument proves the set theorem independently of Conjecture 4.6.

A clean build compiled 275 Lean modules, including 175 pinned upstream modules. The final theorem uses propositional extensionality, classical choice and quotient soundness. #link("https://github.com/oakplank/banaji-yu-product-sets")[Source, dependency credits and reproduction instructions]

#v(.7em)
#line(length: 100%, stroke: .4pt + luma(185))
#text(size: 9.7pt)[Jacob Branch directed the research. OpenAI Codex developed the proofs and ran the computational checks. A Claude review contributed the homogeneous subsystem reduction. The written extensions and their scope are identified above.]
