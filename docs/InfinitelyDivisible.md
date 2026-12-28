# Infinitely divisible and stable laws (`InfinitelyDivisible`)

General limit theorems for sums of independent random vectors in a finite-dimensional inner product
space: infinitely divisible limits of null arrays, α-stable limits for heavy tails, and domains of
attraction. The library depends on Mathlib only, and not on `MartingaleLimit`.

| File | Main results |
|---|---|
| `Kernel`, `Exponent`, `Lift`, `MeasureLimits` | The Lévy–Khintchine kernel with the continuous truncation `x / max(1, ‖x‖)`, exponents and their Gaussian averages, continuous logarithms, and Lévy's continuity theorem without a given limit law |
| `Existence`, `Convergence`, `Closure`, `Triplet` | Every triplet `(b, C, ν)` has exactly one law and a law has at most one triplet; laws converge weakly if and only if their triplets converge |
| `Centering`, `NullArray`, `LimitTheorem` | The general limit theorem for null arrays: centered row sums converge to the law with triplet `(b, C, ν)` if and only if the truncated means, the truncated variances, and the sums of the laws away from the origin converge. No moments are assumed, and rows can live on different probability spaces. Infinitely divisible laws are the laws with a triplet, and they are closed under weak limits |
| `Types`, `Scaling` | Convergence of types; triplets of affine images |
| `Stable` | Limits of normalized sums of independent copies are stable; nondegenerate stable laws are the Gaussian laws and the laws without a Gaussian part whose Lévy measure is homogeneous of index `α ∈ (0, 2)`, with scales `n^(1/α)` |
| `Polar`, `StableIntegral`, `StableCharFun` | Homogeneous Lévy measures in polar coordinates, and the characteristic functions `exp(i⟪c, t⟫ + ∫ stableSymbol α ⟪u, t⟫ σ(du))` of stable laws with spectral measure `σ`, including `α = 1`; existence for every `α`, `σ`, and `c`; strict stability for `α ≠ 1` and `c = 0`; symmetric laws |
| `StableTails` | `x^α P(‖X‖ > x)` converges for a stable law, and `E ‖X‖^p < ∞` if and only if `p < α` |
| `RegularVariation`, `Karamata`, `HasNegligibleSmallJumps` | Regularly varying tails, the moment bounds of Karamata's theorem that limit theorems need, and arrays whose small jumps are negligible |
| `DomainAttraction` | A law is in the domain of attraction of a stable law with `α < 2` if and only if it is regularly varying with a proportional limit measure; the criterion for given norming constants |
| `Spectral` | The same in terms of the radial tail and the weak convergence of `X / ‖X‖` given `‖X‖ > x`; on the line, a regularly varying tail with tail balance |
| `StableCLT` | The stable central limit theorem for i.i.d. random vectors with a regularly varying law: norming constants with `n P(‖X‖ > a n) → 1`, no centering for `α < 1`, centering at the mean for `α > 1`, and at the truncated mean for every `α ∈ (0, 2)`, including `α = 1` |
| `NormalAttraction`, `NormalReal`, `FiniteVariance` | The domain of attraction of Gaussian laws, also with infinite variance: in finite dimensions through truncated covariances, and on the line through `y² P(\|X\| > y) / E min(\|X\|, y)² → 0`. Finite second moments suffice in every finite dimension, with singular covariances allowed, and tails of index `-2` suffice on the line |
| `Inversion`, `Domination`, `LocalLimit` | Local limit theorem for densities: if normalized sums converge to a stable law (Gaussian with infinite variance included) that is not concentrated on a hyperplane, and some convolution power has a bounded density, then the densities converge uniformly |
| `Lattice` | Local limit theorem for lattice laws in finite dimensions (Gnedenko), with the minimality of the lattice necessary and sufficient |
| `TotalVariation` | The same sums converge in total variation if and only if some convolution power is not singular (Prokhorov) |
| `SelfDecomposable`, `NormalizedSums`, `SelfDecomposableTriplet` | Self-decomposable laws (Lévy's class L) are infinitely divisible, they are exactly the limits of normalized sums of independent vectors, not necessarily identically distributed, whose normalized summands are uniformly negligible, and they are characterized by their Lévy measures |
| `PartialAttraction` | A law is infinitely divisible if and only if it has a domain of partial attraction (Khintchine), and one law can belong to the domains of partial attraction of all infinitely divisible laws (Doeblin) |
| `Unimodal`, `UnimodalReal`, `SymmetricUnimodal` | α-unimodal laws in finite dimensions are scale mixtures (Khintchine; Olshen and Savage); on the line, weak limits of unimodal laws, convolutions of symmetric unimodal laws (Wintner), and unimodality of symmetric self-decomposable and stable laws |
| `SpecialLimits`, `WeakLaw` | Criteria for null arrays: normal and degenerate limits without moments, Lindeberg's theorem for random vectors and Feller's converse, the Kolmogorov–Feller weak law for vectors, relative stability with given norming, Raikov's theorem, and Poisson limits, explicit for arrays of counts and in terms of the general limit theorem on the line |
| `FiniteMoments` | An infinitely divisible law has a second moment if and only if its Lévy measure has one; its mean and variance; Kolmogorov's formula and its converse; weak limits of laws with bounded second moments |
| `ConvergingVariances` | For null arrays of centered vectors, convergence in law together with the covariances is equivalent to weak convergence of the second-moment measures (Kolmogorov's function in several dimensions) |
| `StableDensity` | Stable laws that are not concentrated on a hyperplane have infinitely differentiable densities |

Most criteria for arrays are stated with products of characteristic functions.
`tendstoInDistribution_sum_iff_prod` in `LimitTheorem` translates them to convergence in distribution of
sums of independent random vectors.

Not covered yet: norming by linear operators in place of scalars (operator-stable laws); joint limits of
sums and sums of squares, and self-normalized sums under heavy tails; dependent summands; functional
limits (stable Lévy processes, which need Skorokhod space); local limits for laws that have neither a
density nor a lattice (Stone); unimodality of all self-decomposable laws (Yamazato), including
nonsymmetric stable laws; rates of convergence to stable laws other than the normal law; and
infinite-dimensional spaces.
