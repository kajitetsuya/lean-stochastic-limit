# Long-run variance estimation (`LongRunVariance`)

Consistency of kernel (heteroskedasticity and autocorrelation consistent, HAC) estimators. The starting point is de
Jong and Davidson (2000), "Consistency of Kernel Estimators of Heteroscedastic and Autocorrelated Covariance
Matrices", *Econometrica* 68, 407–423. The aim is general results for later use, not a formalization of the paper.

For a row `X t`, `t ∈ I n`, of random vectors in a Hilbert space and a continuous bilinear map `B`, the estimator is
`∑ₜ ∑ₛ w(t, s) B (X t) (X s)`, and its target is `∑ₜ ∑ₛ E B (X t) (X s)`. The dependence condition implies that the
scores have mean zero, so the target is the covariance of their sum; scores with estimated means are covered as
estimated scores. Rows are normalized by the user, so trends and unequal variances are allowed, and the target need not
converge.

| File | Main results |
|---|---|
| `Schur`, `MartingaleArray`, `Decomposition` | Bounds for quadratic forms, through Schur's test and decompositions into martingale differences |
| `Comparison` | The condition `ShortRange`; every admissible weighting scheme is close in `L¹` to the Bartlett estimator with a large fixed number of lags |
| `Consistency` | Consistency in probability and in `L¹` for every admissible scheme, given only a law of large numbers for the sample autocovariances at each fixed lag; a version with random limits |
| `Spectral`, `Kernel` | Kernels that are cosine transforms of integrable functions, with bandwidth `γ → ∞` and `γ = o(n)` |
| `Windows` | The Bartlett, Parzen, Tukey–Hanning, and quadratic spectral kernels, trapezoidal flat-top kernels, mixtures of triangles, affine combinations and rescalings, and a criterion for kernels with compact support |
| `KernelClass` | `IsLagKernel`, the kernel class of the paper, which allows finitely many discontinuities; consistency for the whole class, with estimated scores, also under near-epoch dependence |
| `Plugin` | Estimated scores: the effect is negligible if `n ∑ₜ ‖X̂ t - X t‖²` is bounded in probability (for scores normalized by `n^(-1/2)`, `∑ₜ ‖X̂ t - X t‖² = O_p(1)`), still with `γ = o(n)` |
| `Scores` | This condition holds for sample demeaning, and for least squares residuals under a fourth moment condition on the regressors; `ShortRange` implies mean zero |
| `Bandwidth` | Data-dependent bandwidths `γ n * α n`, where `α n` stays in a compact subset of `(0, ∞)` with high probability and need not converge |
| `Projections` | `ShortRange` for martingale differences, under Hannan's condition, and for mixingales of size `-1/2` |
| `LinearProcess` | `ShortRange` for two-sided linear processes with summable coefficients and martingale difference innovations |
| `LagLaws`, `StrongMixing`, `NearEpoch` | Covariance and mixingale inequalities for strong mixing; the law of large numbers at fixed lags at any mixing rate; `IsRegularLagWindow.tendstoInProb_nearEpoch`: consistency for arrays that are near-epoch dependent of size `-1/2` on a strong mixing array of size `-p / (p - 2)`, `p > 2`, with estimated scores and a data-dependent bandwidth |
| `Stationary` | Stationary sequences under Hannan's condition, without ergodicity: the long-run variance exists as an `L¹` limit, is random in general and constant in the ergodic case, and every kernel estimator is consistent for it |
| `Studentize` | Feasible `t` and Wald statistics are close to the infeasible ones when the inverse of the long-run variance is bounded in probability |

What differs from the paper:

- Dependence enters through `ShortRange` and a law of large numbers at fixed lags. Near-epoch dependence is one
  sufficient condition, and the result applies to other conditions that give these two.
- The kernel itself need not be integrable.
- With estimated scores, the paper assumes a bound on the sums of squared derivatives of the scores (its condition
  (2.8)), and in addition either a uniform law of large numbers for the derivatives (its condition (2.9)) or
  `γ = o(n^(1/2))`. Here only a condition like (2.8) is needed, in the form `∑ₜ ‖X̂ t - X t‖² = O_p(1)` above. So
  `γ = o(n)` suffices, and the scores need not be differentiable.
- Data-dependent bandwidths are allowed under the condition of the paper's Theorem 2.3 on the ratio, and without
  its condition (2.11) on the kernel. The spectral density has to satisfy its condition (2.12) and be continuous, and
  the kernel has to be continuous.
- The limit can be random, for stationary sequences that are not ergodic.

Not covered: the truncated (uniform) kernel, whose transform is not integrable; size conditions with φ-mixing;
rates of convergence, mean squared errors, and optimal or automatic bandwidths; prewhitening; and fixed-`b` limits.
Laws of large numbers at fixed lags are proved for strong mixing and for stationary sequences, and other cases have
to supply their own.

## A gap in de Jong and Davidson (2000)

The last step of (A-17), p. 414, bounds the sum `γ⁻¹ ∑ₗ k(l/γ)²` over large lags by a multiple of the integral of
`k²` over the tail. The limit `ψₙ → ψ` before (A-13) also replaces a sum over all lags by an integral, and so do the
rates in (A-49) and (A-55), pp. 419–420, in the proof of Theorem 2.2. None of these steps follows from Assumption 1.
`gap` in `LongRunVarianceExamples/KernelGap.lean` proves this for (A-17) and for the limit before (A-13): it gives a
continuous kernel of the paper's class, with values in `[0, 1]` and a nonnegative spectral density, and bandwidths
`γ → ∞` with `γ/n → 0`, for which both sums diverge.

The conclusions are not affected. The proof here uses only that the kernel is close to one near zero and tends to zero
at infinity, apart from finitely many points. `IsLagKernel.tendstoInProb_nearEpoch` gives the conclusion of Theorem
2.1 for the whole class under strong mixing. For kernels with a monotone integrable bound, such as those used in
practice, the paper's steps hold.

## Examples (`LongRunVarianceExamples`)

`Autoregression` applies the near-epoch theorem to a first-order autoregression with the Newey–West estimator, sample
demeaning, and a random bandwidth factor. `KernelGap` is the kernel described above.
