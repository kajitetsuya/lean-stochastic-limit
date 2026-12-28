# Functional limit theorems under dependence (`FunctionalLimit`)

Functional central limit theorems in `C([0, 1], E)` for partial sums of dependent random vectors. The starting points
are Merlevède, Peligrad, and Utev (2019), "Functional CLT for martingale-like nonstationary dependent structures",
*Bernoulli* 25, and Chapter 31 of Davidson (2021), *Stochastic Limit Theory*, 2nd ed. The aim is general results for
later use, not a formalization of either. The library uses `MartingaleLimit` and `LongRunVariance`.

Dependence enters through an approximation by martingale differences, and the variance through one condition,
`HasLongRunLimit`: the Bartlett estimators with a fixed number of lags, computed from the observations up to time `t`,
converge first in `n` and then in the number of lags. Together with `ShortRange`, the same condition makes the
estimators of `LongRunVariance` consistent, so the limits of the partial sums and of the studentizing statistic come
together. Without `ShortRange`, as for Maxwell–Woodroofe and ρ-mixing arrays, the library proves only that the Bartlett
estimator is consistent for some sequence of lags (`HasLongRunLimit.exists_tendstoInProb_bartlett`), and it has no
studentized theorem for those arrays.

When the limit variance is not random, the convergence of the variances of the partial sums suffices for near-epoch
dependent arrays and for ρ-mixing arrays, where `HasLongRunLimit` follows from it. It does not suffice under `ShortRange` or
`IsMaxwellWoodroofe` alone: `FunctionalLimitExamples/VarianceMixture.lean` has martingale differences `ξ ε t` whose
partial sums have the variances of a Brownian motion and do not converge to one.

| Condition | Main results | Files |
|---|---|---|
| `ShortRange` (Hannan's condition, mixingales of size `-1/2`, linear processes) | Stable form with a random variance process; weak form for rows on different probability spaces; time-changed Brownian motion for real arrays, and Gaussian processes with independent increments for vectors | `StableFCLT`, `WeakFCLT`, `GaussianLimit`, `PartialSums` |
| Near-epoch dependence of size `-1/2` on strong mixing of size `-p/(p - 2)`, `p > 2` moments | `tendstoInDistribution_of_nearEpoch`, also for vectors; `tendstoInDistribution_timeChange_of_nearEpoch` for clocks that may jump | `NearEpoch` |
| Nested filtrations | The random variance process needs no measurability condition, and the convergence is stable relative to the full σ-field | `Nested` |
| Stationary sequences, not necessarily ergodic or adapted | `exists_stableTendsto_stationary`, `exists_stableTendsto_of_hannan`; ergodic vectors | `Stationary` |
| Nonstationary Maxwell–Woodroofe condition: `∑ᵢ 2^(-i/2) δ i < ∞` for the conditional means of block sums, with the Lindeberg condition | `IsMaxwellWoodroofe.stableTendsto` and the weak forms | `MaxwellWoodroofe` |
| ρ-mixing with `∑ⱼ ρ(2^j) < ∞`, second moments, and the Lindeberg condition | `IsRhoMixingArray.tendstoInDistribution_timeChange` and forms for interpolated sums and vectors; identically distributed sequences, with Donsker's theorem as a special case | `RhoMixing`, `RhoMixingFCLT`, `RhoMixingSequence` |
| Any array with martingale approximations, `IsMartingaleApproxArray` | The general theorem behind the last two rows | `MartingaleApprox` |
| Studentized processes | Under `ShortRange`, or for any consistent estimator: a standard Brownian motion in the limit, also when the limit variance of a stationary sequence is random; for arrays, the limit `W (η t) / √(η 1)`, which is standard when `η` is linear | `Studentized` |

The other files hold the tools: maximal inequalities (`Maximal`, and `ConditionalMaximal`, which extends the inequality
of Peligrad and Utev (2005) to nonstationary arrays), the regrouping of martingale differences (`Approximation`,
`ShortRange`), quadratic variations (`Bracket`), and the Lindeberg property (`Lindeberg`).

What differs from the sources:

- Davidson's Theorem 31.5 assumes `sup n max c² < ∞` and the equicontinuity of `∑ c²` over short intervals. Here
  `max c → 0`, a bound on `∑ c²`, and the continuity of the limit variance suffice.
- Merlevède, Peligrad, and Utev treat real arrays, with a limit `c W` or, in Comment 4.3 of the arXiv version, a Brownian
  motion with a changed clock. Here the variables can also be vectors, the limit variance can be a random process, and
  the convergence is stable. Their condition on the variance uses conditional expectations of block sums, and the one here
  uses sample autocovariances. On the other hand, their Theorem 3.1 has a weaker condition on the conditional means than
  `IsMaxwellWoodroofe`.
- For Maxwell–Woodroofe and ρ-mixing arrays, the second moments are at most `c n ^ 2` with `K n * c n ^ 2` bounded. The
  sources ask only that the sum of the second moments be bounded, so arrays with very unequal variances are not covered.
- The limits are in `C([0, 1], E)`. The theorems hold for every continuous process that is uniformly close to the partial
  sums.
- In the theorems for vectors with a general variance function `Q`, the user supplies the Gaussian limit law
  (`IsGaussianMartingaleLaw`). `timeChangedBrownianPath` constructs it when `Q t v` is a finite sum of terms `Cᵢ(t) ⟪aᵢ, v⟫²`.

Not covered: near-epoch dependence on φ-mixing; convergence to stochastic integrals (Davidson, Chapter 32); limits
with a random covariance matrix for stationary vectors that are not ergodic; fractional limits; and the quenched
theorem and the applications to functions of linear processes and random walks in random scenery of Merlevède, Peligrad,
and Utev.

We found no error in the parts of the sources that this library uses. The Bernoulli article was read only in the arXiv
version (1803.11106). It attributes the central limit theorem for ρ-mixing arrays to Utev (1990), which was not consulted; its
Theorem 4.1 is the functional form, which answers a question of Ibragimov.

## Examples (`FunctionalLimitExamples`)

- `MovingAverage`: `ε t + θ ε (t - 1)` with independent and identically distributed innovations and second moments only,
  from the ρ-mixing theorem.
- `Autoregression`: a stationary first-order autoregression with bounded innovations, from the near-epoch theorem.
- `NearEpochSequence`: Theorem 31.5 of Davidson under strong mixing.
- `VarianceMixture`: the counterexample described above.
