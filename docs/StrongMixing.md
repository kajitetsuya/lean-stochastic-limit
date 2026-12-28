# Limit theory under strong mixing (`StrongMixing`)

Limit theorems and inequalities for strongly mixing sequences, under conditions that link the mixing rates and the tails
of the variables. The starting point is Rio (2017), *Asymptotic Theory of Weakly Dependent Random Processes*, Chapters 1
to 6. The aim is general results for later use, in particular for empirical processes, not a formalization of the book.
The library uses the other three, and its functional limit theorems come from `FunctionalLimit`.

The coefficient `a` is Rosenblatt's, `|P(A ∩ B) - P(A) P(B)| ≤ a`, and Rio's `α` is `2 a`. The conditions use the quantile
function `Q` of `|X|`. The central limit theorem needs `∑ₖ ∫₀^{2 a k} Q² < ∞` (`mixingIntegral`), the condition of Doukhan,
Massart, and Rio (1994). `mixingLength a u`, one plus the number of lags with `u < 2 a k`, is the block length in the
inequalities. It is one more than the number of lags that Rio's `α⁻¹` counts, which affects constants only. Three strengths
of mixing appear: between level sets of two variables (`TailMixingLE`), between a σ-algebra and the level sets of one
variable (`LevelMixingLE`), and between two σ-algebras (`AlphaMixingLE`). The limit theorems for sequences take a family
of σ-algebras `𝒜 t` to which the variables `X t` are adapted. So for `X t = f (ξ t)`, with `ξ t` in any measurable space, one
mixing condition on the `ξ t` serves for all `f`.

| Result | Main theorems | Files |
|---|---|---|
| Covariance inequality, also for conditional expectations | `TailMixingLE.ofReal_abs_covariance_le`, `LevelMixingLE.lintegral_mul_condExp_sub_le` | `Quantile`, `Covariance` |
| Central and functional central limit theorems for arrays, without stationarity | `IsStrongMixingArray.tendstoInDistribution_sum`, `.tendstoInDistribution_timeChange`; stable convergence through `IsProjectiveArray.isMartingaleApproxArray` | `Projective`, `Array`, `ArrayFCLT` |
| The same for sequences of variables, with the series of the covariances as the variance | `tendstoInDistribution_sum_of_covarianceStationary`, `tendstoInDistribution_of_covarianceStationary` | `Sequence` |
| The same for sequences of random vectors; the limits are the multivariate normal distribution and a combination of independent Brownian motions | `tendstoInDistribution_sum_multivariateGaussian`, `tendstoInDistribution_brownianMotion_of_covarianceStationary` | `Vector` |
| Sequences that start at time `0`, for variables and for vectors | `tendstoInDistribution_sum_range_of_strongMixing`, `tendstoInDistribution_sum_range_multivariateGaussian` | `OneSided` |
| Sufficient conditions, for bounded variables and for moments of order `p > 2` | `mixingIntegral_ne_top_of_bounded`, `_of_rpow`, `_of_moment` | `Conditions` |
| Maximal inequalities, for second moments and for probabilities | `lintegral_iSup_sum_sq_le_of_mixing`, `sq_mul_measure_le_runningMaxSum_le` | `Maximal`, `Series`, `WeakMaximal`, `Truncation` |
| Strong laws, `S_n / n ^ (1 / r) → 0` for `1 ≤ r < 2`, without stationarity | `tendsto_sum_div_of_mixing`, `tendsto_sum_div_rpow_of_mixing` | `StrongLaw` |
| Almost sure convergence of series | `exists_tendsto_sum_of_mixing` | `Series` |
| Coupling: a variable independent of the past, close in `L¹`; and a whole sequence of them | `exists_coupling_of_levelMixing`, `exists_coupling_sequence` | `Coupling`, `CouplingSequence` |
| Bennett's inequality for independent variables, and the Fuk–Nagaev inequality under mixing | `measureReal_exists_le_sum_le_bennett`, `measure_exists_le_abs_sum_le_fukNagaev` | `Bennett`, `FukNagaev` |
| Moments of order `p > 1` of the maximum of the partial sums (Rosenthal type) | `lintegral_iSup_rpow_le_of_mixing`, `exists_forall_lintegral_iSup_rpow_le` | `Moments` |
| Inequalities that count only the lags below `n`, and the order `n ^ (p / 2)` of the moments at the boundary rate | `lintegral_iSup_sum_sq_le_upTo`, `lintegral_iSup_rpow_le_upTo`, `exists_forall_lintegral_iSup_rpow_le_of_rate` | `TruncatedLength` |
| Bounded law of the iterated logarithm | `ae_eventually_abs_sum_le_of_mixing` | `BoundedLIL` |

What differs from Rio (2017):

- The central limit theorem for arrays gives the functional form, also for random vectors. The proof goes through
  martingale approximations, so the stable forms of `FunctionalLimit` apply as well.
- The central limit theorem for sequences needs equal distributions and stationary covariances, but neither strict
  stationarity nor ergodicity. It uses mixing between the past and the whole future, (2.1) in the book. Rio's Theorem 4.2
  needs only the past and one later variable, (2.30), but assumes strict stationarity and ergodicity. So neither theorem
  contains the other.
- The bounded law of the iterated logarithm does not assume stationarity (Rio's Theorem 6.4 does). It needs only a common
  bound for the tails. The moment inequality holds for every `p > 1` (Rio: `p > 2`).
- As in the book, the strong laws and the inequalities for second moments use the past and one later variable, the bound for
  the sum of the covariances uses pairs of variables, and the Fuk–Nagaev inequality and what follows from it use the past
  and the whole future.
- The coupling is constructed from the joint distribution and transferred to the given variables (`exists_transfer`),
  not through the conditional distribution function at the variable. The transfer lemma holds for all standard Borel
  spaces.
- Constants are often larger than in the book. In the bounded law of the iterated logarithm, the constant is 22 where the
  book has 8.

Not covered: arrays with very unequal variances (Rio, Theorem 4.4); the functional law of the iterated logarithm;
Markov chains (Chapter 9); the optimality of the condition; and kernel estimators.
Absolute regularity, Berbee's coupling, and empirical processes (Chapters 5, 7, and 8) are not in this library.

## Misprints in Rio (2017)

These were checked on the printed page, and concern only the parts that this library uses. None affects a result.

- Lemmas 5.1 (p. 90), 5.2 (p. 90), and 5.4 (p. 98) say that the coupled variable is "independent of X". It should be
  independent of the σ-field `𝒜`, as in the proofs. As printed, the bound fails for a nonconstant `X` that is independent
  of `𝒜`.
- In the proof of Theorem 6.3 (p. 107), two displays for `E₂` have `s_n^(p/2)`, which should be `s_n^p`, as in the first
  display and in the statement.
- Page 5 calls `P(X ≤ x)` and `P(|X| > t)` left-continuous. Both are right-continuous.
- The proof of Corollary 4.1 (p. 68) has `exp(a·Γa/2)`, which lacks a minus sign.

## Examples (`StrongMixingExamples`)

- `FiniteRange`: functions of `m + 1` consecutive independent variables, for example moving averages. The strong law, the
  law of the iterated logarithm, and the moment inequality hold with the classical moment conditions. With `m = 0`, the
  variables are independent.
- `RenewalChain`: a stationary Markov chain that keeps its value with probability `ρ` and otherwise takes a fresh one. The
  dependence has infinite range. The central limit theorem gives the variance `v (1 + ρ) / (1 - ρ)`, for example `3` for a
  two-state chain with `ρ = 1 / 2`.
