# Martingale limit theory (`MartingaleLimit`)

The starting point is Hall and Heyde (1980), *Martingale Limit Theory and Its Application*. The aim is
the general results that other work needs, in forms that reflect later developments, and not a
formalization of the whole book. The library depends on Mathlib only.

| File | Main results |
|---|---|
| `InMeasure`, `WeakSigma` | Convergence in measure along filters; the limit σ-field `limitSigmaAlgebra` of an array of filtrations |
| `Conditioning` | Stable principle of conditioning: if the products of conditional expectations converge to a random nonzero limit, the products converge stably (extends Jakubowski (1986)) |
| `StableLimit` | Stable convergence to a Markov kernel, Lévy's continuity theorem, continuous mapping, and stable Slutsky |
| `RandomNorming` | Studentization, and passage to the full σ-field |
| `Domination` | Lenglart-type inequalities between adapted sums and their compensators, uniformly over partial sums (the first part of Hall and Heyde, Theorem 2.23) |
| `ScalarCLT` | Characteristic functions under the conditional Lindeberg condition |
| `AdaptedCLT` | Stable CLT for adapted arrays in finite dimensions, with no moment or martingale assumption |
| `MartingaleCLT` | Stable CLT for integrable martingale differences under a conditional `L¹` Lindeberg condition or `E max ‖X‖ → 0`, with random limit covariance |
| `HallHeyde` | Hall and Heyde, Theorem 3.2 and Corollary 3.1, and self-normalized martingales |
| `Exponential` | Ville's inequality, sub-`ψ` processes, Freedman's inequality, and a self-normalized Gaussian tail bound for every square-integrable martingale, all uniform in time |
| `ConfidenceSequence` | Confidence sequences by the method of mixtures |
| `Rosenthal` | Burkholder–Rosenthal moment inequality for every real `p > 0`, on finite and infinite horizons, with an explicit constant |
| `IteratedLog` | Law of the iterated logarithm, upper bound: sub-`ψ` processes, every square-integrable martingale (with `V = ([S] + 2⟨S⟩) / 3`), and increments bounded by a known quantity that is small relative to `⟨S⟩` |
| `IteratedLogLower` | Lower bound, and `limsup S n / √(2 V n log log V n) = 1` under Stout's condition and for bounded increments |
| `FunctionalLIL` | Functional law of the iterated logarithm (Strassen's form) under Stout's condition with a random predictable bound: the rescaled paths are relatively compact in `C([0, 1])` and their limit points form Strassen's ball, so the limsup of every continuous functional is its maximum over the ball |
| `StrassenLIL` | The functional law without a bound on the increments, by truncation and with a general norming sequence, also under a condition on the conditional tails (the setting of Stout (1970), Theorem 3); Strassen's theorem for i.i.d. variables with finite variance; the Hartman–Wintner law |
| `LILStability` | The rescaled paths change negligibly under small perturbations of the partial sums and of the clock |
| `StrassenBall`, `LILPath`, `WindowSums` | The parts of that proof: the ball and its description by duality, the deterministic reduction to weighted sums over windows of the variance clock, and the exponential bounds for these sums |
| `StrongLaw` | Strong laws for adapted sequences with random norming and no moment assumption, through a conditional three-series theorem; for martingales with random norming under summable conditional `p`-th moments, `1 ≤ p ≤ 2` (part of Hall and Heyde, Theorem 2.18); and `S n / n → 0` for martingales under `∑ E|X j|^p / j^(1 + p/2) < ∞`, `p ≥ 2` |
| `FunctionalStable` | Stable convergence in metric spaces: Lipschitz test functions, an approximation theorem, and, in `C(T, E)` for a compact metric space `T`, equivalence with finite-dimensional convergence plus asymptotic equicontinuity |
| `FunctionalCLT` | Stable functional central limit theorem in `C([0, 1], E)` for integrable vector martingale differences, with a random continuous variance process and random clocks: the clocks are stopping times, and the theorem applies to every continuous process that is uniformly close to the partial sums |
| `FunctionalBrownian` | For real martingales, the limit is `W ∘ C` with `W` a Brownian motion independent of the variance process `C`; versions with conditional variances and the conditional Lindeberg condition (Häusler and Luschgy, Theorem 7.1), with `C` regular only up to null sets, and for nested filtrations |
| `StableSlutsky` | Joint stable convergence of `X n` and of random parameters `V n → V` in metric spaces, for example in `C([0, 1], E)` |
| `SelfNormalized`, `ClockPath` | Self-normalized functional central limit theorems: the points `(A i / A K, S i / √(A K))` give a Brownian motion on `[0, 1]`, for the clock `A` of the sums of squares, of the conditional variances, or a general one (Hall and Heyde, Theorem 4.1) |
| `ClockCloseness`, `SelfNormalizedMartingale` | Changing the clock and the norming of a path changes it by a uniform error that tends to zero in probability; for one martingale, Theorems 4.1 and 4.2 of Hall and Heyde (nothing is assumed about the variances of the partial sums), and Theorem 4.4 when the normalized conditional variance has a positive limit |
| `VaryingSpaces` | The central limit theorem under the conditional Lindeberg condition with constant variance, for rows on different probability spaces |
| `MartingaleRate` | Rate of convergence in the martingale CLT (Heyde and Brown (1970); the uniform form of Hall and Heyde, Theorem 3.9): for `2 < p ≤ 4`, the Kolmogorov distance to the normal law is at most `C_p (∑ E\|X j\|^p + E\|V - 1\|^(p/2))^(1/(p+1))`, where `V` is the sum of the conditional variances or of the squares |
| `NormalTaylor`, `RateMoments`, `VonBahrEsseen` | The parts of that proof: an expansion of the normal distribution function, moment bounds for a mixed clock, and the von Bahr–Esseen inequality |
| `Ergodic/` | Birkhoff's pointwise ergodic theorem without ergodicity, with the conditional expectation on the invariant σ-field as limit |
| `Stationary` | A dyadic maximal inequality for stationary sequences (Peligrad and Utev (2005)) |
| `StationaryApprox` | Martingale approximation of stationary sequences, uniformly over the partial sums, under the condition of Maxwell and Woodroofe (2000), and simple sufficient conditions for it |
| `StationaryCLT`, `StationaryVariance` | Stable functional central limit theorem for stationary sequences under that condition, without ergodicity: the limit is `t ↦ W (t Q)`, where `Q` is the `L¹` limit of `E[S n ^ 2 \| I] / n` for the invariant σ-field `I`; the ergodic case; transfer principles for every sequence with a martingale approximation in probability, along the path or at a fixed time (Gordin's setting) |
| `StationaryProcess` | The same theorem for a function of the past of a stationary process indexed by `ℤ`, on any probability space |

What differs from the book:

- Nested filtrations are not assumed. Convergence is stable relative to `limitSigmaAlgebra`, as in Häusler and
  Luschgy (2015), and nesting gives the full σ-field.
- The central limit theorems need no second moments, allow vectors, and index arrays by any countably
  generated filter.
- The exponential inequalities hold at all times simultaneously, following Howard, Ramdas, McAuliffe,
  and Sekhon (2020).
- The Burkholder–Rosenthal inequality is proved by a good-`λ` argument that needs only stopping and
  Chebyshev's inequality, so it covers `p < 2` as well.
- The lower half of the law of the iterated logarithm uses one submartingale with bounded increments
  in place of conditional probability estimates in blocks.
- The functional law of the iterated logarithm is proved without embedding the martingale in a
  Brownian motion: exponential inequalities for weighted sums and duality in the Cameron–Martin space
  replace the embedding.
- The rate of convergence is also proved without an embedding, by Lindeberg's replacement argument along
  a stopped random clock that removes the third-order term.

Not covered yet: Hall and Heyde's conditions for the functional law of the iterated logarithm in the
exact form of Theorem 4.7 and Corollary 4.2 (`StrassenLIL` has related truncation conditions); their
Theorem 4.3, and Theorem 4.4 under tightness alone; in their Theorem 5.1 (Gordin), the step from
the assumption to a martingale difference plus a coboundary (the limit theorem after that step is
there); their Theorems 5.2 to 5.4, and in Theorem 5.5 functions that are not adapted and the law of the
iterated logarithm; the rate of convergence for `p > 4` (Haeusler (1988)) and the nonuniform form of
Theorem 3.9; and functional limits in Skorokhod space (lean-empirical-process has them for deterministic variance).

## Errors found in Hall and Heyde (1980)

These were found while formalizing. No theorem of the book that was formalized here turned out to be false.

- Theorem 2.18, proof (p. 36): the sums of `U_i⁻¹ X_i` are said to be a martingale, but `U_i⁻¹ X_i` need not be
  integrable, since `U_1` can be close to zero. The theorem is true: restrict to the events `{U_1 ≥ 1 / m}`, which
  are known at time zero. `StrongLaw` assumes that `|X_i / U_i|^p` is integrable.
- Theorem 3.2, proof (p. 62): the truncation level should satisfy `P(η² > C) < ε`, not `> ε`. Page 63 uses
  `< ε`.
- Theorem 5.5, proof (p. 141): in the first of the two limits after (5.27), the sum should start at `l = m`, not
  at `l = 0`.

## Credits

A few elementary bounds are adapted from lean-empirical-process (same author and license).
