# Selected results

The table lists 67 of the main theorems, with their relation to the source. The pages on [MartingaleLimit](MartingaleLimit.md), [LongRunVariance](LongRunVariance.md), [FunctionalLimit](FunctionalLimit.md), [StrongMixing](StrongMixing.md), [InfinitelyDivisible](InfinitelyDivisible.md), and [NormalApproximation](NormalApproximation.md) list all files and say what is not covered. “Generalization” and “Variant” describe the statement, not a claim that the result is new.

## Central limit theorems for martingales

| Result | Source | Lean declaration | Relation to the source |
|---|---|---|---|
| Principle of conditioning, stable form | Jakubowski (1986) | [`MartingaleLimit.tendsto_integral_mul_prod_of_condExp`](../MartingaleLimit/Conditioning.lean#L357) | Generalization: the limit of the products of conditional expectations can be random, and the convergence is stable. |
| Lévy’s continuity theorem for stable convergence | Häusler and Luschgy (2015) | [`MartingaleLimit.stableTendsto_iff_charFun`](../MartingaleLimit/StableLimit.lean#L275) | For a limit kernel on a finite-dimensional inner product space. |
| Stable central limit theorem for vector martingale differences, with a random limit covariance | Hall and Heyde (1980), Theorem 3.2 and Corollary 3.1 | [`MartingaleLimit.stableTendsto_of_condLindebergL1`](../MartingaleLimit/MartingaleCLT.lean#L255) | Variant: no second moments, a conditional `L¹` Lindeberg condition, and convergence relative to the limit σ-field instead of nested filtrations. |
| Central limit theorem with nested filtrations | Hall and Heyde (1980), Theorem 3.2 | [`MartingaleLimit.tendsto_setIntegral_cexp_of_nested`](../MartingaleLimit/HallHeyde.lean#L124) | The theorem in the form of characteristic functions on events. |
| Central limit theorem for rows on different probability spaces | Classical | [`MartingaleLimit.tendstoInDistribution_sum_of_condLindeberg`](../MartingaleLimit/VaryingSpaces.lean#L52) | Constant limit variance. |
| Stable functional central limit theorem in `C([0, 1], E)` with random clocks | Häusler and Luschgy (2015), Theorem 7.1 | [`MartingaleLimit.stableTendsto_of_stopping`](../MartingaleLimit/FunctionalCLT.lean#L1058) | Generalization to vectors and to clocks that are stopping times. The Gaussian limit kernel is an argument of the theorem. |
| Functional central limit theorem with a random variance process and Brownian limit | Häusler and Luschgy (2015), Theorem 7.1 | [`MartingaleLimit.exists_stableTendsto_timeChange_of_nested_condLindeberg`](../MartingaleLimit/FunctionalBrownian.lean#L371) | On `[0, 1]`, for real martingale differences, with nested filtrations and general clocks. |
| Self-normalized functional central limit theorem | Hall and Heyde (1980), Theorem 4.1 | [`MartingaleLimit.stableTendsto_selfNormalizedPath_martingale`](../MartingaleLimit/SelfNormalizedMartingale.lean#L62) | Stable convergence, for any deterministic norming that is eventually positive. |
| Rate of convergence in the martingale central limit theorem | Heyde and Brown (1970); Hall and Heyde (1980), Theorem 3.9 | [`MartingaleLimit.abs_measureReal_sum_le_sub_normalCDF_le`](../MartingaleLimit/MartingaleRate.lean#L768) | The uniform form, for moments of order `2 < p ≤ 4`, with a different proof. |

## Inequalities for martingales

| Result | Source | Lean declaration | Relation to the source |
|---|---|---|---|
| Freedman’s inequality, uniform in time | Freedman (1975) | [`MartingaleLimit.measureReal_exists_ge_le_freedman`](../MartingaleLimit/Exponential.lean#L455) | Increments bounded above only. |
| Self-normalized Gaussian tail bound for every square-integrable martingale | Howard, Ramdas, McAuliffe, and Sekhon (2020) | [`MartingaleLimit.measureReal_exists_ge_le_selfNormalized`](../MartingaleLimit/Exponential.lean#L513) | Uniform in time. |
| Confidence sequence by the method of mixtures | Howard, Ramdas, McAuliffe, and Sekhon (2020) | [`MartingaleLimit.measureReal_exists_sqrt_le_abs_selfNormalized`](../MartingaleLimit/ConfidenceSequence.lean#L179) | For every square-integrable martingale. |
| Burkholder–Rosenthal inequality | Hall and Heyde (1980), Theorem 2.12, for the upper bound with `p ≥ 2` | [`MartingaleLimit.lintegral_iSup_rpow_le_burkholder`](../MartingaleLimit/Rosenthal.lean#L393) | Generalization to every real `p > 0`, on an infinite horizon. |
| Von Bahr–Esseen inequality | Davidson (2021), Theorem 16.23 | [`MartingaleLimit.integral_abs_sum_rpow_le`](../MartingaleLimit/VonBahrEsseen.lean#L271) | The theorem for `0 < p ≤ 2`. |

## Laws of large numbers and of the iterated logarithm

| Result | Source | Lean declaration | Relation to the source |
|---|---|---|---|
| Strong law with random norming | Hall and Heyde (1980), Theorem 2.18, (2.17) | [`MartingaleLimit.ae_tendsto_div_of_bddAbove_compensator_rpow`](../MartingaleLimit/StrongLaw.lean#L273) | The normalized increments are assumed to have integrable `p`-th powers; see the [notes](MartingaleLimit.md#errors-found-in-hall-and-heyde-1980). |
| Strong law for martingales in `Lᵖ`, `p ≥ 2` | Chow (1967) | [`MartingaleLimit.ae_tendsto_div_of_summable_rpow`](../MartingaleLimit/StrongLaw.lean#L469) | The theorem for the norming `n`. |
| Birkhoff’s ergodic theorem, without ergodicity | Davidson (2021), Theorem 14.4 | [`MartingaleLimit.ae_tendsto_birkhoffAverage_condExp`](../MartingaleLimit/Ergodic/Birkhoff.lean#L193) | For a measure-preserving map of a finite measure space. |
| Law of the iterated logarithm for martingales | Stout (1970) | [`MartingaleLimit.ae_limsup_iteratedLog_eq_one`](../MartingaleLimit/IteratedLogLower.lean#L1157) | On the event where Stout’s condition holds. |
| Upper bound of the law of the iterated logarithm for every square-integrable martingale | Exponential bounds as in Howard, Ramdas, McAuliffe, and Sekhon (2020) | [`MartingaleLimit.ae_eventually_abs_le_iteratedLog_selfNormalized`](../MartingaleLimit/IteratedLog.lean#L262) | The clock is a third of the sum of squares plus two thirds of the sum of conditional variances. |
| Functional law of the iterated logarithm for martingales | Strassen (1964) and Stout (1970) | [`MartingaleLimit.ae_functional_iteratedLog`](../MartingaleLimit/FunctionalLIL.lean#L259) | Under Stout’s condition with a random predictable bound, proved without a Skorokhod embedding. |
| Strassen’s functional law of the iterated logarithm | Strassen (1964) | [`MartingaleLimit.ae_functional_iteratedLog_of_iid`](../MartingaleLimit/StrassenLIL.lean#L699) | Independent and identically distributed variables with finite variance. |

## Stationary sequences

| Result | Source | Lean declaration | Relation to the source |
|---|---|---|---|
| Martingale approximation under the Maxwell–Woodroofe condition | Maxwell and Woodroofe (2000); Peligrad and Utev (2005) | [`MartingaleLimit.exists_isMartingaleApprox`](../MartingaleLimit/StationaryApprox.lean#L564) | Uniform over the partial sums. |
| Stable functional central limit theorem without ergodicity | Peligrad and Utev (2005), Theorem 1.1 | [`MartingaleLimit.exists_stableTendsto_of_maxwellWoodroofe`](../MartingaleLimit/StationaryVariance.lean#L353) | Stable convergence relative to the full σ-field, with the random variance identified. |
| The same theorem for functions of the past of a stationary process | Peligrad and Utev (2005), Theorem 1.1 | [`MartingaleLimit.exists_stableTendsto_of_stationary`](../MartingaleLimit/StationaryProcess.lean#L181) | On any probability space. |

## Long-run variance estimation

| Result | Source | Lean declaration | Relation to the source |
|---|---|---|---|
| Consistency of every admissible weighting scheme from laws of large numbers at fixed lags | de Jong and Davidson (2000) | [`LongRunVariance.ShortRange.tendstoInProb_sub_of_lag`](../LongRunVariance/Consistency.lean#L220) | Generalization: dependence enters only through `ShortRange` and the fixed lags, and the limit can be random. |
| Consistency of kernel (HAC) estimators under near-epoch dependence | de Jong and Davidson (2000), Theorem 2.1 | [`LongRunVariance.IsLagKernel.tendstoInProb_nearEpoch`](../LongRunVariance/KernelClass.lean#L408) | The whole kernel class of the paper, under strong mixing and not φ-mixing, with estimated scores. The proof avoids a [gap](LongRunVariance.md#a-gap-in-de-jong-and-davidson-2000) in the paper. |
| The same with a data-dependent bandwidth | de Jong and Davidson (2000), Theorem 2.3 | [`LongRunVariance.IsRegularLagWindow.tendstoInProb_nearEpoch`](../LongRunVariance/NearEpoch.lean#L624) | Different conditions on the kernel; see the [notes](LongRunVariance.md). |
| Consistency under Hannan’s condition, without ergodicity | de Jong and Davidson (2000), for the estimator | [`LongRunVariance.exists_longRunVariance_of_hannan`](../LongRunVariance/Stationary.lean#L618) | The long-run variance is random in general. |
| Feasible Wald statistics | Standard | [`LongRunVariance.ShortRange.tendstoInProb_wald_kernel`](../LongRunVariance/Studentize.lean#L251) | The feasible statistic is close to the infeasible one. |

## Functional limit theorems under dependence

| Result | Source | Lean declaration | Relation to the source |
|---|---|---|---|
| Stable functional central limit theorem for arrays with martingale approximations | Merlevède, Peligrad, and Utev (2019) | [`FunctionalLimit.IsMartingaleApproxArray.stableTendsto`](../FunctionalLimit/MartingaleApprox.lean#L745) | Variant: vectors, random variance processes, and a condition on Bartlett estimators. |
| Functional central limit theorem under near-epoch dependence | Davidson (2021), Theorem 31.5 | [`FunctionalLimit.tendstoInDistribution_of_nearEpoch`](../FunctionalLimit/NearEpoch.lean#L173) | Under strong mixing, with weaker conditions on the constants. |
| Functional central limit theorem under a nonstationary Maxwell–Woodroofe condition | Merlevède, Peligrad, and Utev (2019), Theorem 3.1 | [`FunctionalLimit.IsMaxwellWoodroofe.stableTendsto`](../FunctionalLimit/MaxwellWoodroofe.lean#L644) | Variant: neither theorem contains the other; see the [notes](FunctionalLimit.md). |
| Functional central limit theorem for ρ-mixing arrays | Merlevède, Peligrad, and Utev (2019), Theorem 4.1 | [`FunctionalLimit.IsRhoMixingArray.tendstoInDistribution_timeChange`](../FunctionalLimit/RhoMixingFCLT.lean#L606) | The second moments have to be of the same order; see the [notes](FunctionalLimit.md). |
| Functional central limit theorem under Hannan’s condition | Classical | [`FunctionalLimit.exists_stableTendsto_of_hannan`](../FunctionalLimit/Stationary.lean#L210) | Stable convergence, without ergodicity or adaptedness. |
| Studentized functional central limit theorem | Consequence of the two libraries | [`LongRunVariance.ShortRange.tendstoInDistribution_studentized`](../FunctionalLimit/Studentized.lean#L183) | Any admissible weighting scheme, such as a kernel estimator with bandwidth `o(n)`. |

## Strong mixing

| Result | Source | Lean declaration | Relation to the source |
|---|---|---|---|
| Rio’s covariance inequality | Rio (2017), Theorem 1.1(a) | [`StrongMixing.TailMixingLE.ofReal_abs_covariance_le`](../StrongMixing/Covariance.lean#L317) | Mixing is needed only between the level sets of the two variables. |
| Central limit theorem of Doukhan, Massart, and Rio | Doukhan, Massart, and Rio (1994) | [`StrongMixing.tendstoInDistribution_sum_of_covarianceStationary`](../StrongMixing/Sequence.lean#L283) | Equal distributions and stationary covariances replace strict stationarity. |
| Functional central limit theorem of Doukhan, Massart, and Rio | Doukhan, Massart, and Rio (1994) | [`StrongMixing.tendstoInDistribution_of_covarianceStationary`](../StrongMixing/Sequence.lean#L298) | As above. |
| Central limit theorem for random vectors | Rio (2017), Corollary 4.1 | [`StrongMixing.tendstoInDistribution_sum_multivariateGaussian`](../StrongMixing/Vector.lean#L280) | As above, with the covariance matrix as a series. |
| Functional central limit theorem for strongly mixing arrays | Rio (2017), Chapter 4 | [`StrongMixing.IsStrongMixingArray.tendstoInDistribution_timeChange`](../StrongMixing/ArrayFCLT.lean#L286) | Variant: the functional form, for arrays whose variances are of the same order. |
| Maximal inequality for second moments | Rio (2017), Theorem 3.1(b) | [`StrongMixing.lintegral_iSup_sum_sq_le_of_mixing`](../StrongMixing/Series.lean#L120) | A larger constant. |
| Strong law of large numbers with rates | Rio (1995) | [`StrongMixing.tendsto_sum_div_rpow_of_mixing`](../StrongMixing/StrongLaw.lean#L587) | No stationarity. |
| Coupling with a variable independent of the past | Rio (1995) for bounded variables; Peligrad (2002) | [`StrongMixing.exists_coupling_of_levelMixing`](../StrongMixing/Coupling.lean#L304) | For integrable variables, with a different construction; see the [notes](StrongMixing.md). |
| Fuk–Nagaev inequality | Rio (2017), Theorem 6.2 | [`StrongMixing.measure_exists_le_abs_sum_le_fukNagaev`](../StrongMixing/FukNagaev.lean#L437) | Different constants. |
| Rosenthal-type moment inequality | Rio (2017), Theorem 6.3 | [`StrongMixing.lintegral_iSup_rpow_le_of_mixing`](../StrongMixing/Moments.lean#L367) | For every `p > 1` instead of `p > 2`. |
| Moments of partial sums at the boundary mixing rate | Rio (2017), Corollary 6.1 and Remark 6.3 | [`StrongMixing.exists_forall_lintegral_iSup_rpow_le_of_rate`](../StrongMixing/TruncatedLength.lean#L258) | For the maximum of the partial sums. |
| Bounded law of the iterated logarithm | Rio (2017), Theorem 6.4 | [`StrongMixing.ae_eventually_abs_sum_le_of_mixing`](../StrongMixing/BoundedLIL.lean#L121) | No stationarity, and the constant 22 instead of 8. |

## Infinitely divisible and stable laws

| Result | Source | Lean declaration | Relation to the source |
|---|---|---|---|
| Lévy–Khintchine representation: a law is infinitely divisible if and only if it has a Lévy triplet | Gnedenko and Kolmogorov (1968), §18 | [`InfinitelyDivisible.isInfinitelyDivisible_iff`](../InfinitelyDivisible/LimitTheorem.lean#L172) | On finite-dimensional inner product spaces. |
| Weak convergence of infinitely divisible laws is convergence of their triplets | Gnedenko and Kolmogorov (1968) | [`InfinitelyDivisible.HasLevyTriplet.tendsto_iff`](../InfinitelyDivisible/Triplet.lean#L109) | On finite-dimensional inner product spaces, with a continuous truncation. |
| General limit theorem for null arrays of independent random vectors | Gnedenko and Kolmogorov (1968), §25, and Kallenberg (2021), Theorem 7.14 | [`InfinitelyDivisible.tendstoInDistribution_sum_iff`](../InfinitelyDivisible/LimitTheorem.lean#L80) | Generalization of the theorem on the line: random vectors, no moments, and rows on different probability spaces. |
| Stable laws and their triplets | Gnedenko and Kolmogorov (1968) | [`InfinitelyDivisible.isStable_iff`](../InfinitelyDivisible/Stable.lean#L488) | On finite-dimensional inner product spaces. |
| Characteristic functions of stable laws, including index one | Gnedenko and Kolmogorov (1968) | [`InfinitelyDivisible.isStable_iff_charFun`](../InfinitelyDivisible/StableCharFun.lean#L242) | In terms of the spectral measure, for random vectors. |
| Self-decomposable laws are the limits of normalized sums of independent variables | Gnedenko and Kolmogorov (1968), §29, Theorem 1 | [`InfinitelyDivisible.isSelfDecomposable_iff_exists_sum`](../InfinitelyDivisible/NormalizedSums.lean#L235) | For random vectors. |
| Domains of partial attraction | Gnedenko and Kolmogorov (1968), §37 | [`InfinitelyDivisible.isInfinitelyDivisible_iff_exists_partiallyAttractedTo`](../InfinitelyDivisible/PartialAttraction.lean#L422) | For random vectors. `exists_universal` in the same file is Doeblin’s universal law. |
| Symmetric self-decomposable laws are unimodal | Gnedenko and Kolmogorov (1968), §32 | [`InfinitelyDivisible.IsSelfDecomposable.isUnimodal_of_symm`](../InfinitelyDivisible/SymmetricUnimodal.lean#L512) | The symmetric case only. The book’s route to the general case is not valid; see [errors and gaps](NormalApproximation.md#errors-and-gaps-in-the-sources). |

## Domains of attraction and local limit theorems

| Result | Source | Lean declaration | Relation to the source |
|---|---|---|---|
| Domains of attraction of stable laws with index below two | Gnedenko and Kolmogorov (1968) | [`InfinitelyDivisible.inDomainOfAttraction_iff_spectral`](../InfinitelyDivisible/Spectral.lean#L396) | For random vectors, in terms of the radial tail and the spectral measure. |
| Domain of attraction of the Gaussian laws, with infinite variance allowed | Gnedenko and Kolmogorov (1968) | [`InfinitelyDivisible.inDomainOfAttraction_gaussian_iff`](../InfinitelyDivisible/NormalAttraction.lean#L543) | For random vectors. `NormalReal` has the criterion on the line. |
| Stable central limit theorem for heavy tails | Gnedenko and Kolmogorov (1968) | [`InfinitelyDivisible.stable_clt_of_clippedMean`](../InfinitelyDivisible/StableCLT.lean#L622) | For random vectors and every index in (0, 2), including one, with explicit norming and centering. |
| Lindeberg–Feller theorem | Gnedenko and Kolmogorov (1968), §21 | [`InfinitelyDivisible.lindeberg_feller`](../InfinitelyDivisible/SpecialLimits.lean#L299) | For random vectors. |
| Kolmogorov–Feller weak law of large numbers | Gnedenko and Kolmogorov (1968), §§26 to 28 | [`InfinitelyDivisible.weak_law_iff`](../InfinitelyDivisible/WeakLaw.lean#L232) | For random vectors. |
| Local limit theorem for densities | Gnedenko and Kolmogorov (1968), §§46 and 50 | [`InfinitelyDivisible.AttractedTo.localLimit_iff`](../InfinitelyDivisible/LocalLimit.lean#L430) | For random vectors and every stable limit that is not concentrated on a hyperplane. |
| Local limit theorem for lattice laws | Gnedenko and Kolmogorov (1968), §§49 and 50 | [`InfinitelyDivisible.AttractedTo.latticeLocalLimit_iff`](../InfinitelyDivisible/Lattice.lean#L456) | For random vectors, with the minimality of the lattice necessary and sufficient. |
| Convergence in total variation | Prokhorov, for normal limits | [`InfinitelyDivisible.AttractedTo.tendsto_tvDist_iff`](../InfinitelyDivisible/TotalVariation.lean#L447) | For random vectors and every stable limit that is not concentrated on a hyperplane. |

## Rates and expansions in the central limit theorem

| Result | Source | Lean declaration | Relation to the source |
|---|---|---|---|
| Berry–Esseen theorem | Gnedenko and Kolmogorov (1968), §40 | [`NormalApproximation.berryEsseen`](../NormalApproximation/BerryEsseen.lean#L471) | For independent summands that need not be identically distributed, with constant 16, which is not optimal. |
| Edgeworth expansion of distribution functions | Gnedenko and Kolmogorov (1968), §§41, 42, and 45 | [`NormalApproximation.edgeworth_iid`](../NormalApproximation/EdgeworthIID.lean#L192) | To order `J` under a finite moment of order `J + 2` and a condition that Cramér’s condition implies. `edgeworth_one` is the first order, for every nonlattice law. |
| Edgeworth expansion of densities | Gnedenko and Kolmogorov (1968), §47 | [`NormalApproximation.edgeworth_density_of_bounded`](../NormalApproximation/EdgeworthLocal.lean#L186) | If some convolution power of the law has a bounded density. |
| Edgeworth expansion of lattice probabilities | Gnedenko and Kolmogorov (1968), §51 | [`NormalApproximation.edgeworth_lattice`](../NormalApproximation/EdgeworthLocal.lean#L202) | Uniform over the points of the lattice. |
