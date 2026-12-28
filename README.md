# StochasticLimit

Limit theorems for martingales, dependent data, and sums of independent variables in Lean 4, built on [Mathlib](https://github.com/leanprover-community/mathlib4).
The package has six libraries.

| Library | Contents | Starting point |
| --- | --- | --- |
| [`MartingaleLimit`](docs/MartingaleLimit.md) | Stable and functional central limit theorems for martingales, rates of convergence, exponential and moment inequalities, strong laws, laws of the iterated logarithm, the ergodic theorem, and stationary sequences | Hall and Heyde (1980) |
| [`LongRunVariance`](docs/LongRunVariance.md) | Consistency of kernel (HAC) estimators of long-run variances, with estimated scores and data-dependent bandwidths | de Jong and Davidson (2000) |
| [`FunctionalLimit`](docs/FunctionalLimit.md) | Functional central limit theorems under near-epoch dependence, ρ-mixing, and Maxwell–Woodroofe conditions, and their studentized forms | Merlevède, Peligrad, and Utev (2019), and Davidson (2021) |
| [`StrongMixing`](docs/StrongMixing.md) | Covariance, maximal, and moment inequalities, coupling, strong laws, and central limit theorems under strong mixing | Rio (2017) |
| [`InfinitelyDivisible`](docs/InfinitelyDivisible.md) | Infinitely divisible and stable laws, limits of null arrays, domains of attraction, the stable central limit theorem for heavy tails, and local limit theorems, for random vectors | Gnedenko and Kolmogorov (1968) |
| [`NormalApproximation`](docs/NormalApproximation.md) | Berry–Esseen bounds and Edgeworth expansions of every order, for real variables | Gnedenko and Kolmogorov (1968) |

`LongRunVariance` uses `MartingaleLimit`, `FunctionalLimit` uses both, and `StrongMixing` uses all three.
`InfinitelyDivisible` stands on its own, and `NormalApproximation` uses it.
The aim is general results for later use, in forms that reflect later developments, and not a formalization of these sources.

## Find a result

The [result map](docs/Results.md) links 67 selected theorems to their Lean sources, with their relation to the published statements. The same selection is available in [declarations.json](declarations.json).
The page of each library, linked in the table above, lists all its files, explains how the statements differ from the sources, and says what is not covered.

Four of these pages record errors in the sources, found or confirmed while formalizing.

- [Hall and Heyde (1980)](docs/MartingaleLimit.md#errors-found-in-hall-and-heyde-1980): a gap in the proof of Theorem 2.18, and two misprints.
- [de Jong and Davidson (2000)](docs/LongRunVariance.md#a-gap-in-de-jong-and-davidson-2000): a gap in the proof of consistency for general kernels, with a counterexample to the step in Lean. The conclusion holds.
- [Rio (2017)](docs/StrongMixing.md#misprints-in-rio-2017): misprints.
- [Gnedenko and Kolmogorov (1968)](docs/NormalApproximation.md#errors-and-gaps-in-the-sources): two incorrect theorems, both already noted in the translation, and three smaller points. Corrected versions are proved here, for sums of unimodal variables only in the symmetric case.

## Worked examples

| Result | Example |
| --- | --- |
| Consistency of the Newey–West estimator for a first-order autoregression, with sample demeaning and a random bandwidth factor | [`Autoregression.lean`](LongRunVarianceExamples/Autoregression.lean) |
| A kernel for which a step in the published proof of consistency fails | [`KernelGap.lean`](LongRunVarianceExamples/KernelGap.lean) |
| Functional central limit theorems for a moving average and for an autoregression | [`MovingAverage.lean`](FunctionalLimitExamples/MovingAverage.lean), [`Autoregression.lean`](FunctionalLimitExamples/Autoregression.lean) |
| Theorem 31.5 of Davidson (2021) under strong mixing | [`NearEpochSequence.lean`](FunctionalLimitExamples/NearEpochSequence.lean) |
| Martingale differences whose partial sums have the variances of a Brownian motion but do not converge to one | [`VarianceMixture.lean`](FunctionalLimitExamples/VarianceMixture.lean) |
| Limit theorems for functions of finitely many consecutive independent variables | [`FiniteRange.lean`](StrongMixingExamples/FiniteRange.lean) |
| Limit theorems for a stationary Markov chain, with the limit variance computed | [`RenewalChain.lean`](StrongMixingExamples/RenewalChain.lean) |

## Build and verify

Install [Lean through elan](https://github.com/leanprover/elan), then build a fresh clone as follows.

```sh
git clone https://github.com/kajitetsuya/lean-stochastic-limit.git
cd lean-stochastic-limit
lake exe cache get
lake build
lake build LongRunVarianceExamples FunctionalLimitExamples StrongMixingExamples
lake env lean --run scripts/AxiomAudit.lean MartingaleLimit LongRunVariance LongRunVarianceExamples \
  FunctionalLimit FunctionalLimitExamples StrongMixing StrongMixingExamples InfinitelyDivisible NormalApproximation
```

`lake exe cache get` downloads compiled Mathlib files in a fresh clone.
Building the libraries from source takes a few minutes on a machine with four cores.
The last command visits every declaration of the libraries and of the examples, private and generated ones included, and fails unless the axioms they depend on are among `propext`, `Classical.choice`, and `Quot.sound`.

The [GitHub Actions workflow](.github/workflows/build.yml) runs these checks on pull requests to `main` and can also be started manually.

The toolchain is Lean `4.37.1`, and Mathlib is pinned to commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` in `lake-manifest.json`.
A project that depends on this package must use the same Mathlib commit.
To use the tagged release, add the following to your project’s `lakefile.toml` once the tag is available.

```toml
[[require]]
name = "StochasticLimit"
git = "https://github.com/kajitetsuya/lean-stochastic-limit.git"
rev = "v0.1.0"
```

Import the libraries that you need.

```lean
import FunctionalLimit
import MartingaleLimit
import StrongMixing
import NormalApproximation

#check @MartingaleLimit.stableTendsto_of_condLindebergL1
#check @MartingaleLimit.ae_functional_iteratedLog_of_iid
#check @LongRunVariance.IsRegularLagWindow.tendstoInProb_nearEpoch
#check @FunctionalLimit.tendstoInDistribution_of_nearEpoch
#check @StrongMixing.tendstoInDistribution_of_covarianceStationary
#check @InfinitelyDivisible.inDomainOfAttraction_iff_spectral
#check @NormalApproximation.berryEsseen
```

## How the library was produced

I directed the formalization, selected the results, and set the proof standard.
AI coding agents from Anthropic wrote the Lean code.
The development process included separate agent reviews comparing formal statements with their sources.
The release audit checks the axioms used by the libraries and their examples, including private and generated declarations.

Lean checks proofs against their formal statements.
The accuracy of the translation from each mathematical source is a separate judgment.
The result map and the accompanying notes document the scope of the formalizations and their departures from the published statements.

## Citation and license

Citation metadata is in [CITATION.cff](CITATION.cff).
The license for version `0.1.0` is [Apache-2.0](LICENSE); see also [CREDITS.md](CREDITS.md).
