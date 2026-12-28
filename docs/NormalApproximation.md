# Normal approximation (`NormalApproximation`)

Rates and expansions in the central limit theorem on the line. The library uses
`InfinitelyDivisible` and Mathlib.

| File | Main results |
|---|---|
| `Kernel`, `Smoothing` | Esseen's smoothing inequality |
| `ExpBounds`, `BerryEsseen` | Berry–Esseen bound with constant 16 for independent summands that need not be identically distributed, and its i.i.d. version |
| `FormalExp`, `Cumulant`, `EdgeworthCharFun`, `HermiteExpansion`, `Envelope` | Cumulants, Hermite polynomials, the Edgeworth polynomials of every order, and the expansion of the characteristic function |
| `Edgeworth`, `EdgeworthIID` | Edgeworth expansion of the distribution function to order `J` with error `o(n^(-J/2))` under a moment of order `J + 2`: for `J ≥ 2` under Cramér's condition, and for `J = 1` for every nonlattice law |
| `EdgeworthLocal` | Edgeworth expansions of densities and of lattice probabilities |

Not covered: the expansion of the distribution function for lattice laws, which needs a correction for the
jumps; nonuniform bounds; optimal constants; and several dimensions.

## Relation to Gnedenko and Kolmogorov

This library and `InfinitelyDivisible` cover the main general results of B. V. Gnedenko and A. N. Kolmogorov, *Limit
Distributions for Sums of Independent Random Variables* (1968), mostly for random vectors and with
modern proofs. Left out are the introductory measure theory, refinements of constants, the rules for
choosing norming constants in relative stability and in class L (§§28 and 31; the criteria here take
them as given), the analyticity of stable densities (§36), further facts on partial attraction, such
as the number of types that can partially attract a law (§37), the lattice correction in §43, and
the unimodality of all laws of class L in §32, for which the book's route through sums of unimodal
variables is not valid (see Chung's appendix to the translation).

## Errors and gaps in the sources

Found or confirmed while formalizing Gnedenko and Kolmogorov. Section and theorem numbers are those of
the 1968 printing of the translation, unless stated otherwise.

- **§32, original Theorem 3** (sums of independent unimodal variables are unimodal): false. K. L. Chung's
  Appendix II gives counterexamples and the two errors in the proof. The original Theorem 5, that all
  laws of class L are unimodal, was derived from it, so its proof fails too, as does the remark in the
  original §36 that all stable laws are unimodal. The 1968 printing still
  shows Theorem 3, marked as incorrect, and omits the other two claims. The original Theorem 5 is
  nevertheless true (Yamazato, 1978). Here only the symmetric case is proved (`SymmetricUnimodal`).
- **§32, Theorem 1** (Khintchine's description of unimodal laws): the sufficiency part is ambiguous about
  the derivative and fails under one reading, as Appendix II explains. `isUnimodal_iff_exists` states it
  with scale mixtures and avoids derivatives.
- **§27, Theorem 3** (the classical law of large numbers): incorrect as stated, as the translator notes with
  a reference to L. Breiman (Ann. Math. Statist. 28, 1957, 811–814). Condition 3 is not necessary. For
  example, let `X k`, `k ≥ 2`, be independent and equal to `(-1)^k √k` with probability `1 - k⁻²`, and
  otherwise to the value that makes the mean zero. The averages converge to zero in probability, but
  the sums in condition 3 do not converge to zero. Truncated second moments have to be replaced by
  truncated variances, as in `tendsto_prod_charFun_dirac_iff`.
- **§17, Theorem 3** (weak limits of infinitely divisible laws): the translator notes that the proof needs
  more care with the `n`-th root of the characteristic function. The proof here goes through
  convergence of triplets.
- **§40** (Berry–Esseen): the constant 1.88 quoted from Berry rests on a computation with an error,
  according to the translator, who cites P. L. Hsu (1945). `berryEsseen` proves the constant 16.
