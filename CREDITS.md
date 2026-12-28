# Credits

Copyright 2026 Tetsuya Kaji. The source headers identify this copyright and the Apache-2.0 license.

The library builds on [Lean 4](https://github.com/leanprover/lean4) and [Mathlib](https://github.com/leanprover-community/mathlib4). The package manifest pins the Mathlib revision and the other packages that Lake fetches. Mathlib is the only direct package dependency.

A few elementary bounds in `MartingaleLimit` are adapted from [lean-empirical-process](https://github.com/kajitetsuya/lean-empirical-process), by the same author and under the same license.

The principal mathematical references are the following. The module docstrings give result-level attributions, also for results taken from other publications.

- P. Hall and C. C. Heyde, *Martingale Limit Theory and Its Application*, Academic Press (1980).
- E. Häusler and H. Luschgy, *Stable Convergence and Stable Limit Theorems*, Springer (2015).
- J. Davidson, *Stochastic Limit Theory*, second edition, Oxford University Press (2021).
- B. V. Gnedenko and A. N. Kolmogorov, *Limit Distributions for Sums of Independent Random Variables*, revised edition, translated by K. L. Chung, Addison-Wesley (1968).
- J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, second edition, Springer (2003).
- O. Kallenberg, *Foundations of Modern Probability*, third edition, Springer (2021).
- K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge University Press (1999).
- E. Rio, *Asymptotic Theory of Weakly Dependent Random Processes*, Springer (2017).
- R. M. de Jong and J. Davidson, “Consistency of Kernel Estimators of Heteroscedastic and Autocorrelated Covariance Matrices”, *Econometrica* 68 (2000), 407–423.
- F. Merlevède, M. Peligrad, and S. Utev, “Functional CLT for martingale-like nonstationary dependent structures”, *Bernoulli* 25 (2019). It was read in the arXiv version, 1803.11106.
- P. Doukhan, P. Massart, and E. Rio, “The functional central limit theorem for strongly mixing processes”, *Annales de l’Institut Henri Poincaré, Probabilités et Statistiques* 30 (1994), 63–82.
- M. Peligrad and S. Utev, “A new maximal inequality and invariance principle for stationary sequences”, *Annals of Probability* 33 (2005), 798–815.
- S. R. Howard, A. Ramdas, J. McAuliffe, and J. Sekhon, “Time-uniform Chernoff bounds via nonnegative supermartingales”, *Probability Surveys* 17 (2020), 257–317.
