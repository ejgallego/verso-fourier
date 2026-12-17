import VersoManual
import VersoBlueprint
import Mathlib.Analysis.Fourier.AddCircle

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Fourier analysis in Mathlib" =>
%%%
tag := "mathlib"
%%%

Fourier analysis on the circle $`\mathbb{T} = \mathbb{R} / T\mathbb{Z}` is already in
Mathlib (`Mathlib.Analysis.Fourier.AddCircle`). Each node below is realized by an
existing Mathlib declaration, so this chapter is complete from the start: it is the
library the goals in the next chapters build on.

:::group "mathlib_fourier"
Mathlib Fourier Theory
:::

:::definition "mathlib:fourier_coeff" (parent := "mathlib_fourier") (lean := "AddCircle.fourierCoeff")
For a period $`T > 0`, an integer frequency $`n \in \mathbb{Z}`, a complex Banach
space $`E`, and a function $`f : \mathbb{R}/T\mathbb{Z} \to E`, the $`n`-th
_Fourier coefficient_ of $`f` is the Bochner integral
$$`\hat{f}(n) = \int_{\mathbb{R}/T\mathbb{Z}} e^{-2\pi i n t / T} \cdot f(t)\, d\mu(t),`
where $`\mu` is the normalized Haar measure on the additive circle `AddCircle T`.
:::

:::lemma_ "mathlib:fourier_orthonormal" (parent := "mathlib_fourier") (lean := "AddCircle.orthonormal_fourier")
The trigonometric characters $`e_n(t) = e^{2\pi i n t / T}` ($`n \in \mathbb{Z}`) form an
orthonormal family in $`L^2(\mathbb{R}/T\mathbb{Z}, \mathbb{C})` with respect to the normalized
Haar measure.
:::

:::proof "mathlib:fourier_orthonormal"
Verified in Mathlib as `AddCircle.orthonormal_fourier`.
:::

:::lemma_ "mathlib:fourier_dense_l2" (parent := "mathlib_fourier") (lean := "AddCircle.span_fourierLp_closure_eq_top")
The complex linear span of the trigonometric characters $`\{e_n : n \in \mathbb{Z}\}` is
dense in $`L^2(\mathbb{R}/T\mathbb{Z}, \mathbb{C})`.
:::

:::proof "mathlib:fourier_dense_l2"
Follows from Stone–Weierstrass density in $`C(\mathbb{R}/T\mathbb{Z}, \mathbb{C})`
(`AddCircle.span_fourier_closure_eq_top`) and density of continuous functions in $`L^2`;
verified in Mathlib as `AddCircle.span_fourierLp_closure_eq_top`.
:::

:::definition "mathlib:fourier_hilbert_basis" (parent := "mathlib_fourier") (lean := "AddCircle.fourierBasis")
Combining {uses "mathlib:fourier_orthonormal"}[] and {uses "mathlib:fourier_dense_l2"}[]
constructs the `HilbertBasis` `AddCircle.fourierBasis` indexed by $`\mathbb{Z}`, yielding
an isometric isomorphism $`L^2(\mathbb{R}/T\mathbb{Z}, \mathbb{C}) \simeq \ell^2(\mathbb{Z}, \mathbb{C})`.
:::

:::theorem "mathlib:fourier_series_l2" (parent := "mathlib_fourier") (lean := "AddCircle.hasSum_fourier_series_L2")
For every square-integrable function $`f \in L^2(\mathbb{R}/T\mathbb{Z}, \mathbb{C})`, its
Fourier series formed from the coefficients {uses "mathlib:fourier_coeff"}[] converges
unconditionally to $`f` in $`L^2`:
$$`f = \sum_{n \in \mathbb{Z}} \hat{f}(n)\, e_n \quad \text{in } L^2(\mathbb{R}/T\mathbb{Z}, \mathbb{C}).`
:::

:::proof "mathlib:fourier_series_l2"
Immediate from the Hilbert basis expansion {uses "mathlib:fourier_hilbert_basis"}[] once
each basis coordinate is identified with `AddCircle.fourierCoeff` (`AddCircle.fourierBasis_repr`).
Verified in Mathlib as `AddCircle.hasSum_fourier_series_L2`.
:::

:::theorem "mathlib:parseval_identity" (parent := "mathlib_fourier") (lean := "AddCircle.tsum_sq_fourierCoeff, AddCircle.hasSum_sq_fourierCoeff, AddCircle.hasSum_sq_fourierCoeffOn")
*Parseval's identity.* For every $`f \in L^2(\mathbb{R}/T\mathbb{Z}, \mathbb{C})`, the
$`\ell^2`-energy of the Fourier coefficients {uses "mathlib:fourier_coeff"}[] equals the
$`L^2`-energy of $`f`:
$$`\sum_{n \in \mathbb{Z}} |\hat{f}(n)|^2 = \int_{\mathbb{R}/T\mathbb{Z}} |f(t)|^2\, d\mu(t).`
:::

:::proof "mathlib:parseval_identity"
Since {uses "mathlib:fourier_hilbert_basis"}[] is an isometric isomorphism onto
$`\ell^2(\mathbb{Z}, \mathbb{C})`, the squared norm of the coefficient sequence equals
$`\|f\|_{L^2}^2`. Verified in Mathlib as `AddCircle.tsum_sq_fourierCoeff`
(from `AddCircle.hasSum_sq_fourierCoeff`). The interval form
`AddCircle.hasSum_sq_fourierCoeffOn`, for a function square-integrable on
$`(a, b]`, is the one the sine series of the next chapter use.
:::

:::corollary "mathlib:fourier_series_uniform" (parent := "mathlib_fourier") (lean := "AddCircle.hasSum_fourier_series_of_summable")
If $`f \in C(\mathbb{R}/T\mathbb{Z}, \mathbb{C})` has summable Fourier coefficients
($`\sum_{n \in \mathbb{Z}} |\hat{f}(n)| < \infty`), then its Fourier series converges
uniformly to $`f` on $`\mathbb{R}/T\mathbb{Z}`.
:::

:::proof "mathlib:fourier_series_uniform"
Combines uniform absolute convergence with the $`L^2` limit {uses "mathlib:fourier_series_l2"}[]:
the uniform sum is continuous and equals $`f` almost everywhere, and two continuous
functions that agree almost everywhere for the Haar measure agree everywhere.
Verified in Mathlib as `AddCircle.hasSum_fourier_series_of_summable`.
:::
