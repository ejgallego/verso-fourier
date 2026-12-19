import VersoManual
import VersoBlueprint
import FourierFormal
import VersoFourier.MathlibFourier

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Sine series" =>
%%%
tag := "sine-series"
%%%

Both goals are about functions on $`(0, \pi)` expanded in sines, while the Mathlib
chapter expands functions on a circle in complex exponentials. This chapter moves
between the two through the odd extension: a function $`f` on $`(0, \pi)` extends to
an odd $`2\pi`-periodic function $`F`, whose Fourier series pairs the frequencies
$`k` and $`-k` into $`\sin kx`. Throughout, $`f \in L^2(0, \pi)` is real-valued.

The definition and Parseval's identity are formalized in `FourierFormal`; the $`L^2`
expansion has a Lean statement whose proof is still open.

:::definition "def:sine-coefficients"
%%%
source := {
  document := "fourier-1822"
  spans := #[{ page := "186", citation := "Art. 220" }]
}
%%%
The *sine coefficients* of $`f` are
$`b_k = \frac{2}{\pi} \int_0^\pi f(x) \sin kx \, dx` for $`k \ge 1`. If $`F` is
the odd $`2\pi`-periodic extension of $`f`, then $`b_k = 2i\,\hat F(k)`, where
$`\hat F` are the Fourier coefficients on the circle of length $`2\pi`.
{uses "mathlib:fourier_coeff"}[]
:::

:::lemma_ "lem:sine-parseval"
*Parseval's identity for sine series.*
$`\sum_{k \ge 1} b_k^2 = \frac{2}{\pi} \int_0^\pi f(x)^2 \, dx`.
{uses "def:sine-coefficients"}[]
:::

:::proof "lem:sine-parseval"
Apply Parseval {uses "mathlib:parseval_identity"}[] to the odd extension $`F`.
Since $`F` is odd, $`\hat F(0) = 0` and $`|\hat F(-k)| = |\hat F(k)| = |b_k| / 2`, and
$`\frac{1}{2\pi} \int_{-\pi}^{\pi} F^2 = \frac{1}{\pi} \int_0^\pi f^2`.
:::

:::lemma_ "lem:sine-expansion"
$`f = \sum_{k \ge 1} b_k \sin kx` in $`L^2(0, \pi)`.
{uses "def:sine-coefficients"}[]
:::

:::proof "lem:sine-expansion"
Apply the $`L^2` expansion {uses "mathlib:fourier_series_l2"}[] to the odd extension
$`F` and pair the terms for $`k` and $`-k`: since $`\hat F(-k) = -\hat F(k)` and
$`b_k = 2i\,\hat F(k)`, their sum is $`b_k \sin kx`.
:::
