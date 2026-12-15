import VersoManual
import VersoBlueprint
import VersoFourier.SquareWave
import VersoFourier.MathlibFourier

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Goal: Fourier's solution of the heat equation" =>
%%%
tag := "heat"
%%%

Fourier invented his series to solve the heat equation. This chapter states his
theorem for a rod of length $`\pi` whose ends are held at temperature $`0`, and
breaks the proof into steps that use the Mathlib chapter. The goal is
{bpref "thm:fourier-heat"}[]. Throughout, $`f \in L^2(0, \pi)` is real-valued.

Fourier solves the same problem for a ring, where the conditions at the ends are
periodic instead of zero (Article 240 of his book): there the series has cosines as
well as sines, and each term decays like $`e^{-k^2 t}`. The source chips below point
to that passage.

:::definition "def:heat-problem"
The *heat problem* with initial temperature $`f` asks for
$`u : [0, \pi] \times (0, \infty) \to \mathbb{R}` such that
$`\partial_t u = \partial_x^2 u` on $`(0, \pi) \times (0, \infty)`,
$`u(0, t) = u(\pi, t) = 0` for every $`t > 0`, and
$`u(\cdot, t) \to f` in $`L^2(0, \pi)` as $`t \to 0^+`.
:::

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

:::corollary "cor:odd-basel"
$`\sum_{k\ \mathrm{odd}} \frac{1}{k^2} = \frac{\pi^2}{8}`.
{uses "lem:sine-parseval"}[] {uses "def:coefficients"}[]
:::

:::proof "cor:odd-basel"
For $`f \equiv 1` the sine coefficients are those of the square wave
{uses "lem:even-vanish"}[]: $`b_k = \frac{4}{\pi k}` for odd $`k` and $`0` otherwise.
Then {uses "lem:sine-parseval"}[] reads
$`\sum_{k\ \mathrm{odd}} \frac{16}{\pi^2 k^2} = \frac{2}{\pi} \cdot \pi = 2`.
:::

:::definition "def:heat-series"
%%%
source := {
  document := "fourier-1822"
  spans := #[{ page := "216", citation := "Art. 240" }]
}
%%%
The *heat series* of $`f` is
$`u(x, t) = \sum_{k \ge 1} b_k \, e^{-k^2 t} \sin kx`.
{uses "def:sine-coefficients"}[]
:::

:::lemma_ "lem:heat-uniform"
For every $`t_0 > 0` and all $`i, j \ge 0`, the series obtained by applying
$`\partial_t^i \partial_x^j` to each term of the heat series converges uniformly on
$`[0, \pi] \times [t_0, \infty)`.
{uses "def:heat-series"}[]
:::

:::proof "lem:heat-uniform"
The coefficients are bounded: $`|b_k| \le B` by {uses "lem:sine-parseval"}[].
The differentiated $`k`-th term is bounded by $`B \, k^{2i + j} e^{-k^2 t_0}`, which
is summable in $`k`; conclude with the Weierstrass M-test.
:::

:::lemma_ "lem:heat-smooth"
The heat series defines a function that is $`C^\infty` on
$`[0, \pi] \times (0, \infty)`, and its derivatives are the termwise derivatives.
{uses "lem:heat-uniform"}[]
:::

:::lemma_ "lem:heat-pde"
For $`t > 0` the heat series satisfies $`\partial_t u = \partial_x^2 u` and
$`u(0, t) = u(\pi, t) = 0`.
{uses "lem:heat-smooth"}[]
:::

:::proof "lem:heat-pde"
Each term $`e^{-k^2 t} \sin kx` satisfies both: its $`t`-derivative and its second
$`x`-derivative are both $`-k^2 e^{-k^2 t} \sin kx`, and $`\sin 0 = \sin k\pi = 0`.
Differentiate termwise by {uses "lem:heat-smooth"}[].
:::

:::lemma_ "lem:heat-initial"
$`\| u(\cdot, t) - f \|_{L^2(0, \pi)} \to 0` as $`t \to 0^+`.
{uses "def:heat-series"}[]
:::

:::proof "lem:heat-initial"
The sine coefficients of $`u(\cdot, t) - f` are $`b_k (e^{-k^2 t} - 1)`, so by
{uses "lem:sine-expansion"}[] and {uses "lem:sine-parseval"}[],
$`\| u(\cdot, t) - f \|^2 = \frac{\pi}{2} \sum_{k \ge 1} b_k^2 (1 - e^{-k^2 t})^2`.
Each term tends to $`0` and is at most $`b_k^2`, which is summable; conclude by
dominated convergence.
:::

:::theorem "thm:fourier-heat"
%%%
source := {
  document := "fourier-1822"
  spans := #[{ page := "216", citation := "Art. 240" }]
}
%%%
*Fourier's theorem (goal).* For every $`f \in L^2(0, \pi)`, the heat series of
$`f` solves the heat problem.
{uses "def:heat-problem"}[] {uses "lem:heat-pde"}[] {uses "lem:heat-initial"}[]
:::

:::theorem "thm:heat-square"
*A rod cooling from temperature 1.* The function
$`u(x, t) = \sum_{k\ \mathrm{odd}} \frac{4}{\pi k} e^{-k^2 t} \sin kx`
solves the heat problem with $`f \equiv 1`. The computed chapter plots it.
{uses "thm:fourier-heat"}[] {uses "def:coefficients"}[]
:::
