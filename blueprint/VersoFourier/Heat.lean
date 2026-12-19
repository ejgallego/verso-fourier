import VersoManual
import VersoBlueprint
import VersoFourier.SquareWave
import VersoFourier.SineSeries

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Goal: Fourier's solution of the heat equation" =>
%%%
tag := "heat"
%%%

Fourier invented his series to solve the heat equation. This chapter states his
theorem for a rod of length $`\pi` whose ends are held at temperature $`0`, and
breaks the proof into steps that use the sine series of the previous chapters. The
goal is {bpref "thm:fourier-heat"}[]. Throughout, $`f \in L^2(0, \pi)` is real-valued.

Every node of the chapter has a Lean statement in `FourierFormal`. The goal, the
boundary conditions and the cooling rod are already proved from the lemmas they use;
the analytic lemmas, uniform bounds, smoothness and the initial condition, are open.

Fourier solves the same problem for a ring, where the conditions at the ends are
periodic instead of zero (Article 240 of his book): there the series has cosines as
well as sines, each nonconstant mode decays like $`e^{-k^2 t}`, and the mean stays
constant. That version is
{bpref "thm:fourier-ring"}[] at the end of the chapter, and its source chip points to
Fourier's passage.

:::definition "def:heat-problem"
The *heat problem* with initial temperature $`f` asks for a continuous
$`u : [0, \pi] \times (0, \infty) \to \mathbb{R}`, twice continuously differentiable
on $`(0, \pi) \times (0, \infty)`, such that
$`\partial_t u = \partial_x^2 u` on $`(0, \pi) \times (0, \infty)`,
$`u(0, t) = u(\pi, t) = 0` for every $`t > 0`, and
$`u(\cdot, t) \to f` in $`L^2(0, \pi)` as $`t \to 0^+`.
:::

:::definition "def:heat-series"
The *heat series* of $`f` is
$`u(x, t) = \sum_{k \ge 1} b_k \, e^{-k^2 t} \sin kx`.
{uses "def:sine-coefficients"}[]
:::

:::lemma_ "lem:heat-uniform"
For every $`t_0 > 0` and all $`i, j \ge 0`, the series obtained by applying
$`\partial_t^i \partial_x^j` to each term of the heat series converges uniformly on
$`\mathbb{R} \times [t_0, \infty)`: its $`k`-th term is bounded there by $`M_k`, with
$`\sum_k M_k < \infty`.
{uses "def:heat-series"}[]
:::

:::proof "lem:heat-uniform"
The coefficients are bounded: $`|b_k| \le B` by {uses "lem:sine-parseval"}[].
The differentiated $`k`-th term is bounded by $`B \, k^{2i + j} e^{-k^2 t_0}`, which
is summable in $`k`; conclude with the Weierstrass M-test.
:::

:::lemma_ "lem:heat-smooth"
The heat series defines a function that is $`C^\infty` on
$`\mathbb{R} \times (0, \infty)`, and $`\partial_t u` and $`\partial_x^2 u` are the sums
of the termwise derivatives.
{uses "def:heat-series"}[]
:::

:::proof "lem:heat-smooth"
Every $`t > 0` lies in some $`[t_0, \infty)` with $`t_0 > 0`. There, by
{uses "lem:heat-uniform"}[], every termwise derivative of the series converges
uniformly, so the sum is differentiable as often as we like and its derivatives are
the sums of the termwise derivatives.
:::

:::lemma_ "lem:heat-pde"
For $`t > 0` the heat series satisfies $`\partial_t u = \partial_x^2 u` and
$`u(0, t) = u(\pi, t) = 0`.
{uses "def:heat-series"}[]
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
For $`t > 0` the heat series converges uniformly in $`x` by
{uses "lem:heat-uniform"}[], so it can be integrated against $`\sin jx` term by
term, and by orthogonality of the sines the sine coefficients of $`u(\cdot, t)` are
$`b_k e^{-k^2 t}`. Those of $`u(\cdot, t) - f` are $`b_k (e^{-k^2 t} - 1)`, so by
{uses "lem:sine-expansion"}[] and {uses "lem:sine-parseval"}[],
$`\| u(\cdot, t) - f \|^2 = \frac{\pi}{2} \sum_{k \ge 1} b_k^2 (1 - e^{-k^2 t})^2`.
Each term tends to $`0` and is at most $`b_k^2`, which is summable; conclude by
dominated convergence.
:::

:::theorem "thm:fourier-heat"
*Fourier's theorem (goal).* For every $`f \in L^2(0, \pi)`, the heat series of
$`f` solves the heat problem.
{uses "def:heat-problem"}[] {uses "def:heat-series"}[]
:::

:::proof "thm:fourier-heat"
By {uses "lem:heat-smooth"}[], the heat series is continuous and twice continuously
differentiable for $`t > 0`. By {uses "lem:heat-pde"}[], it satisfies the equation and
the boundary conditions, and by {uses "lem:heat-initial"}[] it tends to $`f` in
$`L^2(0, \pi)` as $`t \to 0^+`.
:::

:::theorem "thm:heat-square"
*A rod cooling from temperature 1.* The function
$`u(x, t) = \sum_{k \ge 1,\ k\ \mathrm{odd}} \frac{4}{\pi k} e^{-k^2 t} \sin kx`
solves the heat problem with $`f \equiv 1`. The computed chapter plots its truncation
to odd $`k \le n`.
{uses "def:heat-problem"}[]
:::

:::proof "thm:heat-square"
Apply {uses "thm:fourier-heat"}[] to $`f \equiv 1`. By
{uses "lem:constant-coefficients"}[] and {uses "lem:even-vanish"}[], its sine
coefficients are $`\frac{4}{\pi k}` for odd $`k` and $`0` for even $`k`.
:::

:::theorem "thm:fourier-ring" (priority := "low") (effort := "medium")
%%%
source := {
  document := "fourier-1822"
  spans := #[{ page := "216", citation := "Art. 240" }]
}
%%%
*Fourier's theorem for a ring.* For every $`f \in L^2(\mathbb{R} / 2\pi\mathbb{Z})`, the
series $`u(x, t) = \sum_{n \in \mathbb{Z}} \hat f(n)\, e^{-n^2 t} e^{inx}` satisfies
$`\partial_t u = \partial_x^2 u` for $`t > 0` and tends to $`f` in $`L^2` as
$`t \to 0^+`.
{uses "mathlib:fourier_coeff"}[]
:::

:::proof "thm:fourier-ring"
The proof of {bpref "thm:fourier-heat"}[] applies with the full Fourier series in
place of the sine series and without the odd extension: the expansion is
{uses "mathlib:fourier_series_l2"}[], the bound on the coefficients comes from
{uses "mathlib:parseval_identity"}[], and each term $`e^{-n^2 t} e^{inx}` solves the
equation.
:::
