import VersoManual
import VersoBlueprint
import VersoFourier.SquareWave
import VersoFourier.Bibliography

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Goal: the Gibbs phenomenon" =>
%%%
tag := "gibbs"
%%%

Next to the jump of the square wave, the partial sums overshoot, and the overshoot
does not vanish as more terms are added: in the plot of the computed chapter it
settles near $`9\%` of the jump as $`n` grows. The goal of this chapter is
{bpref "thm:gibbs"}[], which computes the limit exactly. Since $`S_{2m} = S_{2m-1}`,
it is enough to study $`S_{2m-1}`.

Every node of the chapter has a Lean statement in `FourierFormal`, and the goal is
proved from the two peak lemmas; those lemmas, the integral formula and the numerical
bound are open.

The phenomenon is named after {Informal.citet gibbs1899}[], who corrected his earlier letter
{Informal.citet gibbs1898}[] to describe the overshoot, but {Informal.citet wilbraham1848}[] had
already computed it; see {Informal.citet hewitt1979}[] for the history. Gibbs's letter
treats the sawtooth $`x = 2(\sin x - \frac{1}{2} \sin 2x + \frac{1}{3} \sin 3x - \cdots)`
on $`(-\pi, \pi)`, whose overshoot is the same fraction of its jump; this chapter states
the square-wave version.

:::definition "def:sine-integral"
The *sine integral* is $`\operatorname{Si}(x) = \int_0^x \frac{\sin t}{t} \, dt`.
:::

:::lemma_ "lem:partial-sum-integral"
For $`m \ge 1` and $`0 < x < \pi`,
$`S_{2m-1}(x) = \frac{2}{\pi} \int_0^x \frac{\sin 2mt}{\sin t} \, dt`.
{uses "def:partial-sum"}[]
:::

:::proof "lem:partial-sum-integral"
Both sides vanish at $`0`. The derivative of the left side is
$`\frac{4}{\pi} \sum_{k = 1}^{m} \cos (2k - 1)x`, and the telescoping identity
$`2 \sin x \cos (2k - 1)x = \sin 2kx - \sin (2k - 2)x` turns the sum into
$`\frac{\sin 2mx}{2 \sin x}`.
:::

:::lemma_ "lem:first-peak"
For every integer $`m \ge 1`, on $`(0, \pi)` the maximum of $`S_{2m-1}` is attained
at $`x = \frac{\pi}{2m}` (and at $`\pi - \frac{\pi}{2m}`).
{uses "def:partial-sum"}[]
:::

:::proof "lem:first-peak"
By {uses "lem:partial-sum-integral"}[], the critical points are $`x = \frac{j\pi}{2m}`.
On $`(0, \frac{\pi}{2}]` the integrand alternates in sign on these intervals and
$`1 / \sin t` decreases, so the areas of successive lobes decrease and the first
maximum is the largest. The symmetry $`S_{2m-1}(\pi - x) = S_{2m-1}(x)` covers
$`[\frac{\pi}{2}, \pi)`.
:::

:::lemma_ "lem:peak-limit"
$`S_{2m-1}\!\left(\frac{\pi}{2m}\right) \to \frac{2}{\pi} \operatorname{Si}(\pi)`
as $`m \to \infty`.
{uses "def:partial-sum"}[] {uses "def:sine-integral"}[]
:::

:::proof "lem:peak-limit"
Substitute $`t = s / 2m` in {uses "lem:partial-sum-integral"}[]:
$`S_{2m-1}\!\left(\frac{\pi}{2m}\right) = \frac{2}{\pi} \int_0^\pi \sin s \cdot
\frac{1}{2m \sin (s / 2m)} \, ds`. The second factor tends to $`1/s` uniformly
on $`(0, \pi]`, and $`\sin s / s` is bounded there.
:::

:::lemma_ "lem:si-pi-bound"
$`1.85193 < \operatorname{Si}(\pi) < 1.85195`, so
$`1.17897 < \frac{2}{\pi} \operatorname{Si}(\pi) < 1.17899`.
{uses "def:sine-integral"}[]
:::

:::proof "lem:si-pi-bound"
Integrating the Taylor series of $`\frac{\sin t}{t}` term by term gives
$`\operatorname{Si}(x) = \sum_{k \ge 0} \frac{(-1)^k x^{2k+1}}{(2k+1)(2k+1)!}`.
For $`0 < x \le \pi` the terms decrease in absolute value, so consecutive partial
sums bracket the sum: $`s_7(x) \le \operatorname{Si}(x) \le s_6(x)`, where $`s_m`
keeps the terms with $`k \le m`. Let $`a = 3.14159`, so that
$`0 < \pi - a < 0.00001`. The integrand $`\frac{\sin t}{t}` lies in $`[0, 1]` on
$`[a, \pi]`, so
$`s_7(a) \le \operatorname{Si}(a) \le \operatorname{Si}(\pi) \le \operatorname{Si}(a) + 0.00001 \le s_6(a) + 0.00001`,
and these two rational numbers are about $`1.851937` and $`1.851949`. Dividing by
$`\frac{\pi}{2}` with $`a < \pi < 3.1416` gives the bound on
$`\frac{2}{\pi} \operatorname{Si}(\pi)`.
:::

:::theorem "thm:gibbs"
%%%
source := {
  document := "gibbs-1899"
  spans := #[{ page := "606", citation := "Nature 59, p. 606" }]
}
%%%
*Gibbs phenomenon (goal).* $`\max_{0 < x < \pi} S_n(x) \to \frac{2}{\pi}
\operatorname{Si}(\pi) \approx 1.17898` as $`n \to \infty`. The overshoot above
$`1` is about $`8.95\%` of the jump $`2`, so the convergence of $`S_n` to the
square wave is not uniform near $`0`; {bpref "thm:fourier-square"}[] only gives
pointwise convergence.
{uses "def:partial-sum"}[] {uses "def:sine-integral"}[]
:::

:::proof "thm:gibbs"
%%%
source := {
  document := "wilbraham-1848"
  spans := #[{ page := "198", citation := "pp. 198–201" }]
}
%%%
Since $`S_{2m} = S_{2m-1}` by {uses "lem:even-vanish"}[], it is enough to follow
$`S_{2m-1}`. By {uses "lem:first-peak"}[], its maximum on $`(0, \pi)` is
$`S_{2m-1}(\frac{\pi}{2m})`, and by {uses "lem:peak-limit"}[] it tends to
$`\frac{2}{\pi} \operatorname{Si}(\pi)`, and {uses "lem:si-pi-bound"}[] gives
its decimal value and the $`8.95\%`.
:::
