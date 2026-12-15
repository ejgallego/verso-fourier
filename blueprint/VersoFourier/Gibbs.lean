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
does not shrink as more terms are added: the plot in the computed chapter shows
about $`9\%` of the jump for every $`n`. The goal of this chapter is
{bpref "thm:gibbs"}[], which computes the limit exactly. Since $`S_{2m} = S_{2m-1}`,
it is enough to study $`S_{2m-1}`.

The phenomenon is named after {Informal.citet gibbs1899}[], who corrected his earlier letter
{Informal.citet gibbs1898}[] to describe the overshoot, but {Informal.citet wilbraham1848}[] had
already computed it; see {Informal.citet hewitt1979}[] for the history.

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
On $`(0, \pi)` the maximum of $`S_{2m-1}` is attained at $`x = \frac{\pi}{2m}`
(and at $`\pi - \frac{\pi}{2m}`).
{uses "lem:partial-sum-integral"}[]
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
{uses "lem:partial-sum-integral"}[] {uses "def:sine-integral"}[]
:::

:::proof "lem:peak-limit"
Substitute $`t = s / 2m` in {uses "lem:partial-sum-integral"}[]:
$`S_{2m-1}\!\left(\frac{\pi}{2m}\right) = \frac{2}{\pi} \int_0^\pi \sin s \cdot
\frac{1}{2m \sin (s / 2m)} \, ds`. The second factor tends to $`1/s` uniformly
on $`(0, \pi]`, and $`\sin s / s` is bounded there.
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
square wave is not uniform near $`0`, unlike {bpref "thm:fourier-square"}[].
{uses "lem:first-peak"}[] {uses "lem:peak-limit"}[]
:::

:::proof "thm:gibbs"
%%%
source := {
  document := "wilbraham-1848"
  spans := #[{ page := "198", citation := "pp. 198–201" }]
}
%%%
By {uses "lem:first-peak"}[], the maximum of $`S_{2m-1}` on $`(0, \pi)` is
$`S_{2m-1}(\frac{\pi}{2m})`, and by {uses "lem:peak-limit"}[] it tends to
$`\frac{2}{\pi} \operatorname{Si}(\pi)`. A certified numerical bound on
$`\operatorname{Si}(\pi)` gives the decimal value.
:::
