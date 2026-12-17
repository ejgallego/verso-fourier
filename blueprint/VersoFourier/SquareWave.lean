import VersoManual
import VersoBlueprint
import FourierFormal
import VersoFourier.Bibliography
import VersoFourier.SineSeries

open Verso Genre Manual Informal
set_option linter.verso.markup.codeBlock false
set_option verso.code.warnLineLength 0

#doc (Manual) "The square wave" =>
%%%
tag := "square-wave"
%%%

The running example is the simplest discontinuous function, the square wave.
Its sine coefficients have closed forms, so its partial sums can be computed, plotted
and reimplemented. They also give a formalized result,
$`1 + \frac{1}{9} + \frac{1}{25} + \cdots = \frac{\pi^2}{8}` ({bpref "cor:odd-basel"}[]),
and the partial sums lead to the Gibbs chapter.

Several nodes here have more than one realization. The Lean panel inside each node
shows its formal realization over the reals: a declaration of the `FourierFormal`
library, attached to the node by an `@[blueprint "…"]` attribute. The graph edges
between these declarations are inferred from their proofs. The panels titled
"Lean code for…" further down are a second realization on `Float` and `Int`, close to
the code the computed chapter runs in the browser, and the partial sum also has a
Rust version.

:::definition "def:square-wave"
The *square wave* is the $`2\pi`-periodic function
$`\operatorname{sq}(x) = \operatorname{sgn}(\sin x)`: it is $`1` on $`(0, \pi)` and
$`-1` on $`(-\pi, 0)`.
:::

:::definition "def:coefficients"
The *Fourier sine coefficients* of the square wave are its sine coefficients
$`b_k = \frac{2}{\pi} \int_0^\pi \operatorname{sq}(x) \sin kx \, dx`. Their
numerators are the integers $`c_k`, equal to $`4` when $`k` is odd and to $`0` when
$`k` is even.
{uses "def:square-wave"}[] {uses "def:sine-coefficients"}[]
:::

:::lemma_ "lem:square-coefficients"
$`b_k = \frac{c_k}{\pi k}` for every $`k \ge 1`.
{uses "def:coefficients"}[]
:::

:::proof "lem:square-coefficients"
%%%
source := {
  document := "fourier-1822"
  spans := #[{ page := "188", citation := "Art. 222" }]
}
%%%
The square wave is $`1` on $`(0, \pi)`, so
$`b_k = \frac{2}{\pi} \int_0^\pi \sin kx \, dx = \frac{2}{\pi} \cdot
\frac{1 - \cos k\pi}{k}`, and $`1 - \cos k\pi = 1 - (-1)^k` is $`2` for odd $`k` and
$`0` for even $`k`.
:::

:::lemma_ "lem:even-vanish"
Only odd harmonics appear: $`c_{2k} = 0` and $`c_{2k+1} = 4` for every
$`k \in \mathbb{N}`, so $`b_{2k} = 0` for $`k \ge 1` and
$`b_{2k+1} = \frac{4}{\pi (2k + 1)}` for $`k \ge 0`.
{uses "def:coefficients"}[]
:::

:::proof "lem:even-vanish"
By parity, $`2k \bmod 2 = 0` whereas $`(2k + 1) \bmod 2 = 1`, so the piecewise
definition of $`c_k` evaluates directly to $`0` and $`4`; then apply
{uses "lem:square-coefficients"}[].
:::

Fourier computes these coefficients for the constant function $`1` on $`(0, \pi)`,
which agrees with the square wave there. The constant function is also the initial
temperature of the cooling rod in the heat chapter.

:::lemma_ "lem:constant-coefficients"
%%%
source := {
  document := "fourier-1822"
  spans := #[{ page := "188", citation := "Art. 222" }]
}
%%%
The sine coefficients of the constant function $`1` on $`(0, \pi)` are those of the
square wave.
{uses "def:sine-coefficients"}[] {uses "def:coefficients"}[]
:::

:::proof "lem:constant-coefficients"
Sine coefficients only integrate over $`(0, \pi)`, where
{uses "def:square-wave"}[] is $`1`.
:::

:::corollary "cor:odd-basel"
$`\sum_{k \ge 1,\ k\ \mathrm{odd}} \frac{1}{k^2} = \frac{\pi^2}{8}`.
:::

:::proof "cor:odd-basel"
By {uses "lem:constant-coefficients"}[] and {uses "lem:even-vanish"}[], the sine
coefficients of $`f \equiv 1` are $`b_k = \frac{4}{\pi k}` for odd $`k` and $`0`
otherwise. Then {uses "lem:sine-parseval"}[] reads
$`\sum_{k \ge 1,\ k\ \mathrm{odd}} \frac{16}{\pi^2 k^2} = \frac{2}{\pi} \cdot \pi = 2`.
:::

:::definition "def:partial-sum"
The *partial sum* keeps the harmonics up to $`n`:
$`S_n(x) = \sum_{1 \le k \le n,\ k\ \mathrm{odd}} \frac{4}{\pi k} \sin kx`.
{uses "def:coefficients"}[]
:::

```rust "def:partial-sum"
/// S_n(x): sum of 4/(πk)·sin(kx) over odd k ≤ n.
pub fn partial_sum(n: u32, x: f64) -> f64 {
    let pi = std::f64::consts::PI;
    (1..=n)
        .step_by(2)
        .map(|k| {
            let kf = k as f64;
            4.0 / (pi * kf) * (kf * x).sin()
        })
        .sum()
}
```

```lean "def:square-wave"
/-- Sign of the square wave: `+1` on `(0, π)`, `-1` on `(-π, 0)`, `0` where `sin x = 0`. -/
def squareWaveSign (x : Float) : Int :=
  let s := Float.sin x
  if s > 0 then 1 else if s < 0 then -1 else 0
```

```lean "def:coefficients"
/-- Numerator `c_k` of the `k`-th sine coefficient `c_k / (π k)`. -/
def squareCoeff (k : Nat) : Int :=
  if k % 2 = 1 then 4 else 0
```

```lean "lem:even-vanish"
theorem squareCoeff_even (k : Nat) :
    squareCoeff (2 * k) = 0 := by
  simp [squareCoeff]

theorem squareCoeff_odd (k : Nat) :
    squareCoeff (2 * k + 1) = 4 := by
  simp [squareCoeff]
```

```lean "def:partial-sum"
/-- Lean specification of `S_n(x)` over odd harmonics `k ≤ n`. -/
def partialSumLean (n : Nat) (x : Float) : Float := Id.run do
  let pi := 3.141592653589793
  let mut s := 0.0
  for k in [1:n+1:2] do
    let kf := k.toFloat
    let coeff := (squareCoeff k).toFloat / (pi * kf)
    s := s + coeff * Float.sin (kf * x)
  return s
```

:::theorem "thm:fourier-square" (priority := "low") (effort := "large")
%%%
source := {
  document := "fourier-1822"
  spans := #[
    { page := "143", citation := "Art. 177" },
    { page := "189", citation := "Art. 222" }
  ]
}
%%%
For every $`x` that is not a multiple of $`\pi`, the partial sums converge to
the square wave: $`S_n(x) \to \operatorname{sq}(x)`.
{uses "def:partial-sum"}[] {uses "def:square-wave"}[]
:::

:::proof "thm:fourier-square"
The square wave is odd and piecewise smooth, so its Fourier series has no constant
or cosine terms, and {uses "lem:even-vanish"}[] gives its sine coefficients. So
$`S_n` is its Fourier partial sum, so this is a case of Dirichlet's theorem on
the pointwise convergence of Fourier series.
:::

Fourier asserts this convergence in Article 177 and returns to the series in later
articles, but without a proof by modern standards; the first rigorous proof,
for a class of functions that includes the square wave, is {Informal.citet dirichlet1829}[].
This blueprint keeps the theorem as background, marked low priority: neither goal
needs it, and the Gibbs chapter studies the partial sums near the jump directly.
