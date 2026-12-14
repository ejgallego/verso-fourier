import VersoManual
import VersoBlueprint

open Verso Genre Manual Informal
set_option linter.verso.markup.codeBlock false
set_option verso.code.warnLineLength 0

#doc (Manual) "The square wave" =>
%%%
tag := "square-wave"
%%%

The running example is the simplest discontinuous function, the square wave.
Its coefficients have closed forms, so its partial sums can be computed, plotted
and reimplemented. This chapter needs no Mathlib: its Lean code runs on `Float`
and its lemmas are proved by `simp`.

:::definition "def:square-wave"
The *square wave* is the $`2\pi`-periodic function
$`\operatorname{sq}(x) = \operatorname{sgn}(\sin x)`: it is $`1` on $`(0, \pi)` and
$`-1` on $`(-\pi, 0)`.
:::

:::definition "def:coefficients"
The *Fourier sine coefficients* of the square wave are
$`b_k = \frac{2}{\pi} \int_0^\pi \sin kx \, dx = \frac{c_k}{\pi k}`, where the
integer $`c_k` is $`4` when $`k` is odd and $`0` when $`k` is even.
{uses "def:square-wave"}[]
:::

:::lemma_ "lem:even-vanish"
Only odd harmonics appear: $`c_{2k} = 0` and $`c_{2k+1} = 4` for every $`k`.
{uses "def:coefficients"}[]
:::

:::proof "lem:even-vanish"
By parity, $`2k \bmod 2 = 0` whereas $`(2k + 1) \bmod 2 = 1`, so the piecewise
definition of $`c_k` evaluates directly to $`0` and $`4`.
:::

:::definition "def:partial-sum"
The *partial sum* keeps the harmonics up to $`n`:
$`S_n(x) = \sum_{k \le n,\ k\ \mathrm{odd}} \frac{4}{\pi k} \sin kx`.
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
/-- Sign of the square wave: `+1` on `(0, π)`, `-1` on `(-π, 0)`. -/
def squareWaveSign (x : Float) : Int :=
  if Float.sin x ≥ 0 then 1 else -1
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

:::theorem "thm:fourier-square"
For every $`x` that is not a multiple of $`\pi`, the partial sums converge to
the square wave: $`S_n(x) \to \operatorname{sq}(x)`.
{uses "def:partial-sum"}[] {uses "lem:even-vanish"}[]
:::
