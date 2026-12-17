module
public import VersoLeanRun

set_option compiler.postponeCompile false
set_option linter.verso.markup.codeBlock false
open Verso Genre Manual VersoLeanRun

#doc (Manual) "Fourier series, computed" =>
%%%
tag := "computed"
%%%

In 1807 Joseph Fourier claimed that _any_ periodic function is a sum of sines
and cosines. He needed it to solve the heat equation. For the square wave
$`\operatorname{sq}(x) = \operatorname{sgn}(\sin x)` the claim reads

$$`\operatorname{sq}(x) \;=\; \frac{4}{\pi} \sum_{k \ge 1,\ k\ \mathrm{odd}} \frac{\sin kx}{k}
   \;=\; \frac{4}{\pi}\Bigl(\sin x + \frac{\sin 3x}{3} + \frac{\sin 5x}{5} + \cdots\Bigr).`

# Partial sums
%%%
tag := "computed-partial-sums"
%%%

The partial sum $`S_n` keeps the odd harmonics $`k \le n`. Run it for
$`n = 1`, $`9`, $`49`: the sums converge, yet the overshoot next to the jump
never goes away. That is the Gibbs phenomenon.

```leanRun (entry := fourierPlot) (input := "9")
public def squareWave (x : Float) : Float :=
  let s := Float.sin x
  if s > 0 then 1 else if s < 0 then -1 else 0

/-- `S_n(x)`: sum of `4/(πk) · sin(kx)` over odd `k ≤ n`. -/
public def partialSum (n : Nat) (x : Float) : Float := Id.run do
  let pi := 3.141592653589793
  let mut s := 0.0
  for k in [1:n+1:2] do
    let kf := k.toFloat
    s := s + 4 / (pi * kf) * Float.sin (kf * x)
  return s

/-- `x` with `d` decimals, for captions. -/
public def fixed (x : Float) (d : Nat) : String :=
  let n := (x * (10 ^ d).toFloat).round.toUInt64.toNat
  let frac := toString (n % 10 ^ d)
  s!"{n / 10 ^ d}.{"".pushn '0' (d - frac.length)}{frac}"

public def fourierPlot (n : Nat) : CanvasView :=
  let n := min (max n 1) 399
  let (w, h) := (720.0, 440.0)
  let pi := 3.141592653589793
  -- plot coordinates: x ∈ [-π, π], y ∈ [-1.5, 1.5]
  let px (x : Float) := 40 + (x + pi) / (2 * pi) * (w - 60)
  let py (y : Float) := h / 2 - y * (h - 60) / 3
  let samples := max 1200 (16 * n)
  let curve (f : Float → Float) : Array CanvasPoint :=
    (Array.range (samples + 1)).map fun i =>
      let x := -pi + 2 * pi * i.toFloat / samples.toFloat
      ⟨px x, py (f x)⟩
  -- the largest value on (0, π) is at π / (2m), where n = 2m - 1 or 2m
  let peak := partialSum n (pi / (2 * ((n + 1) / 2)).toFloat)
  let grid := CanvasColor.rgba 255 255 255 28
  let axis := CanvasColor.rgba 255 255 255 150
  let label := CanvasColor.rgb 170 184 204
  let font := "20px ui-monospace, monospace"
  let ov := fixed ((peak - 1) * 50) 2
  let cap :=
    s!"Square wave and S_{n}: peak {fixed peak 3}, " ++
    s!"overshoot {ov}% of the jump"
  let hGrid := #[-1.0, -0.5, 0.5, 1.0].map fun y =>
    .line (px (-pi)) (py y) (px pi) (py y) 1 grid
  let vGrid := #[-1.0, -0.5, 0.5, 1.0].map fun t =>
    .line (px (t * pi)) (py (-1.5)) (px (t * pi)) (py 1.5) 1 grid
  CanvasView.ofCommands 720 440 (caption := cap)
    (#[ .clear (CanvasColor.rgb 13 18 28) ]
      ++ hGrid ++ vGrid
      ++ #[ .line (px (-pi)) (py 0) (px pi) (py 0) 1 axis,
            .line (px 0) (py (-1.5)) (px 0) (py 1.5) 1 axis,
            .text (px (-pi)) (py (-1.5) + 24) "-π" font label,
            .text (px 0 + 6) (py (-1.5) + 24) "0" font label,
            .text (px pi - 14) (py (-1.5) + 24) "π" font label,
            .text 6 (py 1 + 6) " 1" font label,
            .text 6 (py (-1) + 6) "-1" font label,
            .polyline (curve squareWave) 4
              (CanvasColor.rgb 70 130 235),
            .polyline (curve (partialSum n)) 3
              (CanvasColor.rgb 255 176 64),
            .text 60 34 "square wave" font
              (CanvasColor.rgb 110 160 245),
            .text 60 60 s!"S_{n} ({(n + 1) / 2} terms)" font
              (CanvasColor.rgb 255 176 64) ])
```

# The heat equation
%%%
tag := "computed-heat"
%%%

Fourier's reason: each sine mode is a solution of the heat equation
$`\partial_t u = \partial_x^2 u` that simply decays, $`e^{-k^2 t} \sin kx`.
A rod at temperature 1 whose ends are held at 0 therefore cools as

$$`u(x, t) \;=\; \frac{4}{\pi} \sum_{k \ge 1,\ k\ \mathrm{odd}} \frac{e^{-k^2 t}}{k} \sin kx .`

The surface below plots this sum truncated to odd $`k \le n`: position along the
rod, time going away from you, temperature up. Drag to orbit, scroll to zoom.

```leanRun (entry := heatSurface) (input := "25")
/-- Rod temperature at `x ∈ [0, π]` and time `t` (`k ≤ n`). -/
public def rodTemperature (n : Nat) (x t : Float) : Float := Id.run do
  let pi := 3.141592653589793
  let mut u := 0.0
  for k in [1:n+1:2] do
    let k := k.toFloat
    let decay := Float.exp (-(k * k * t))
    u := u + 4 / (pi * k) * decay * Float.sin (k * x)
  return u

public def heatSurface (n : Nat) : Scene3DView :=
  let n := min (max n 1) 199
  let pi := 3.141592653589793
  let time (v : Float) := 1.2 * v * v
  let byte (x : Float) : UInt8 :=
    (Float.toUInt32 (255 * min 1 (max 0 x))).toUInt8
  let surface := Mesh3D.ofSurface 120 80
    (fun u v =>
      let y := 1.4 * rodTemperature n (u * pi) (time v) - 0.6
      ⟨(u - 0.5) * 3.2, y, (0.5 - v) * 2.6⟩)
    (colorFn := some fun u v =>
      let temp := rodTemperature n (u * pi) (time v)
      let r := byte (0.15 + 1.3 * temp)
      let g := byte (0.25 + 0.9 * temp * temp)
      let b := byte (0.85 - 1.1 * temp + 0.9 * temp * temp * temp)
      CanvasColor.rgb r g b)
  { width := 720, height := 440
    background := CanvasColor.rgb 13 18 28
    camera := { position := ⟨2.3, 2.5, 3.1⟩
                target := ⟨0.0, -0.25, 0.0⟩ }
    meshes := #[surface]
    caption :=
      s!"Heat equation u(x, t) (k ≤ {n}). " ++
      "Near: t = 0 (square wave); far: t = 1.2" }
```

The rest of this blueprint turns both pictures into theorems. It starts from the
Fourier analysis already in Mathlib, moves to sine series and the square wave, and
then breaks each goal, Fourier's theorem for the rod and the Gibbs phenomenon, into
steps.
