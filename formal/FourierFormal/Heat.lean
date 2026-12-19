import FourierFormal.SquareWave
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Fourier's solution of the heat equation

The heat problem on a rod of length `π` with ends held at `0`, the heat series of an
initial temperature, the steps of Fourier's theorem, and the ring variant.
-/

open Real MeasureTheory Set Filter Topology
open scoped ContDiff

namespace FourierFormal

set_option verso.blueprint.autoDeps true

/-- The `L²(0, π)` distance between two functions, as an extended real. -/
noncomputable def distL2 (g f : ℝ → ℝ) : ENNReal :=
  eLpNorm (fun x => g x - f x) 2 (volume.restrict (Ioc 0 π))

/-- `u` solves the heat problem with initial temperature `f`. -/
@[blueprint "def:heat-problem" (docstring := false)]
structure IsHeatSolution (f : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  /-- `u` is continuous up to the ends of the rod. -/
  continuousOn : ContinuousOn (Function.uncurry u) (Icc 0 π ×ˢ Ioi 0)
  /-- `u` is twice continuously differentiable inside the rod. -/
  contDiffOn : ContDiffOn ℝ 2 (Function.uncurry u) (Ioo 0 π ×ˢ Ioi 0)
  /-- The heat equation `∂ₜ u = ∂ₓ² u` inside the rod. -/
  heat_eq : ∀ x ∈ Ioo 0 π, ∀ t > 0,
    deriv (fun s => u x s) t = iteratedDeriv 2 (fun y => u y t) x
  /-- The ends are held at temperature `0`. -/
  boundary : ∀ t > 0, u 0 t = 0 ∧ u π t = 0
  /-- `u(·, t) → f` in `L²(0, π)` as `t → 0⁺`. -/
  initial : Tendsto (fun t => distL2 (u · t) f) (𝓝[>] 0) (𝓝 0)

/-- The `k`-th term `b_k e^{-k² t} sin (k x)` of the heat series. -/
noncomputable def heatTerm (f : ℝ → ℝ) (k : ℕ) (x t : ℝ) : ℝ :=
  sineCoeff f k * Real.exp (-((k : ℝ) ^ 2 * t)) * Real.sin (k * x)

/-- The heat series `u(x, t) = ∑_{k ≥ 1} b_k e^{-k² t} sin (k x)`. -/
@[blueprint "def:heat-series" (docstring := false)]
noncomputable def heatSeries (f : ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∑' k : ℕ, heatTerm f (k + 1) x t

/-- For `t ≥ t₀ > 0`, every termwise derivative `∂ₜⁱ ∂ₓʲ` of the heat series is
bounded by a summable sequence, uniformly in `x`. -/
@[blueprint "lem:heat-uniform" (docstring := false)]
theorem heat_uniform (f : ℝ → ℝ) (hf : MemLp f 2 (volume.restrict (Ioc 0 π)))
    {t₀ : ℝ} (ht₀ : 0 < t₀) (i j : ℕ) :
    ∃ M : ℕ → ℝ, Summable M ∧ ∀ k : ℕ, ∀ x : ℝ, ∀ t ≥ t₀,
      |iteratedDeriv i (fun s => iteratedDeriv j (fun y => heatTerm f (k + 1) y s) x) t| ≤
        M k := by
  sorry

/-- The heat series is smooth for `t > 0`, and `∂ₜ u` and `∂ₓ² u` are the sums of the
termwise derivatives. -/
@[blueprint "lem:heat-smooth" (docstring := false)]
theorem heat_smooth (f : ℝ → ℝ) (hf : MemLp f 2 (volume.restrict (Ioc 0 π))) :
    ContDiffOn ℝ ∞ (Function.uncurry (heatSeries f)) (univ ×ˢ Ioi 0) ∧
      ∀ x : ℝ, ∀ t > 0,
        deriv (fun s => heatSeries f x s) t =
            ∑' k : ℕ, deriv (fun s => heatTerm f (k + 1) x s) t ∧
          iteratedDeriv 2 (fun y => heatSeries f y t) x =
            ∑' k : ℕ, iteratedDeriv 2 (fun y => heatTerm f (k + 1) y t) x := by
  sorry

/-- Each term decays in time at the rate `k²`. -/
lemma heatTerm_deriv_time (f : ℝ → ℝ) (k : ℕ) (x t : ℝ) :
    deriv (fun s => heatTerm f k x s) t = -(k : ℝ) ^ 2 * heatTerm f k x t := by
  have h : HasDerivAt (fun s => heatTerm f k x s) (-(k : ℝ) ^ 2 * heatTerm f k x t) t := by
    have := (((hasDerivAt_id t).const_mul ((k : ℝ) ^ 2)).neg.exp.const_mul
      (sineCoeff f k)).mul_const (Real.sin (k * x))
    convert this using 1
    · funext s
      simp [heatTerm]
    · simp [heatTerm]
      ring
  exact h.deriv

/-- Each term has second space derivative `-k²` times itself. -/
lemma heatTerm_deriv2_space (f : ℝ → ℝ) (k : ℕ) (x t : ℝ) :
    iteratedDeriv 2 (fun y => heatTerm f k y t) x = -(k : ℝ) ^ 2 * heatTerm f k x t := by
  set C := sineCoeff f k * Real.exp (-((k : ℝ) ^ 2 * t))
  have h1 : ∀ y, HasDerivAt (fun y => heatTerm f k y t) (C * (Real.cos (k * y) * k)) y := by
    intro y
    have := ((hasDerivAt_id y).const_mul (k : ℝ)).sin.const_mul C
    simpa [heatTerm, C] using this
  have h2 : HasDerivAt (fun y => C * (Real.cos (k * y) * k)) (C * (-Real.sin (k * x) * k * k)) x := by
    have := (((hasDerivAt_id x).const_mul (k : ℝ)).cos.mul_const (k : ℝ)).const_mul C
    simpa using this
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    funext fun y => (h1 y).deriv, h2.deriv]
  simp only [heatTerm, C]
  ring

/-- For `t > 0` the heat series solves the heat equation and vanishes at both ends. -/
@[blueprint "lem:heat-pde" (docstring := false)]
theorem heat_pde (f : ℝ → ℝ) (hf : MemLp f 2 (volume.restrict (Ioc 0 π))) :
    (∀ x : ℝ, ∀ t > 0,
      deriv (fun s => heatSeries f x s) t = iteratedDeriv 2 (fun y => heatSeries f y t) x) ∧
    ∀ t : ℝ, heatSeries f 0 t = 0 ∧ heatSeries f π t = 0 := by
  refine ⟨fun x t ht => ?_, fun t => ⟨?_, ?_⟩⟩
  · obtain ⟨hdt, hdx⟩ := (heat_smooth f hf).2 x t ht
    rw [hdt, hdx]
    congr 1
    ext k
    rw [heatTerm_deriv_time, heatTerm_deriv2_space]
  · simp [heatSeries, heatTerm]
  · have hz : ∀ k : ℕ, heatTerm f (k + 1) π t = 0 := fun k => by
      rw [heatTerm, Real.sin_nat_mul_pi, mul_zero]
    simp [heatSeries, hz]

/-- The heat series tends to `f` in `L²(0, π)` as `t → 0⁺`. -/
@[blueprint "lem:heat-initial" (docstring := false)]
theorem heat_initial (f : ℝ → ℝ) (hf : MemLp f 2 (volume.restrict (Ioc 0 π))) :
    Tendsto (fun t => distL2 (heatSeries f · t) f) (𝓝[>] 0) (𝓝 0) := by
  sorry

/-- **Fourier's theorem.** The heat series of `f ∈ L²(0, π)` solves the heat problem. -/
@[blueprint "thm:fourier-heat" (docstring := false)]
theorem fourier_heat (f : ℝ → ℝ) (hf : MemLp f 2 (volume.restrict (Ioc 0 π))) :
    IsHeatSolution f (heatSeries f) := by
  obtain ⟨hsmooth, -⟩ := heat_smooth f hf
  obtain ⟨hpde, hbd⟩ := heat_pde f hf
  exact
    { continuousOn := hsmooth.continuousOn.mono (prod_mono (subset_univ _) le_rfl)
      contDiffOn := by
        simpa using (contDiffOn_infty.1 hsmooth 2).mono (prod_mono (subset_univ _) le_rfl)
      heat_eq := fun x _ t ht => hpde x t ht
      boundary := fun t _ => hbd t
      initial := heat_initial f hf }

/-- A solution can be replaced by any function that agrees with it for `t > 0`. -/
lemma IsHeatSolution.congr {f : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsHeatSolution f u)
    (huv : ∀ x, ∀ t > 0, u x t = v x t) : IsHeatSolution f v where
  continuousOn := h.continuousOn.congr fun p hp => (huv p.1 p.2 hp.2).symm
  contDiffOn := h.contDiffOn.congr fun p hp => (huv p.1 p.2 hp.2).symm
  heat_eq x hx t ht := by
    have ht' : (fun s => v x s) =ᶠ[𝓝 t] fun s => u x s :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs => (huv x s hs).symm
    rw [ht'.deriv_eq, show (fun y => v y t) = fun y => u y t from
      funext fun y => (huv y t ht).symm]
    exact h.heat_eq x hx t ht
  boundary t ht := by rw [← huv 0 t ht, ← huv π t ht]; exact h.boundary t ht
  initial := h.initial.congr' <| Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => by
    simp only [distL2]
    congr 1
    funext x
    rw [huv x t ht]

/-- A rod cooling from temperature `1`. -/
@[blueprint "thm:heat-square" (docstring := false)]
theorem heat_square :
    IsHeatSolution (fun _ => 1) fun x t =>
      ∑' k : ℕ, 4 / (π * (2 * k + 1)) * Real.exp (-((2 * k + 1 : ℝ) ^ 2 * t)) *
        Real.sin ((2 * k + 1) * x) := by
  refine (fourier_heat _ (memLp_const 1)).congr fun x t _ => ?_
  have hinj : Function.Injective fun k : ℕ => 2 * k := fun a b h => by simpa using h
  rw [heatSeries, ← hinj.tsum_eq]
  · refine tsum_congr fun k => ?_
    rw [heatTerm, sineCoeff_one, (squareCoeff_even_odd k).2]
    push_cast
    ring
  · intro k hk
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m, by ring⟩
    · exfalso
      apply hk
      show heatTerm _ (2 * m + 1 + 1) x t = 0
      rw [heatTerm, sineCoeff_one, show 2 * m + 1 + 1 = 2 * (m + 1) by ring,
        (squareCoeff_even_odd (m + 1)).1]
      simp

instance : Fact (0 < 2 * π) := ⟨by positivity⟩

/-- The ring series `u(x, t) = ∑ₙ f̂(n) e^{-n² t} eⁱⁿˣ` on a ring of length `2π`. -/
noncomputable def ringSeries (f : AddCircle (2 * π) → ℂ) (x : AddCircle (2 * π)) (t : ℝ) : ℂ :=
  ∑' n : ℤ, AddCircle.fourierCoeff f n * Complex.exp (-((n : ℂ) ^ 2 * t)) *
    AddCircle.fourier n x

/-- **Fourier's theorem for a ring** of length `2π`: the ring series solves the heat
equation for `t > 0` and tends to `f` in `L²` as `t → 0⁺`. -/
@[blueprint "thm:fourier-ring" (docstring := false)]
theorem fourier_ring (f : AddCircle (2 * π) → ℂ) (hf : MemLp f 2 AddCircle.haarAddCircle) :
    (∀ x : ℝ, ∀ t > 0, deriv (fun s => ringSeries f x s) t =
        iteratedDeriv 2 (fun y : ℝ => ringSeries f y t) x) ∧
      Tendsto (fun t => eLpNorm (fun x => ringSeries f x t - f x) 2 AddCircle.haarAddCircle)
        (𝓝[>] 0) (𝓝 0) := by
  sorry

end FourierFormal
