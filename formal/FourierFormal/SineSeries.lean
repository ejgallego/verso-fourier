import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import VersoBlueprint

/-!
# Sine series on `(0, π)`

The sine coefficients of a function on `(0, π)`, their relation to the Fourier
coefficients of its odd extension, and Parseval's identity for sine series.
-/

open Real MeasureTheory Set intervalIntegral
open scoped ComplexConjugate

namespace FourierFormal

set_option verso.blueprint.autoDeps true

/-- The `k`-th sine coefficient of `f` on `(0, π)`:
`b_k = (2 / π) ∫₀^π f(x) sin(kx) dx`. -/
@[blueprint "def:sine-coefficients" (docstring := false)]
noncomputable def sineCoeff (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  2 / π * ∫ x in (0 : ℝ)..π, f x * Real.sin (k * x)

/-- The sine moment `∫₀^π f(x) sin(nx) dx`, for an integer frequency `n`. -/
noncomputable def sineMoment (f : ℝ → ℝ) (n : ℤ) : ℝ :=
  ∫ x in (0 : ℝ)..π, f x * Real.sin (n * x)

lemma sineCoeff_eq (f : ℝ → ℝ) (k : ℕ) : sineCoeff f k = 2 / π * sineMoment f k := by
  simp [sineCoeff, sineMoment]

lemma sineMoment_neg (f : ℝ → ℝ) (n : ℤ) : sineMoment f (-n) = -sineMoment f n := by
  simp only [sineMoment, ← intervalIntegral.integral_neg]
  congr 1; ext x; push_cast; rw [neg_mul, Real.sin_neg]; ring

/-- The odd extension of `f` to `(-π, π]`. -/
noncomputable def oddExt (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 < x then f x else if x < 0 then -f (-x) else 0

lemma two_pi_sub : π - -π = 2 * π := by ring

/-- An integral over `(-π, π)` folds onto `(0, π)`. -/
lemma integral_neg_pi_pi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E)
    (hg : IntervalIntegrable g volume 0 π) (hgn : IntervalIntegrable (fun x => g (-x)) volume 0 π) :
    ∫ x in (-π)..π, g x = ∫ x in (0 : ℝ)..π, (g (-x) + g x) := by
  have hgm : IntervalIntegrable g volume (-π) 0 := by
    have := (IntervalIntegrable.iff_comp_neg (f := fun x => g (-x)) (a := 0) (b := π)).mp hgn
    simpa using this.symm
  rw [← integral_add_adjacent_intervals hgm hg, integral_add hgn hg]
  congr 1
  rw [integral_comp_neg]; simp

/-- The odd extension of a square-integrable function is square-integrable. -/
lemma memLp_oddExt (f : ℝ → ℝ) (hf : MemLp f 2 (volume.restrict (Ioc 0 π))) :
    MemLp (fun x => (oddExt f x : ℂ)) 2 (volume.restrict (Ioc (-π) π)) := by
  rw [← Ioc_union_Ioc_eq_Ioc (neg_nonpos.2 pi_pos.le) pi_pos.le,
    Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc]
  refine MemLp.add_measure ?_ ?_
  · have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
      (measurableSet_Ioc (a := (0 : ℝ)) (b := π))
    have hpre : (Neg.neg ⁻¹' Ioc (0 : ℝ) π) = Ico (-π) 0 := by
      rw [Set.neg_preimage, Set.neg_Ioc, neg_zero]
    rw [hpre] at hmp
    have hneg := hf.comp_measurePreserving hmp
    rw [Measure.restrict_congr_set (Ioo_ae_eq_Ico (μ := volume)).symm] at hneg
    rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume))]
    refine (hneg.neg.ofReal (K := ℂ)).ae_eq ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => ?_
    have h1 : ¬ (0 < x) := by linarith [hx.2]
    simp [oddExt, h1, hx.2]
  · refine (hf.ofReal (K := ℂ)).ae_eq ?_
    exact ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => by simp [oddExt, hx.1]

/-- The Fourier coefficients of the odd extension are sine integrals. -/
theorem fourierCoeffOn_oddExt (f : ℝ → ℝ) (hf : IntervalIntegrable f volume 0 π) (n : ℤ) :
    AddCircle.fourierCoeffOn (neg_lt_self pi_pos) (fun x => (oddExt f x : ℂ)) n =
      -(Complex.I / π) * (sineMoment f n : ℂ) := by
  rw [AddCircle.fourierCoeffOn_eq_integral, sineMoment]
  set g : ℝ → ℂ := fun x => AddCircle.fourier (-n) (x : AddCircle (π - -π)) • (oddExt f x : ℂ)
    with hg
  have hexp : ∀ x : ℝ, AddCircle.fourier (-n) (x : AddCircle (π - -π)) =
      Complex.exp (-((n * x : ℝ) : ℂ) * Complex.I) := by
    intro x
    rw [AddCircle.fourier_coe_apply]
    congr 1
    push_cast
    field_simp
    ring
  have hpos : ∀ x ∈ uIoc (0 : ℝ) π, g x = Complex.exp (-((n * x : ℝ) : ℂ) * Complex.I) * (f x : ℂ) := by
    intro x hx
    rw [uIoc_of_le pi_pos.le] at hx
    simp [g, hexp, oddExt, hx.1, smul_eq_mul]
  have hneg : ∀ x ∈ uIoc (0 : ℝ) π,
      g (-x) = -(Complex.exp (((n * x : ℝ) : ℂ) * Complex.I) * (f x : ℂ)) := by
    intro x hx
    rw [uIoc_of_le pi_pos.le] at hx
    have h1 : ¬ (0 < -x) := by linarith [hx.1]
    have h2 : -x < 0 := by linarith [hx.1]
    simp [g, hexp, oddExt, h1, h2, smul_eq_mul]
  have hfC : IntervalIntegrable (fun x => (f x : ℂ)) volume 0 π := ⟨hf.1.ofReal, hf.2.ofReal⟩
  have hI1 : IntervalIntegrable
      (fun x => Complex.exp (-((n * x : ℝ) : ℂ) * Complex.I) * (f x : ℂ)) volume 0 π :=
    hfC.continuousOn_mul (by fun_prop)
  have hI2 : IntervalIntegrable
      (fun x => -(Complex.exp (((n * x : ℝ) : ℂ) * Complex.I) * (f x : ℂ))) volume 0 π :=
    (hfC.continuousOn_mul (by fun_prop)).neg
  have hg0 : IntervalIntegrable g volume 0 π := hI1.congr (fun x hx => (hpos x hx).symm)
  have hgn : IntervalIntegrable (fun x => g (-x)) volume 0 π :=
    hI2.congr (fun x hx => (hneg x hx).symm)
  rw [integral_neg_pi_pi g hg0 hgn]
  have hsum : ∫ x in (0 : ℝ)..π, (g (-x) + g x) =
      ∫ x in (0 : ℝ)..π, (-2 * Complex.I) * ((f x * Real.sin (n * x) : ℝ) : ℂ) := by
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall fun x hx => ?_
    rw [hneg x hx, hpos x hx]
    have := Complex.two_sin ((n * x : ℝ) : ℂ)
    push_cast at this ⊢
    rw [← Complex.ofReal_intCast, ← Complex.ofReal_mul, ← Complex.ofReal_sin] at *
    linear_combination (Complex.I * (f x : ℂ)) * this +
      ((Complex.exp (-((n * x : ℝ) : ℂ) * Complex.I) - Complex.exp (((n * x : ℝ) : ℂ) * Complex.I)) *
        (f x : ℂ)) * Complex.I_sq
  rw [hsum, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, two_pi_sub]
  rw [Complex.real_smul]
  push_cast
  field_simp

/-- **Parseval's identity for sine series.** If `f ∈ L²(0, π)`, then
`∑_{k ≥ 1} b_k² = (2 / π) ∫₀^π f²`. -/
@[blueprint "lem:sine-parseval" (docstring := false)]
theorem sine_parseval (f : ℝ → ℝ) (hf : MemLp f 2 (volume.restrict (Ioc 0 π))) :
    HasSum (fun k : ℕ => sineCoeff f (k + 1) ^ 2) (2 / π * ∫ x in (0 : ℝ)..π, f x ^ 2) := by
  have hint : IntervalIntegrable f volume 0 π :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le pi_pos.le).2 (hf.integrable one_le_two)
  have hint2 : IntervalIntegrable (fun x => f x ^ 2) volume 0 π :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le pi_pos.le).2 hf.integrable_sq
  have H := AddCircle.hasSum_sq_fourierCoeffOn (neg_lt_self pi_pos) (memLp_oddExt f hf)
  simp_rw [fourierCoeffOn_oddExt f hint] at H
  have hnorm : ∀ n : ℤ, ‖-(Complex.I / π) * (sineMoment f n : ℂ)‖ ^ 2 =
      sineMoment f n ^ 2 / π ^ 2 := by
    intro n
    rw [norm_mul, norm_neg, norm_div, Complex.norm_I, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos pi_pos, mul_pow, sq_abs]
    ring
  have hrhs : (π - -π)⁻¹ • ∫ x in (-π)..π, ‖((oddExt f x : ℝ) : ℂ)‖ ^ 2 =
      1 / π * ∫ x in (0 : ℝ)..π, f x ^ 2 := by
    have hsq : ∀ x, ‖((oddExt f x : ℝ) : ℂ)‖ ^ 2 = oddExt f x ^ 2 := fun x => by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp_rw [hsq]
    have hpos : EqOn (fun x => f x ^ 2) (fun x => oddExt f x ^ 2) (uIoc 0 π) := by
      intro x hx
      rw [uIoc_of_le pi_pos.le] at hx
      simp [oddExt, hx.1]
    have hneg : EqOn (fun x => f x ^ 2) (fun x => oddExt f (-x) ^ 2) (uIoc 0 π) := by
      intro x hx
      rw [uIoc_of_le pi_pos.le] at hx
      have h1 : ¬ (0 < -x) := by linarith [hx.1]
      have h2 : -x < 0 := by linarith [hx.1]
      simp [oddExt, h1, h2]
    rw [integral_neg_pi_pi _ (hint2.congr hpos) (hint2.congr hneg)]
    have : ∫ x in (0 : ℝ)..π, (oddExt f (-x) ^ 2 + oddExt f x ^ 2) =
        ∫ x in (0 : ℝ)..π, 2 * f x ^ 2 := by
      apply intervalIntegral.integral_congr_ae
      refine Filter.Eventually.of_forall fun x hx => ?_
      have e1 := hpos hx
      have e2 := hneg hx
      simp only at e1 e2
      rw [← e1, ← e2]; ring
    rw [this, intervalIntegral.integral_const_mul, two_pi_sub, smul_eq_mul]
    field_simp
  simp_rw [hnorm] at H
  rw [hrhs] at H
  have H2 := (H.nat_add_neg).mul_left 2
  simp only [sineMoment_neg, neg_sq] at H2
  have hall : HasSum (fun k : ℕ => sineCoeff f k ^ 2) (2 / π * ∫ x in (0 : ℝ)..π, f x ^ 2) := by
    convert H2 using 1
    · ext k
      rw [sineCoeff_eq]
      field_simp
      ring
    · have : sineMoment f 0 = 0 := by simp [sineMoment]
      rw [this]
      field_simp
      ring
  rw [← hasSum_nat_add_iff' 1] at hall
  simpa [sineCoeff] using hall

/-- **Sine expansion.** If `f ∈ L²(0, π)`, then `f = ∑_{k ≥ 1} b_k sin (k x)` in
`L²(0, π)`. -/
@[blueprint "lem:sine-expansion" (docstring := false)]
theorem sine_expansion (f : ℝ → ℝ) (hf : MemLp f 2 (volume.restrict (Ioc 0 π))) :
    Filter.Tendsto (fun n : ℕ => eLpNorm (fun x => f x - ∑ k ∈ Finset.range n,
        sineCoeff f (k + 1) * Real.sin ((k + 1 : ℕ) * x)) 2 (volume.restrict (Ioc 0 π)))
      Filter.atTop (nhds 0) := by
  sorry

end FourierFormal
