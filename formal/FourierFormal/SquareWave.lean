import FourierFormal.SineSeries

/-!
# The square wave over the reals

The square wave, its sine coefficients in closed form, and the sum
`1 + 1/9 + 1/25 + ⋯ = π²/8` obtained from Parseval's identity.
-/

open Real MeasureTheory Set intervalIntegral

namespace FourierFormal

set_option verso.blueprint.autoDeps true

/-- The square wave `sq(x) = sgn(sin x)`. -/
@[blueprint "def:square-wave" (docstring := false)]
noncomputable def squareWave (x : ℝ) : ℝ := SignType.sign (Real.sin x)

/-- The sine coefficients `b_k` of the square wave. -/
@[blueprint "def:coefficients" (docstring := false)]
noncomputable def squareCoeff (k : ℕ) : ℝ := sineCoeff squareWave k

lemma integral_sin_nat_mul (k : ℕ) (hk : k ≠ 0) :
    ∫ x in (0 : ℝ)..π, Real.sin (k * x) = (1 - (-1) ^ k) / k := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.sin x) hk', integral_sin,
    mul_zero, Real.cos_zero, Real.cos_nat_mul_pi, smul_eq_mul]
  field_simp

/-- On `[0, π]`, multiplying `sin (k x)` by the square wave leaves it unchanged. -/
lemma squareWave_mul_sin (k : ℕ) {x : ℝ} (hx : x ∈ uIcc 0 π) :
    squareWave x * Real.sin (k * x) = Real.sin (k * x) := by
  rw [uIcc_of_le pi_pos.le] at hx
  rcases hx.1.eq_or_lt with h0 | h0
  · simp [← h0]
  rcases hx.2.eq_or_lt with hπ | hπ
  · rw [hπ, Real.sin_nat_mul_pi]; simp
  · have : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi h0 hπ
    simp [squareWave, sign_pos this]

/-- The closed form `b_k = c_k / (π k)`, where `c_k` is `4` for odd `k` and `0` otherwise. -/
@[blueprint "lem:square-coefficients" (docstring := false)]
theorem squareCoeff_eq (k : ℕ) :
    squareCoeff k = (if k % 2 = 1 then 4 else 0) / (π * k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [squareCoeff, sineCoeff]
  rw [squareCoeff, sineCoeff,
    intervalIntegral.integral_congr (fun x hx => squareWave_mul_sin k hx),
    integral_sin_nat_mul k hk.ne']
  rcases Nat.even_or_odd k with he | ho
  · rw [he.neg_one_pow, Nat.even_iff.1 he]; simp
  · rw [ho.neg_one_pow, Nat.odd_iff.1 ho]
    field_simp
    norm_num

/-- Only odd harmonics appear: `b_{2k} = 0` and `b_{2k+1} = 4 / (π (2k + 1))`. -/
@[blueprint "lem:even-vanish" (docstring := false)]
theorem squareCoeff_even_odd (k : ℕ) :
    squareCoeff (2 * k) = 0 ∧ squareCoeff (2 * k + 1) = 4 / (π * (2 * k + 1)) := by
  constructor
  · rw [squareCoeff_eq]; simp
  · rw [squareCoeff_eq]; push_cast; simp [Nat.add_mod]

/-- The sine coefficients of the constant `1` on `(0, π)` are those of the square wave. -/
@[blueprint "lem:constant-coefficients" (docstring := false)]
theorem sineCoeff_one (k : ℕ) : sineCoeff (fun _ => 1) k = squareCoeff k := by
  rw [squareCoeff, sineCoeff, sineCoeff,
    intervalIntegral.integral_congr (fun x hx => squareWave_mul_sin k hx)]
  simp

/-- **The odd Basel sum.** `∑_{k odd} 1 / k² = π² / 8`. -/
@[blueprint "cor:odd-basel" (docstring := false)]
theorem odd_basel : HasSum (fun k : ℕ => 1 / (2 * k + 1 : ℝ) ^ 2) (π ^ 2 / 8) := by
  have hP := sine_parseval (fun _ => (1 : ℝ)) (memLp_const 1)
  simp only [sineCoeff_one, one_pow, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    mul_one] at hP
  have h2 : 2 / π * π = 2 := by field_simp
  rw [h2] at hP
  -- Put the term for `k = 0`, which vanishes, back in front.
  have hall : HasSum (fun k : ℕ => squareCoeff k ^ 2) 2 := by
    rw [← hasSum_nat_add_iff' 1]
    simpa [squareCoeff_eq] using hP
  -- Keep only the odd indices: the even ones vanish.
  have hodd : HasSum (fun k : ℕ => squareCoeff (2 * k + 1) ^ 2) 2 := by
    have hinj : Function.Injective (fun k : ℕ => 2 * k + 1) := by
      intro a b h; simp only at h; omega
    refine (hinj.hasSum_iff fun n hn => ?_).2 hall
    obtain ⟨m, rfl⟩ : Even n := by
      rcases Nat.even_or_odd n with he | ⟨m, rfl⟩
      · exact he
      · exact absurd ⟨m, rfl⟩ hn
    simp [← two_mul, (squareCoeff_even_odd m).1]
  have hscaled := hodd.mul_left (π ^ 2 / 16)
  convert hscaled using 1
  · ext k
    rw [(squareCoeff_even_odd k).2]
    field_simp
    ring
  · ring

/-- The partial sum `S_n(x) = ∑_{k ≤ n} b_k sin (k x)`; only odd `k` contribute. -/
@[blueprint "def:partial-sum" (docstring := false)]
noncomputable def partialSum (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), squareCoeff k * Real.sin (k * x)

/-- Away from the jumps, the partial sums converge to the square wave. -/
@[blueprint "thm:fourier-square" (docstring := false)]
theorem partialSum_tendsto {x : ℝ} (hx : ∀ m : ℤ, x ≠ m * π) :
    Filter.Tendsto (fun n => partialSum n x) Filter.atTop (nhds (squareWave x)) := by
  sorry

end FourierFormal
