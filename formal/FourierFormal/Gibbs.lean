import FourierFormal.SquareWave

/-!
# The Gibbs phenomenon

The sine integral, the integral form of the partial sums, the location and limit of
their first peak, and the numerical value of the overshoot.
-/

open Real MeasureTheory Set Filter Topology

namespace FourierFormal

set_option verso.blueprint.autoDeps true

/-- The sine integral `Si(x) = ∫₀^x sin t / t dt`. -/
@[blueprint "def:sine-integral" (docstring := false)]
noncomputable def sineIntegral (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, Real.sin t / t

/-- `S_{2m-1}(x) = (2/π) ∫₀^x sin (2mt) / sin t dt` on `(0, π)`. -/
@[blueprint "lem:partial-sum-integral" (docstring := false)]
theorem partialSum_eq_integral {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : x ∈ Ioo 0 π) :
    partialSum (2 * m - 1) x =
      2 / π * ∫ t in (0 : ℝ)..x, Real.sin (2 * m * t) / Real.sin t := by
  sorry

/-- On `(0, π)`, `S_{2m-1}` attains its maximum at `π / (2m)`. -/
@[blueprint "lem:first-peak" (docstring := false)]
theorem first_peak {m : ℕ} (hm : 1 ≤ m) :
    IsMaxOn (partialSum (2 * m - 1)) (Ioo 0 π) (π / (2 * m)) := by
  sorry

/-- The height of the first peak tends to `(2/π) Si(π)`. -/
@[blueprint "lem:peak-limit" (docstring := false)]
theorem peak_limit :
    Tendsto (fun m : ℕ => partialSum (2 * m - 1) (π / (2 * m))) atTop
      (𝓝 (2 / π * sineIntegral π)) := by
  sorry

/-- `1.85193 < Si(π) < 1.85195`, so `1.17897 < (2/π) Si(π) < 1.17899`. -/
@[blueprint "lem:si-pi-bound" (docstring := false)]
theorem sineIntegral_pi_bounds :
    1.85193 < sineIntegral π ∧ sineIntegral π < 1.85195 ∧
      1.17897 < 2 / π * sineIntegral π ∧ 2 / π * sineIntegral π < 1.17899 := by
  sorry

/-- `S_{2j+2} = S_{2j+1}`, since even harmonics vanish. -/
lemma partialSum_two_mul_add_two (j : ℕ) : partialSum (2 * j + 2) = partialSum (2 * j + 1) := by
  funext x
  have h0 : squareCoeff (2 * j + 1 + 1) = 0 := by
    rw [show 2 * j + 1 + 1 = 2 * (j + 1) by ring]
    exact (squareCoeff_even_odd (j + 1)).1
  rw [partialSum, partialSum, show 2 * j + 2 + 1 = 2 * j + 1 + 1 + 1 by ring,
    Finset.sum_range_succ, h0, zero_mul, add_zero]

/-- The supremum of `S_{2m-1}` on `(0, π)` is the height of its first peak. -/
lemma sSup_partialSum {m : ℕ} (hm : 1 ≤ m) :
    sSup (partialSum (2 * m - 1) '' Ioo 0 π) = partialSum (2 * m - 1) (π / (2 * m)) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmem : π / (2 * m) ∈ Ioo 0 π := by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [pi_pos]
  refine IsGreatest.csSup_eq ⟨mem_image_of_mem _ hmem, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact isMaxOn_iff.mp (first_peak hm) y hy

/-- **The Gibbs phenomenon.** The maximum of `S_n` on `(0, π)` tends to `(2/π) Si(π)`. -/
@[blueprint "thm:gibbs" (docstring := false)]
theorem gibbs :
    Tendsto (fun n : ℕ => sSup (partialSum n '' Ioo 0 π)) atTop
      (𝓝 (2 / π * sineIntegral π)) := by
  have key : ∀ n ≥ 1, sSup (partialSum n '' Ioo 0 π) =
      partialSum (2 * ((n + 1) / 2) - 1) (π / (2 * (((n + 1) / 2 : ℕ) : ℝ))) := by
    intro n hn
    rw [← sSup_partialSum (by omega)]
    rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [show 2 * (i + 1) = 2 * i + 2 by ring, partialSum_two_mul_add_two,
        show 2 * ((2 * i + 2 + 1) / 2) - 1 = 2 * i + 1 by omega]
    · rw [show 2 * ((2 * j + 1 + 1) / 2) - 1 = 2 * j + 1 by omega]
  have hlim : Tendsto (fun n : ℕ => (n + 1) / 2) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨2 * b, fun n hn => by omega⟩
  exact (peak_limit.comp hlim).congr'
    (eventually_atTop.2 ⟨1, fun n hn => (key n hn).symm⟩)

end FourierFormal
