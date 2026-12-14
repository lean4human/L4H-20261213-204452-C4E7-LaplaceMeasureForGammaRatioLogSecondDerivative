import GammaLaplace.Density
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Set MeasureTheory
open scoped BigOperators

private theorem expLinear_integrable (r : ℝ) (hr : 0 < r) :
    IntegrableOn (fun s : ℝ => s * Real.exp (-(r * s))) (Ioi 0) := by
  have h : IntegrableOn (fun s : ℝ => Real.exp (-(r / 2) * s)) (Ioi 0) :=
    exp_neg_integrableOn_Ioi _ (half_pos hr)
  apply (h.const_mul (2 / r)).mono
  · exact (by fun_prop : Continuous (fun s : ℝ => s * Real.exp (-(r * s)))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
    have hsc : 0 ≤ s := (show 0 < s from hs).le
    have hcr : 0 ≤ (2 : ℝ) / r := by positivity
    rw [Real.norm_of_nonneg (mul_nonneg hsc (Real.exp_pos _).le),
      Real.norm_of_nonneg (mul_nonneg hcr (Real.exp_pos _).le)]
    have hx : s ≤ (2 / r) * Real.exp (r / 2 * s) := by
      have hexp : r / 2 * s ≤ Real.exp (r / 2 * s) :=
        le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _)
      have hh := mul_le_mul_of_nonneg_left hexp hcr
      have he : (2 / r) * (r / 2 * s) = s := by field_simp
      rwa [he] at hh
    calc
      s * Real.exp (-(r * s)) ≤ ((2 / r) * Real.exp (r / 2 * s)) * Real.exp (-(r * s)) :=
        mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le
      _ = (2 / r) * Real.exp (-(r / 2) * s) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

private theorem expLinear_integral (r : ℝ) (hr : 0 < r) :
    (∫ s : ℝ in Ioi (0 : ℝ), s * Real.exp (-(r * s))) = 1 / r ^ 2 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) hr
  have htwo : Real.Gamma 2 = 1 := by simpa using Real.Gamma_nat_eq_factorial 1
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_two, htwo, mul_one, div_pow, one_pow] at h
  simpa only [Real.rpow_one] using h

private theorem expLinear_series (c t s : ℝ) (hc : 0 < c) (hs : 0 < s) :
    (∑' k : ℕ, s * Real.exp (-((t + ((k : ℝ) + 1) / c) * s))) =
      (s * Real.exp (-(t * s))) * laplaceFactor s c := by
  let q := Real.exp (-(s / c))
  have hqpos : 0 < q := Real.exp_pos _
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos hs hc))
  have hden : Real.exp (s / c) - 1 ≠ 0 := (laplaceFactor_den_pos hs hc).ne'
  have hqeq : q * (1 - q)⁻¹ = laplaceFactor s c := by
    dsimp only [q, laplaceFactor]
    rw [Real.exp_neg]
    field_simp [hden, (Real.exp_pos (s / c)).ne']
  calc
    (∑' k : ℕ, s * Real.exp (-((t + ((k : ℝ) + 1) / c) * s))) =
        ∑' k : ℕ, (s * Real.exp (-(t * s)) * q) * q ^ k := by
      apply tsum_congr
      intro k
      rw [mul_assoc, ← pow_succ', show q ^ (k + 1) =
        Real.exp (((k : ℝ) + 1) * -(s / c)) by
          rw [← Real.exp_nat_mul, Nat.cast_succ]]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ = _ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hqpos.le hq, mul_assoc, hqeq]

theorem scalarLaplaceKernel (c t : ℝ) (hc : 0 < c) (ht : 0 < t) :
    (∫ s : ℝ in Ioi (0 : ℝ), s * Real.exp (-(t * s)) * laplaceFactor s c) =
      c ^ 2 * ∑' k : ℕ, 1 / (1 + c * t + k) ^ 2 := by
  let r (k : ℕ) := t + ((k : ℝ) + 1) / c
  have hr (k : ℕ) : 0 < r k := by dsimp [r]; positivity
  have hrate (k : ℕ) :
      1 / (r k) ^ 2 = c ^ 2 * (1 / (1 + c * t + k) ^ 2) := by
    have h : r k = (1 + c * t + k) / c := by
      dsimp only [r]
      field_simp
      ring
    rw [h, div_pow, one_div_div]
    ring
  have hsum : Summable (fun k : ℕ => 1 / (r k) ^ 2) := by
    have h := (Real.summable_one_div_nat_add_rpow (1 + c * t) 2).mpr (by norm_num)
    refine ((h.congr (fun k => ?_)).mul_left (c ^ 2)).congr (fun k => (hrate k).symm)
    rw [abs_of_pos (show 0 < (k : ℝ) + (1 + c * t) by positivity), Real.rpow_two, add_comm]
  have hnorm (k : ℕ) :
      (∫ s : ℝ in Ioi (0 : ℝ), ‖s * Real.exp (-(r k * s))‖) = 1 / (r k) ^ 2 := by
    rw [← expLinear_integral _ (hr k)]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    exact Real.norm_of_nonneg (mul_nonneg (show 0 ≤ s from le_of_lt hs) (Real.exp_pos _).le)
  have hi := integral_tsum_of_summable_integral_norm
    (μ := volume.restrict (Ioi (0 : ℝ))) (fun k => expLinear_integrable _ (hr k))
    (hsum.congr fun k => (hnorm k).symm)
  calc
    _ = ∫ s : ℝ in Ioi (0 : ℝ), ∑' k : ℕ, s * Real.exp (-(r k * s)) := by
      exact setIntegral_congr_fun measurableSet_Ioi fun s hs => (expLinear_series c t s hc hs).symm
    _ = ∑' k : ℕ, ∫ s : ℝ in Ioi (0 : ℝ), s * Real.exp (-(r k * s)) := hi.symm
    _ = _ := by
      simp only [expLinear_integral _ (hr _), hrate, tsum_mul_left]
