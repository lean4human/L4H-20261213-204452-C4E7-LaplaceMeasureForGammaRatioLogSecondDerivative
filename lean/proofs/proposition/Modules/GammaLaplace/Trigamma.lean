import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

open Set Filter
open scoped Topology BigOperators

private theorem differentiable_logGamma {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (Real.log ∘ Real.Gamma) x :=
  (Real.differentiableAt_Gamma (fun n => ne_of_gt (by linarith [Nat.cast_nonneg (α := ℝ) n]))).log
    (Real.Gamma_pos_of_pos hx).ne'

private theorem logGamma_add_one {x : ℝ} (hx : 0 < x) :
    Real.log (Real.Gamma (x + 1)) = Real.log (Real.Gamma x) + Real.log x := by
  rw [Real.Gamma_add_one hx.ne', Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne', add_comm]

private noncomputable def realPsi (x : ℝ) : ℝ := deriv (Real.log ∘ Real.Gamma) x

private theorem realPsi_add_one {x : ℝ} (hx : 0 < x) :
    realPsi (x + 1) = realPsi x + 1 / x := by
  have h1 : HasDerivAt (fun y : ℝ => Real.log (Real.Gamma (y + 1))) (realPsi (x + 1)) x := by
    have hshift : HasDerivAt (fun y : ℝ => y + 1) 1 x :=
      (hasDerivAt_id x).add_const 1
    simpa only [realPsi, Function.comp_def, mul_one] using
      (differentiable_logGamma (show 0 < x + 1 by linarith)).hasDerivAt.comp x hshift
  have h2 : HasDerivAt (fun y : ℝ => Real.log (Real.Gamma y) + Real.log y)
      (realPsi x + 1 / x) x := by
    change HasDerivAt ((Real.log ∘ Real.Gamma) + Real.log) (realPsi x + 1 / x) x
    simpa only [realPsi, one_div] using
      (differentiable_logGamma hx).hasDerivAt.add (Real.hasDerivAt_log hx.ne')
  have he : (fun y : ℝ => Real.log (Real.Gamma (y + 1))) =ᶠ[𝓝 x]
      (fun y => Real.log (Real.Gamma y) + Real.log y) := by
    have hn : ∀ᶠ y in 𝓝 x, y ∈ Ioi (0 : ℝ) := isOpen_Ioi.mem_nhds (mem_Ioi.mpr hx)
    exact hn.mono fun _ hy => logGamma_add_one hy
  exact h1.unique (h2.congr_of_eventuallyEq he)

private theorem realPsi_add_nat {x : ℝ} (hx : 0 < x) (n : ℕ) :
    realPsi (x + n) = realPsi x + ∑ k ∈ Finset.range n, 1 / (x + k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, realPsi_add_one (by positivity), ih,
      Finset.sum_range_succ, add_assoc]

private theorem realPsi_monotone : MonotoneOn realPsi (Ioi 0) :=
  Real.convexOn_log_Gamma.monotoneOn_deriv (fun _ hx => differentiable_logGamma hx)

private theorem realPsi_diff_shift {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => realPsi (x + n) - realPsi (1 + n)) atTop (𝓝 0) := by
  let a := min x 1
  let k := ⌈max x 1 - a⌉₊
  have ha : 0 < a := lt_min hx zero_lt_one
  have hlowx (n : ℕ) : a + n ≤ x + n := add_le_add (min_le_left x 1) le_rfl
  have hlow1 (n : ℕ) : a + n ≤ 1 + n := add_le_add (min_le_right x 1) le_rfl
  have hupper : max x 1 ≤ a + k := by
    linarith [Nat.le_ceil (max x 1 - a)]
  have hbound (n : ℕ) :
      |realPsi (x + n) - realPsi (1 + n)| ≤ (k : ℝ) / (a + n) := by
    have han : 0 < a + (n : ℝ) := by positivity
    have hx' : 0 < x + (n : ℝ) := by positivity
    have h1' : 0 < (1 : ℝ) + n := by positivity
    have hub : 0 < a + (n : ℝ) + k := by positivity
    have hu₁ : (1 : ℝ) + n ≤ a + n + k := by linarith [le_max_right x 1]
    have hux : x + n ≤ a + n + k := by linarith [le_max_left x 1]
    have hincr : realPsi (a + n + k) - realPsi (a + n) ≤ (k : ℝ) / (a + n) := by
      rw [realPsi_add_nat han k, add_sub_cancel_left]
      calc
        (∑ j ∈ Finset.range k, 1 / (a + n + j)) ≤
            ∑ _ ∈ Finset.range k, 1 / (a + n) := by
          apply Finset.sum_le_sum
          intro j _
          exact one_div_le_one_div_of_le han (le_add_of_nonneg_right (Nat.cast_nonneg j))
        _ = _ := by simp [div_eq_mul_inv]
    have hlx := realPsi_monotone han hx' (hlowx n)
    have hl₁ := realPsi_monotone han h1' (hlow1 n)
    have hux' := realPsi_monotone hx' hub hux
    have hu₁' := realPsi_monotone h1' hub hu₁
    rw [abs_le]
    constructor <;> linarith
  have hden : Tendsto (fun n : ℕ => a + (n : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left atTop a tendsto_natCast_atTop_atTop
  have hmajor : Tendsto (fun n : ℕ => (k : ℝ) / (a + n)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using (tendsto_inv_atTop_zero.comp hden).const_mul (k : ℝ)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by simpa only [Real.norm_eq_abs] using hbound n)
    hmajor

private theorem realPsi_series_tendsto {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => realPsi 1 +
      ∑ k ∈ Finset.range n, (1 / ((1 : ℝ) + k) - 1 / (x + k))) atTop (𝓝 (realPsi x)) := by
  have h : Tendsto (fun n : ℕ => realPsi x - (realPsi (x + n) - realPsi (1 + n)))
      atTop (𝓝 (realPsi x)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := realPsi x)).sub (realPsi_diff_shift hx)
  refine h.congr fun n => ?_
  rw [realPsi_add_nat hx, realPsi_add_nat zero_lt_one, Finset.sum_sub_distrib]
  ring

theorem hasDerivAt_logGamma_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv (Real.log ∘ Real.Gamma)) (∑' n : ℕ, 1 / (x + n) ^ 2) x := by
  let a := x / 2
  have ha : 0 < a := half_pos hx
  have hsum : Summable (fun n : ℕ => 1 / (a + n) ^ 2) := by
    refine ((Real.summable_one_div_nat_add_rpow a 2).mpr (by norm_num)).congr fun n => ?_
    rw [abs_of_pos (show 0 < (n : ℝ) + a by positivity), Real.rpow_two, add_comm]
  have hu : TendstoUniformlyOn
      (fun N : ℕ => fun y : ℝ => ∑ n ∈ Finset.range N, 1 / (y + n) ^ 2)
      (fun y : ℝ => ∑' n : ℕ, 1 / (y + n) ^ 2) atTop (Ioi a) := by
    refine tendstoUniformlyOn_tsum_nat hsum (fun n y hy => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le (by positivity : 0 < (a + n) ^ 2)
      (pow_le_pow_left₀ (by positivity) (add_le_add hy.le le_rfl) 2)
  have hd (N : ℕ) (y : ℝ) (hy : y ∈ Ioi a) :
      HasDerivAt (fun z : ℝ => realPsi 1 +
        ∑ k ∈ Finset.range N, (1 / ((1 : ℝ) + k) - 1 / (z + k)))
        (∑ k ∈ Finset.range N, 1 / (y + k) ^ 2) y := by
    apply HasDerivAt.const_add
    apply HasDerivAt.fun_sum
    intro k _
    have hshift : HasDerivAt (fun z : ℝ => z + k) 1 y := (hasDerivAt_id y).add_const _
    have hk : y + (k : ℝ) ≠ 0 := (add_pos_of_pos_of_nonneg (ha.trans hy) (Nat.cast_nonneg _)).ne'
    simpa only [Pi.inv_apply, one_div, neg_div, neg_neg] using
      (hshift.inv hk).const_sub (1 / ((1 : ℝ) + k))
  exact hasDerivAt_of_tendstoUniformlyOn isOpen_Ioi hu (Eventually.of_forall hd)
    (fun y hy => realPsi_series_tendsto (ha.trans hy)) (show x ∈ Ioi a from half_lt_self hx)
