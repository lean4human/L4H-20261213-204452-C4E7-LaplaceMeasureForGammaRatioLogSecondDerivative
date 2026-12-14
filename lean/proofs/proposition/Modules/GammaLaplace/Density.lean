import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Tactic

open scoped BigOperators
open MeasureTheory

noncomputable def laplaceFactor (s c : ℝ) : ℝ := 1 / (Real.exp (s / c) - 1)

theorem laplaceFactor_den_pos {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    0 < Real.exp (s / c) - 1 := by
  exact sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hs hc))

theorem laplaceFactor_scale {s a b : ℝ} (hs : 0 < s) (ha : 0 < a) (hab : a ≤ b) :
    laplaceFactor s a ≤ (a / b) * laplaceFactor s b := by
  have hb := ha.trans_le hab
  have hw : a / b ≤ 1 := (div_le_one hb).mpr hab
  have hc := strictConvexOn_exp.convexOn.2
    (Set.mem_univ (s / a)) (Set.mem_univ (0 : ℝ))
    (div_nonneg ha.le hb.le) (sub_nonneg.mpr hw)
    (show a / b + (1 - a / b) = 1 by ring)
  have harg : (a / b) * (s / a) + (1 - a / b) * 0 = s / b := by
    simp only [mul_zero, add_zero]
    field_simp
  simp only [smul_eq_mul, harg, Real.exp_zero, mul_one] at hc
  have hcross : 1 * (Real.exp (s / b) - 1) ≤
      (a / b) * (Real.exp (s / a) - 1) := by linarith
  simpa only [laplaceFactor, mul_one_div] using
    (div_le_div_iff₀ (laplaceFactor_den_pos hs ha) (laplaceFactor_den_pos hs hb)).mpr hcross

theorem laplaceFactor_sum {ι : Type*} (I : Finset ι) (c : ι → ℝ)
    (hc : ∀ i ∈ I, 0 < c i) {s : ℝ} (hs : 0 < s) :
    (∑ i ∈ I, laplaceFactor s (c i)) ≤ laplaceFactor s (∑ i ∈ I, c i) := by
  classical
  by_cases hI : I.Nonempty
  · have hsum : 0 < ∑ i ∈ I, c i := Finset.sum_pos hc hI
    calc
      (∑ i ∈ I, laplaceFactor s (c i)) ≤
          ∑ i ∈ I, (c i / (∑ j ∈ I, c j)) * laplaceFactor s (∑ j ∈ I, c j) := by
        apply Finset.sum_le_sum
        intro i hi
        exact laplaceFactor_scale hs (hc i hi)
          (Finset.single_le_sum (fun j hj => (hc j hj).le) hi)
      _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_div, div_self hsum.ne', one_mul]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hI]
    simp [laplaceFactor]

noncomputable def gammaLaplaceDensity {m n : ℕ} (lam : Fin m → Fin n → ℝ)
    (α : Fin m → ℝ) (β : Fin n → ℝ) (ρ s : ℝ) : ℝ :=
  s * ((∑ i, laplaceFactor s (α i)) + (∑ j, laplaceFactor s (β j)) -
    ρ * ∑ i, ∑ j, laplaceFactor s (lam i j))

theorem gammaLaplaceDensity_nonneg {m n : ℕ} (lam : Fin m → Fin n → ℝ)
    (α : Fin m → ℝ) (β : Fin n → ℝ) (ρ s : ℝ)
    (hlam : ∀ i j, 0 < lam i j)
    (ha : ∀ i, α i = ∑ j, lam i j) (hb : ∀ j, β j = ∑ i, lam i j)
    (hρ : ρ ≤ 2) (hs : 0 < s) :
    0 ≤ gammaLaplaceDensity lam α β ρ s := by
  have hrow : (∑ i, ∑ j, laplaceFactor s (lam i j)) ≤ ∑ i, laplaceFactor s (α i) := by
    apply Finset.sum_le_sum
    intro i _
    rw [ha i]
    exact laplaceFactor_sum _ (lam i) (fun j _ => hlam i j) hs
  have hcol : (∑ i, ∑ j, laplaceFactor s (lam i j)) ≤ ∑ j, laplaceFactor s (β j) := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro j _
    rw [hb j]
    exact laplaceFactor_sum _ (fun i => lam i j) (fun i _ => hlam i j) hs
  have hentries : 0 ≤ ∑ i, ∑ j, laplaceFactor s (lam i j) := by
    exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
      div_nonneg zero_le_one (laplaceFactor_den_pos hs (hlam i j)).le))
  apply mul_nonneg hs.le
  linarith [mul_le_mul_of_nonneg_right hρ hentries]
