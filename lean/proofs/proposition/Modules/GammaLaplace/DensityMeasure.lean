import GammaLaplace.Density

open MeasureTheory Set Filter
open scoped BigOperators

theorem laplaceFactor_scaled_le {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    s * laplaceFactor s c ≤ c := by
  rw [laplaceFactor, mul_one_div, div_le_iff₀ (laplaceFactor_den_pos hs hc)]
  have h := Real.add_one_le_exp (s / c)
  have h' := (div_le_iff₀ hc).mp (show s / c ≤ Real.exp (s / c) - 1 by linarith)
  simpa only [mul_comm] using h'

theorem gammaLaplaceDensity_upper {m n : ℕ} (lam : Fin m → Fin n → ℝ)
    (α : Fin m → ℝ) (β : Fin n → ℝ) (ρ s : ℝ)
    (hlam : ∀ i j, 0 < lam i j) (ha : ∀ i, 0 < α i) (hb : ∀ j, 0 < β j)
    (hs : 0 < s) :
    gammaLaplaceDensity lam α β ρ s ≤
      (∑ i, α i) + (∑ j, β j) + |ρ| * (∑ i, ∑ j, lam i j) := by
  have hrow : s * (∑ i, laplaceFactor s (α i)) ≤ ∑ i, α i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => laplaceFactor_scaled_le hs (ha i)
  have hcol : s * (∑ j, laplaceFactor s (β j)) ≤ ∑ j, β j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => laplaceFactor_scaled_le hs (hb j)
  have hentries : s * (∑ i, ∑ j, laplaceFactor s (lam i j)) ≤ ∑ i, ∑ j, lam i j := by
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      laplaceFactor_scaled_le hs (hlam i j)
  have hpos : 0 ≤ s * (∑ i, ∑ j, laplaceFactor s (lam i j)) := by
    refine mul_nonneg hs.le (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
    exact div_nonneg zero_le_one (laplaceFactor_den_pos hs (hlam i j)).le
  have hρ := (mul_le_mul_of_nonneg_right (neg_le_abs ρ) hpos).trans
    (mul_le_mul_of_nonneg_left hentries (abs_nonneg _))
  unfold gammaLaplaceDensity
  linarith only [hrow, hcol, hρ]

theorem laplace_measure_support (D : ℝ → ℝ) :
    ((volume.restrict (Ioi (0 : ℝ))).withDensity (fun s => ENNReal.ofReal (D s))) (Iic 0) = 0 := by
  have hd : Disjoint (Iic (0 : ℝ)) (Ioi 0) :=
    Set.disjoint_left.mpr (fun _ h₁ h₂ => (not_lt_of_ge (mem_Iic.mp h₁)) (mem_Ioi.mp h₂))
  rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    hd.inter_eq]
  simp

theorem laplace_measure_integrable (D : ℝ → ℝ) (hD : Measurable D)
    (C t : ℝ) (ht : 0 < t) (hC : ∀ s > 0, D s ≤ C) :
    Integrable (fun s : ℝ => Real.exp (-(t * s)))
      ((volume.restrict (Ioi (0 : ℝ))).withDensity (fun s => ENNReal.ofReal (D s))) := by
  have hm : Measurable (fun s => ENNReal.ofReal (D s)) := hD.ennreal_ofReal
  apply (integrable_withDensity_iff_integrable_smul₀' hm.aemeasurable (by simp)).mpr
  have he : Integrable (fun s : ℝ => Real.exp (-(t * s))) (volume.restrict (Ioi (0 : ℝ))) := by
    change IntegrableOn (fun s : ℝ => Real.exp (-(t * s))) (Ioi 0) volume
    simpa only [neg_mul] using exp_neg_integrableOn_Ioi 0 ht
  have hmajor := he.const_mul (max C 0)
  apply hmajor.mono
  · exact ((hm.ennreal_toReal).smul (by fun_prop)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
    have hc : (ENNReal.ofReal (D s)).toReal ≤ max C 0 := by
      rw [ENNReal.toReal_ofReal']
      exact max_le_max_right 0 (hC s hs)
    simp only [smul_eq_mul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le),
      abs_of_nonneg (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
