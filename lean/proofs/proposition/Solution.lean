import Target
import GammaLaplace.DensityMeasure
import GammaLaplace.ScalarLaplace
import GammaLaplace.Trigamma

open MeasureTheory Set Filter
open scoped Topology BigOperators

private noncomputable def gammaRatio {m n : ℕ} (lam : Fin m → Fin n → ℝ)
    (α : Fin m → ℝ) (β : Fin n → ℝ) (ρ t : ℝ) : ℝ :=
  ((∏ i, Real.Gamma (1 + α i * t)) * (∏ j, Real.Gamma (1 + β j * t))) /
    Real.rpow (∏ i, ∏ j, Real.Gamma (1 + lam i j * t)) ρ

private noncomputable def gammaCombination {m n : ℕ} (lam : Fin m → Fin n → ℝ)
    (α : Fin m → ℝ) (β : Fin n → ℝ) (ρ : ℝ) (F : ℝ → ℝ) : ℝ :=
  (∑ i, F (α i)) + (∑ j, F (β j)) - ρ * ∑ i, ∑ j, F (lam i j)

private theorem gammaRatio_log {m n : ℕ} (lam : Fin m → Fin n → ℝ)
    (α : Fin m → ℝ) (β : Fin n → ℝ) (ρ t : ℝ) (ht : 0 < t)
    (hlam : ∀ i j, 0 < lam i j) (ha : ∀ i, 0 < α i) (hb : ∀ j, 0 < β j) :
    Real.log (gammaRatio lam α β ρ t) =
      gammaCombination lam α β ρ (fun c => Real.log (Real.Gamma (1 + c * t))) := by
  have hp (c : ℝ) (hc : 0 < c) : 0 < Real.Gamma (1 + c * t) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hprod (i : Fin m) : 0 < ∏ j, Real.Gamma (1 + lam i j * t) :=
    Finset.prod_pos (fun j _ => hp _ (hlam i j))
  have hentries : 0 < ∏ i, ∏ j, Real.Gamma (1 + lam i j * t) :=
    Finset.prod_pos (fun i _ => hprod i)
  have hrow : 0 < ∏ i, Real.Gamma (1 + α i * t) :=
    Finset.prod_pos (fun i _ => hp _ (ha i))
  have hcol : 0 < ∏ j, Real.Gamma (1 + β j * t) :=
    Finset.prod_pos (fun j _ => hp _ (hb j))
  rw [gammaRatio, gammaCombination, Real.rpow_eq_pow, Real.log_div (mul_pos hrow hcol).ne'
      (Real.rpow_pos_of_pos hentries _).ne', Real.log_mul hrow.ne' hcol.ne', Real.log_rpow hentries,
    Real.log_prod (fun i _ => (hp _ (ha i)).ne'), Real.log_prod (fun j _ => (hp _ (hb j)).ne'),
    Real.log_prod (fun i _ => (hprod i).ne')]
  simp_rw [Real.log_prod (fun j _ => (hp _ (hlam _ j)).ne')]

private theorem gammaCombination_hasDerivAt {m n : ℕ} (lam : Fin m → Fin n → ℝ)
    (α : Fin m → ℝ) (β : Fin n → ℝ) (ρ t : ℝ)
    (hlam : ∀ i j, 0 < lam i j) (ha : ∀ i, 0 < α i) (hb : ∀ j, 0 < β j)
    (F : ℝ → ℝ → ℝ) (F' : ℝ → ℝ) (hF : ∀ c > 0, HasDerivAt (F c) (F' c) t) :
    HasDerivAt (fun x => gammaCombination lam α β ρ (fun c => F c x))
      (gammaCombination lam α β ρ F') t := by
  unfold gammaCombination
  refine HasDerivAt.sub (HasDerivAt.add ?_ ?_) (HasDerivAt.const_mul ρ ?_)
  · exact HasDerivAt.fun_sum (fun i _ => hF _ (ha i))
  · exact HasDerivAt.fun_sum (fun j _ => hF _ (hb j))
  · exact HasDerivAt.fun_sum (fun i _ => HasDerivAt.fun_sum (fun j _ => hF _ (hlam i j)))

private noncomputable def gammaFirstDerivative (c t : ℝ) : ℝ :=
  c * deriv (Real.log ∘ Real.Gamma) (1 + c * t)

private noncomputable def gammaSecondDerivative (c t : ℝ) : ℝ :=
  c ^ 2 * ∑' k : ℕ, 1 / (1 + c * t + k) ^ 2

private theorem affine_hasDerivAt (c t : ℝ) :
    HasDerivAt (fun x : ℝ => 1 + c * x) c t := by
  simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul c).const_add 1

private theorem gammaRatio_secondDeriv {m n : ℕ} (lam : Fin m → Fin n → ℝ)
    (α : Fin m → ℝ) (β : Fin n → ℝ) (ρ t : ℝ) (ht : 0 < t)
    (hlam : ∀ i j, 0 < lam i j) (ha : ∀ i, 0 < α i) (hb : ∀ j, 0 < β j) :
    iteratedDeriv 2 (fun x => Real.log (gammaRatio lam α β ρ x)) t =
      gammaCombination lam α β ρ (fun c => gammaSecondDerivative c t) := by
  have hfirst {u : ℝ} (hu : 0 < u) :
      deriv (fun x => Real.log (gammaRatio lam α β ρ x)) u =
        gammaCombination lam α β ρ (fun c => gammaFirstDerivative c u) := by
    have hterm (c : ℝ) (hc : 0 < c) :
        HasDerivAt (fun x => Real.log (Real.Gamma (1 + c * x))) (gammaFirstDerivative c u) u := by
      have hpos : 0 < 1 + c * u := by positivity
      have hd : DifferentiableAt ℝ (Real.log ∘ Real.Gamma) (1 + c * u) :=
        (Real.differentiableAt_Gamma
          (fun n => ne_of_gt (by linarith [Nat.cast_nonneg (α := ℝ) n]))).log
          (Real.Gamma_pos_of_pos hpos).ne'
      simpa only [gammaFirstDerivative, Function.comp_def, mul_comm] using
        hd.hasDerivAt.comp u (affine_hasDerivAt c u)
    have hd := gammaCombination_hasDerivAt lam α β ρ u hlam ha hb _ _ hterm
    have he : (fun x => Real.log (gammaRatio lam α β ρ x)) =ᶠ[𝓝 u]
        (fun x => gammaCombination lam α β ρ (fun c => Real.log (Real.Gamma (1 + c * x)))) := by
      have hn : ∀ᶠ x in 𝓝 u, x ∈ Ioi (0 : ℝ) := isOpen_Ioi.mem_nhds (mem_Ioi.mpr hu)
      exact hn.mono fun x hx => gammaRatio_log lam α β ρ x hx hlam ha hb
    exact (hd.congr_of_eventuallyEq he).deriv
  have hterm (c : ℝ) (hc : 0 < c) :
      HasDerivAt (gammaFirstDerivative c) (gammaSecondDerivative c t) t := by
    have hd := (hasDerivAt_logGamma_deriv (show 0 < 1 + c * t by positivity)).comp t
      (affine_hasDerivAt c t)
    have h := hd.const_mul c
    convert h using 1
    · rfl
    · unfold gammaSecondDerivative
      ring
  have hd := gammaCombination_hasDerivAt lam α β ρ t hlam ha hb _ _ hterm
  have he : deriv (fun x => Real.log (gammaRatio lam α β ρ x)) =ᶠ[𝓝 t]
      (fun x => gammaCombination lam α β ρ (fun c => gammaFirstDerivative c x)) := by
    have hn : ∀ᶠ x in 𝓝 t, x ∈ Ioi (0 : ℝ) := isOpen_Ioi.mem_nhds (mem_Ioi.mpr ht)
    exact hn.mono fun _ hx => hfirst hx
  rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
  exact (hd.congr_of_eventuallyEq he).deriv

private noncomputable def gammaLaplaceTerm (c t s : ℝ) : ℝ :=
  s * Real.exp (-(t * s)) * laplaceFactor s c

private theorem gammaLaplaceTerm_integrable (c t : ℝ) (hc : 0 < c) (ht : 0 < t) :
    Integrable (gammaLaplaceTerm c t) (volume.restrict (Ioi (0 : ℝ))) := by
  have he : Integrable (fun s : ℝ => Real.exp (-(t * s))) (volume.restrict (Ioi (0 : ℝ))) := by
    change IntegrableOn (fun s : ℝ => Real.exp (-(t * s))) (Ioi 0) volume
    simpa only [neg_mul] using exp_neg_integrableOn_Ioi 0 ht
  apply (he.const_mul c).mono
  · unfold gammaLaplaceTerm laplaceFactor
    exact (by fun_prop : Measurable _).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
    have hs' : 0 < s := hs
    have hfac := div_nonneg zero_le_one (laplaceFactor_den_pos hs' hc).le
    have hterm : 0 ≤ s * Real.exp (-(t * s)) * laplaceFactor s c :=
      mul_nonneg (mul_nonneg hs'.le (Real.exp_pos _).le) hfac
    rw [Real.norm_eq_abs, gammaLaplaceTerm, abs_of_nonneg hterm,
      Real.norm_of_nonneg (mul_nonneg hc.le (Real.exp_pos _).le), mul_right_comm]
    exact mul_le_mul_of_nonneg_right (laplaceFactor_scaled_le hs' hc) (Real.exp_pos _).le

private theorem gammaLaplaceCombination_integral {m n : ℕ} (lam : Fin m → Fin n → ℝ)
    (α : Fin m → ℝ) (β : Fin n → ℝ) (ρ t : ℝ) (ht : 0 < t)
    (hlam : ∀ i j, 0 < lam i j) (ha : ∀ i, 0 < α i) (hb : ∀ j, 0 < β j) :
    (∫ s : ℝ in Ioi (0 : ℝ),
      gammaCombination lam α β ρ (fun c => gammaLaplaceTerm c t s)) =
      gammaCombination lam α β ρ (fun c => gammaSecondDerivative c t) := by
  have row (i : Fin m) := gammaLaplaceTerm_integrable _ t (ha i) ht
  have col (j : Fin n) := gammaLaplaceTerm_integrable _ t (hb j) ht
  have entry (i : Fin m) (j : Fin n) := gammaLaplaceTerm_integrable _ t (hlam i j) ht
  have rowSum : Integrable (fun s => ∑ i, gammaLaplaceTerm (α i) t s)
      (volume.restrict (Ioi (0 : ℝ))) := integrable_finsetSum _ (fun i _ => row i)
  have colSum : Integrable (fun s => ∑ j, gammaLaplaceTerm (β j) t s)
      (volume.restrict (Ioi (0 : ℝ))) := integrable_finsetSum _ (fun j _ => col j)
  have entryRow (i : Fin m) : Integrable (fun s => ∑ j, gammaLaplaceTerm (lam i j) t s)
      (volume.restrict (Ioi (0 : ℝ))) := integrable_finsetSum _ (fun j _ => entry i j)
  have entrySum : Integrable (fun s => ∑ i, ∑ j, gammaLaplaceTerm (lam i j) t s)
      (volume.restrict (Ioi (0 : ℝ))) := integrable_finsetSum _ (fun i _ => entryRow i)
  have hterm (c : ℝ) (hc : 0 < c) :
      (∫ s : ℝ in Ioi (0 : ℝ), gammaLaplaceTerm c t s) = gammaSecondDerivative c t :=
    scalarLaplaceKernel c t hc ht
  have rowIntegral :
      (∫ s : ℝ in Ioi (0 : ℝ), ∑ i, gammaLaplaceTerm (α i) t s) =
        ∑ i, gammaSecondDerivative (α i) t := by
    rw [integral_finsetSum _ (fun i _ => row i)]
    exact Finset.sum_congr rfl (fun i _ => hterm _ (ha i))
  have colIntegral :
      (∫ s : ℝ in Ioi (0 : ℝ), ∑ j, gammaLaplaceTerm (β j) t s) =
        ∑ j, gammaSecondDerivative (β j) t := by
    rw [integral_finsetSum _ (fun j _ => col j)]
    exact Finset.sum_congr rfl (fun j _ => hterm _ (hb j))
  have entryIntegral :
      (∫ s : ℝ in Ioi (0 : ℝ), ∑ i, ∑ j, gammaLaplaceTerm (lam i j) t s) =
        ∑ i, ∑ j, gammaSecondDerivative (lam i j) t := by
    rw [integral_finsetSum _ (fun i _ => entryRow i)]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ => entry i j)]
    exact Finset.sum_congr rfl (fun j _ => hterm _ (hlam i j))
  have hAdd : Integrable
      (fun s => (∑ i, gammaLaplaceTerm (α i) t s) + (∑ j, gammaLaplaceTerm (β j) t s))
      (volume.restrict (Ioi (0 : ℝ))) := rowSum.add colSum
  have hMul : Integrable (fun s => ρ * ∑ i, ∑ j, gammaLaplaceTerm (lam i j) t s)
      (volume.restrict (Ioi (0 : ℝ))) := entrySum.const_mul ρ
  simp only [gammaCombination]
  rw [integral_sub hAdd hMul, integral_add rowSum colSum, integral_const_mul,
    rowIntegral, colIntegral, entryIntegral]

theorem wishpool_solution : wishpool_target_prop := by
  intro m n lam α β ρ hm hn hlam hα hβ hρ
  let : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have ha (i : Fin m) : 0 < α i := by
    rw [hα i]
    exact Finset.sum_pos (fun j _ => hlam i j) Finset.univ_nonempty
  have hb (j : Fin n) : 0 < β j := by
    rw [hβ j]
    exact Finset.sum_pos (fun i _ => hlam i j) Finset.univ_nonempty
  let D := gammaLaplaceDensity lam α β ρ
  let σ := (volume.restrict (Ioi (0 : ℝ))).withDensity (fun s => ENNReal.ofReal (D s))
  change (∀ s > 0, 0 ≤ D s) ∧ σ (Iic 0) = 0 ∧
    ∀ t > 0, Integrable (fun s : ℝ => Real.exp (-(t * s))) σ ∧
      iteratedDeriv 2 (fun x => Real.log (gammaRatio lam α β ρ x)) t =
        ∫ s, Real.exp (-(t * s)) ∂σ
  have hD (s : ℝ) (hs : 0 < s) : 0 ≤ D s :=
    gammaLaplaceDensity_nonneg lam α β ρ s hlam hα hβ hρ hs
  have hmeas : Measurable D := by
    change Measurable (fun s => gammaLaplaceDensity lam α β ρ s)
    unfold gammaLaplaceDensity laplaceFactor
    fun_prop
  refine ⟨hD, laplace_measure_support D, fun t ht => ⟨?_, ?_⟩⟩
  · exact laplace_measure_integrable D hmeas _ t ht
      (fun s hs => gammaLaplaceDensity_upper lam α β ρ s hlam ha hb hs)
  · rw [gammaRatio_secondDeriv lam α β ρ t ht hlam ha hb,
      ← gammaLaplaceCombination_integral lam α β ρ t ht hlam ha hb]
    dsimp only [σ]
    rw [integral_withDensity_eq_integral_toReal_smul hmeas.ennreal_ofReal (by simp)]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    rw [ENNReal.toReal_ofReal (hD s hs), smul_eq_mul]
    dsimp [D, gammaLaplaceDensity, gammaCombination, gammaLaplaceTerm]
    simp only [← Finset.mul_sum]
    ring
