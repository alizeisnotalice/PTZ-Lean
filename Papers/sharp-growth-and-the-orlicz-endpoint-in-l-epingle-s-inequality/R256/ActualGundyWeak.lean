import R256.ActualGundyPaths

/-! Genuine Gundy weak-(1,1) transfer from a strong unweighted critical
L² estimate. The corrected good process is a true Hilbert conditional
martingale; crossing and compensation costs are paid exactly once.
This removes the need to assume an unweighted weak theorem separately,
without claiming the critical L² theorem itself. -/
namespace R256.Actual
open Set MeasureTheory Filter TopologicalSpace
open scoped ENNReal NNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SeparableSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem actual_gundy_weak_finite (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    {D : ℝ} (hD : 0≤D)
    (hL2 : ∀ g : Ω→H,Integrable g μ→Integrable (fun x=>‖g x‖^2) μ→
      (∫⁻ x,(variationLux orliczPsi (fun n=>μ[g|filt n] x))^(2:ℕ) ∂μ)≤
        ENNReal.ofReal (D*(∫ x,‖g x‖^2 ∂μ)))
    (f : Ω→H) (hf : Integrable f μ) {a:ℝ} (ha : 0<a) (N:ℕ) :
    μ {x|ENNReal.ofReal a<discreteIntervalLux orliczPsi (fun t=>μ[f|filt t] x) 0 N}≤
      ENNReal.ofReal ((5+24*D)*(∫ x,‖f x‖ ∂μ)/a) := by
  let A := gundyGood μ filt f a N
  let G := gundyGoodPath μ filt f a
  let T := fun x=>∑ k∈Finset.range N,‖gundyComp μ filt f a k x‖
  let U := fun x=>discreteIntervalLux orliczPsi (fun t=>G t x) 0 N
  let I := ∫ x,‖f x‖ ∂μ
  let b := ENNReal.ofReal (a/2)
  have hb : 0<b := ENNReal.ofReal_pos.mpr (by positivity)
  have hbfin : b≠⊤ := ENNReal.ofReal_ne_top
  have hI : 0≤I := integral_nonneg (fun _=>norm_nonneg _)
  let E := {x|ENNReal.ofReal a<discreteIntervalLux orliczPsi (fun t=>μ[f|filt t] x) 0 N}
  let E1 := {x|b<U x}
  let E2 := {x|a/2<T x}
  have hinc : E⊆Aᶜ∪E1∪E2 := by
    intro x hx
    by_cases hA : x∈A
    · by_cases h1 : x∈E1
      · exact Or.inl (Or.inr h1)
      · by_cases h2 : x∈E2
        · exact Or.inr h2
        · exfalso
          have H := gundyPath_variation_good μ filt f a N x hA
          change discreteIntervalLux orliczPsi (fun t=>μ[f|filt t] x) 0 N≤U x+ENNReal.ofReal (T x) at H
          have h1' : U x≤b := le_of_not_gt h1
          have h2' : T x≤a/2 := le_of_not_gt h2
          have H' := H.trans (add_le_add h1' (ENNReal.ofReal_le_ofReal h2'))
          dsimp [b] at H'
          rw [←ENNReal.ofReal_add (by positivity : 0≤a/2) (by positivity : 0≤a/2),show a/2+a/2=a by ring] at H'
          exact (not_lt_of_ge H') hx
    · exact Or.inl (Or.inl hA)
  have hBad : μ Aᶜ≤ENNReal.ofReal (I/a) := gundyBad_weak μ filt f hf ha N
  have hGi : Integrable (G N) μ := gundyGoodPath_integrable μ filt f a N
  have hGsq : Integrable (fun x=>‖G N x‖^2) μ := actual_sq_integrable_bdd μ _
    hGi.aestronglyMeasurable (gundyGoodPath_ae_bdd μ filt f hf ha.le N)
  have hGenergy : (∫ x,‖G N x‖^2 ∂μ)≤6*a*I := by
    rw [gundyGoodPath_energy_identity μ filt f hf ha.le N]
    exact actual_gundy_good_energy μ filt f hf ha N
  have hce (k:ℕ) : ∀ᵐ x ∂μ,k≤N→μ[G N|filt k] x=G k x := by
    by_cases Hk : k≤N
    · exact (gundyGoodPath_condExp_terminal μ filt f a Hk).mono (fun _ h _=>h)
    · exact Eventually.of_forall (fun _ h=>False.elim (Hk h))
  have hU : ∀ᵐ x ∂μ,U x≤variationLux orliczPsi (fun k=>μ[G N|filt k] x) := by
    filter_upwards [ae_all_iff.mpr hce] with x hx
    have H := discreteIntervalLux_congr_on orliczPsi (fun t=>G t x) (fun t=>μ[G N|filt t] x)
      (a:=0) (b:=N) (fun t ht=>(hx t ht.2).symm)
    change discreteIntervalLux orliczPsi (fun t=>G t x) 0 N≤_
    rw [H]
    exact discreteIntervalLux_le_all _ _ _ _
  let V := fun x=>variationLux orliczPsi (fun k=>μ[G N|filt k] x)
  have hVm : Measurable V := by
    change Measurable (fun x=>variationLux orliczPsi (fun k=>μ[G N|filt k] x))
    rw [←psiAlpha_one_eq]
    exact measurable_variationLux_PsiAlpha (α:=1) (by norm_num) _ (fun k=>(stronglyMeasurable_condExp.mono (filt.le k)).measurable)
  have hE1 : μ E1≤ENNReal.ofReal (24*D*I/a) := by
    have he : μ E1≤μ {x|b^2≤V x^2} := by
      apply measure_mono_ae
      filter_upwards [hU] with x hx hE
      exact pow_le_pow_left' ((show b<U x from hE).le.trans hx) 2
    have hb2 : b^2≠0 := pow_ne_zero _ hb.ne'
    have hb2fin : b^2≠⊤ := ENNReal.pow_ne_top hbfin
    apply he.trans
    apply (meas_ge_le_lintegral_div (hVm.pow_const (2:ℕ)).aemeasurable hb2 hb2fin).trans
    have H := hL2 (G N) hGi hGsq
    have H' : (∫⁻ x,V x^2 ∂μ)≤ENNReal.ofReal (D*(6*a*I)) :=
      H.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hGenergy hD))
    apply (ENNReal.div_le_div_right H' (b^2)).trans
    dsimp [b]
    rw [←ENNReal.ofReal_pow (by positivity : 0≤a/2),←ENNReal.ofReal_div_of_pos (by positivity : 0<(a/2)^2)]
    apply ENNReal.ofReal_le_ofReal
    have H0 : (D*(6*a*I))/((a/2)^2)=24*D*I/a := by field_simp [ha.ne'] <;> ring
    exact le_of_eq H0
  have hTm : Measurable T := by
    dsimp [T]
    exact Finset.measurable_sum _ (fun k _=>(stronglyMeasurable_condExp.mono (filt.le k)).measurable.norm)
  have hTi : Integrable T μ := integrable_finset_sum _ (fun k _=>integrable_condExp.norm)
  have hTn (x:Ω) : 0≤T x := Finset.sum_nonneg (fun _ _=>norm_nonneg _)
  have hTmass : (∫ x,T x ∂μ)≤2*I := by
    dsimp [T]
    rw [integral_finset_sum (f:=fun k x=>‖gundyComp μ filt f a k x‖) _ (fun k _=>integrable_condExp.norm)]
    exact gundyComp_L1_budget μ filt f hf ha N
  have hE2 : μ E2≤ENNReal.ofReal (4*I/a) := by
    have he : μ E2≤μ {x|b≤ENNReal.ofReal (T x)} :=
      measure_mono (fun x hx=>ENNReal.ofReal_le_ofReal (show a/2<T x from hx).le)
    apply he.trans
    apply (meas_ge_le_lintegral_div (ENNReal.measurable_ofReal.comp hTm).aemeasurable hb.ne' hbfin).trans
    change (∫⁻ x,ENNReal.ofReal (T x) ∂μ)/b≤_
    rw [←ofReal_integral_eq_lintegral_ofReal hTi (Eventually.of_forall hTn)]
    dsimp [b]
    rw [←ENNReal.ofReal_div_of_pos (by positivity : 0<a/2)]
    apply ENNReal.ofReal_le_ofReal
    exact (div_le_div_of_nonneg_right hTmass (by positivity)).trans_eq (by ring)
  change μ E≤_
  calc
    _ ≤ μ (Aᶜ∪E1∪E2) := measure_mono hinc
    _ ≤ μ (Aᶜ∪E1)+μ E2 := measure_union_le _ _
    _ ≤ (μ Aᶜ+μ E1)+μ E2 := add_le_add (measure_union_le _ _) le_rfl
    _ ≤ (ENNReal.ofReal (I/a)+ENNReal.ofReal (24*D*I/a))+ENNReal.ofReal (4*I/a) :=
      add_le_add (add_le_add hBad hE1) hE2
    _ = _ := by
      rw [←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      dsimp [I]; ring

theorem actual_gundy_weak_all (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    {D : ℝ} (hD : 0≤D)
    (hL2 : ∀ g : Ω→H,Integrable g μ→Integrable (fun x=>‖g x‖^2) μ→
      (∫⁻ x,(variationLux orliczPsi (fun n=>μ[g|filt n] x))^(2:ℕ) ∂μ)≤
        ENNReal.ofReal (D*(∫ x,‖g x‖^2 ∂μ)))
    (f : Ω→H) (hf : Integrable f μ) {a:ℝ} (ha : 0<a) :
    μ {x|ENNReal.ofReal a<variationLux orliczPsi (fun t=>μ[f|filt t] x)}≤
      ENNReal.ofReal ((5+24*D)*(∫ x,‖f x‖ ∂μ)/a) := by
  let E := fun N:ℕ=>{x|ENNReal.ofReal a<discreteIntervalLux orliczPsi (fun t=>μ[f|filt t] x) 0 N}
  have he : {x|ENNReal.ofReal a<variationLux orliczPsi (fun t=>μ[f|filt t] x)}=⋃ N,E N := by
    ext x
    rw [mem_iUnion]
    change ENNReal.ofReal a<variationLux orliczPsi (fun t=>μ[f|filt t] x)↔∃ N,ENNReal.ofReal a<
      discreteIntervalLux orliczPsi (fun t=>μ[f|filt t] x) 0 N
    rw [actual_variationLux_eq_iSup_interval,lt_iSup_iff]
  have hmono : Monotone E := by
    intro n m hnm x hx
    exact hx.trans_le (discreteIntervalLux_mono _ _ (fun t ht=>⟨ht.1,ht.2.trans hnm⟩))
  rw [he,hmono.directed_le.measure_iUnion]
  exact iSup_le (fun N=>actual_gundy_weak_finite μ filt hD hL2 f hf ha N)

end
end R256.Actual
