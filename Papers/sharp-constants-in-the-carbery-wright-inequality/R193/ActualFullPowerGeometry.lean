import R193.ActualPowerAffineDilation

namespace R193.Actual
open Set MeasureTheory Filter Topology
open scoped ENNReal Pointwise
noncomputable section
set_option maxHeartbeats 6000000
namespace CompactProbability
variable {n : ℕ} {K : Set (RealCoords n)} [CompactSpace K]

theorem power_polynomial_line_supported_closed_mass {σ : ℝ} (hσ : 0<σ) (hσ1 : σ<1) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Λ : State K) (hΛ : PowerConcaveMeasure σ (ambientLaw Λ)) (hK : IsCompact K)
    {P : VectorPolynomial n V} {k : ℕ} (hk : 1≤k) (hP : vpDegreeLE P k)
    {u d : ℝ} (hu : 0≤u) (hd : 1<d)
    {F E : Set (RealCoords n)} (hF : IsClosed F) (hE : IsClosed E)
    (hsmall : ∀ x∈F, vpSize P x≤u) (hlarge : ∀ x∈E, u*(chebT k).eval d<vpSize P x)
    (m v : RealCoords n) (hline : ∀ᵐ x : K ∂law Λ, ∃ t : ℝ, x.val=m+t•v) :
    (ambientLaw Λ).real E≤positiveTailClock σ ((1+d)/2) (1-(ambientLaw Λ).real F) := by
  let μ := ambientLaw Λ
  let C := (chebT k).eval d
  let T := (1+d)/2
  have hT : 1<T := by dsimp [T]; linarith
  have hC : 1<C := by
    have H := chebT_strictMonoOn hk (show (1:ℝ)∈Ici 1 from mem_Ici.mpr le_rfl)
      (show d∈Ici 1 from mem_Ici.mpr hd.le) hd
    change (chebT k).eval 1<(chebT k).eval d at H
    rw [chebT_eval_one] at H
    exact H
  have hCpos : 0<C := by linarith
  have hpow : 0≤positiveTailClock σ T (1-μ.real F) := positiveTailClock_nonneg _ _ _
  have htrivF : μ.real F=0→μ.real E≤positiveTailClock σ T (1-μ.real F) := by
    intro h
    rw [h,sub_zero,positiveTailClock_one]
    exact measureReal_le_one
  have htrivE : μ.real E=0→μ.real E≤positiveTailClock σ T (1-μ.real F) := by
    intro h
    rw [h]
    exact hpow
  by_cases hv : v=0
  · have hpoint : ∀ᵐ x : K ∂law Λ, x.val=m := hline.mono (fun x hx=>by
      obtain ⟨t,ht⟩ := hx
      simpa [hv] using ht)
    by_cases hmF : m∈F
    · apply htrivE
      apply ambient_mass_zero_ae Λ hE.measurableSet
      filter_upwards [hpoint] with x hx
      rw [hx]
      intro hmem
      have h1 := hsmall m hmF
      have h2 := hlarge m hmem
      change u*C<vpSize P m at h2
      nlinarith
    · apply htrivF
      apply ambient_mass_zero_ae Λ hF.measurableSet
      filter_upwards [hpoint] with x hx
      simpa only [hx] using hmF
  · classical
    obtain ⟨i,hi⟩ : ∃ i : Fin n, v i≠0 := by
      by_contra H
      have hh : ∀ i : Fin n, v i=0 := fun i=>by
        by_cases hh : v i=0
        · exact hh
        · exact False.elim (H ⟨i,hh⟩)
      exact hv (funext hh)
    let c := lineCoordinate m v i
    let L := actualLine m v i
    have hc : Continuous c := lineCoordinate_continuous _ _ _
    have hAc : IsActualAffine c := lineCoordinate_affine _ _ _
    have hL : IsClosed L := actualLine_closed _ _ _
    have hμL : ∀ᵐ x : K ∂law Λ, x.val∈L := hline.mono (fun x hx=>actualLine_mem _ _ _ hi hx)
    by_cases hconst : ∃ t : ℝ, ∀ᵐ x ∂μ, c x=t
    · obtain ⟨t,ht⟩ := hconst
      have ht' : ∀ᵐ x : K ∂law Λ,c x.val=t := by
        change ∀ᵐ x ∂ambientLaw Λ,c x=t at ht
        unfold ambientLaw at ht
        exact (ae_map_iff measurable_subtype_coe.aemeasurable ((measurableSet_singleton t).preimage hc.measurable)).1 ht
      have hpoint : ∀ᵐ x : K ∂law Λ,x.val=vpLine m v t := by
        filter_upwards [ht',hμL] with x hx hLx
        have he : x.val=vpLine m v (c x.val) := hLx
        rwa [hx] at he
      by_cases hmF : vpLine m v t∈F
      · apply htrivE
        apply ambient_mass_zero_ae Λ hE.measurableSet
        filter_upwards [hpoint] with x hx
        rw [hx]
        intro hmem
        have h1 := hsmall _ hmF
        have h2 := hlarge _ hmem
        change u*C<vpSize P (vpLine m v t) at h2
        nlinarith
      · apply htrivF
        apply ambient_mass_zero_ae Λ hF.measurableSet
        filter_upwards [hpoint] with x hx
        simpa only [hx] using hmF
    have hnull := affine_projection_no_atom (powerConcave_imp_logConcave hσ hΛ) hc hAc hconst
    let A := (K∩F)∩L
    let B := (K∩E)∩L
    have hA : IsCompact A := (hK.inter_right hF).inter_right hL
    have hB : IsCompact B := (hK.inter_right hE).inter_right hL
    have hAmass : μ.real F≤μ.real A := ambient_mass_mono_ae Λ hF.measurableSet hA.measurableSet
      (hμL.mono (fun x hx hxF=>⟨⟨x.2,hxF⟩,hx⟩))
    have hBmass : μ.real E≤μ.real B := ambient_mass_mono_ae Λ hE.measurableSet hB.measurableSet
      (hμL.mono (fun x hx hxE=>⟨⟨x.2,hxE⟩,hx⟩))
    let S := c '' A
    let H := c '' B
    have hS : IsCompact S := hA.image hc
    have hH : IsCompact H := hB.image hc
    let f : ℝ→ℝ := fun t=>vpSize P (vpLine m v t)
    have hf : Continuous f := (vpEval_continuous P).norm.comp (vpLine_continuous m v)
    have hSf : ∀ t∈S,f t≤u := by
      rintro t ⟨x,hx,rfl⟩
      have he : x=vpLine m v (c x) := hx.2
      change vpSize P (vpLine m v (c x))≤u
      rw [←he]
      exact hsmall x hx.1.2
    have hHf : ∀ t∈H,u*C<f t := by
      rintro t ⟨x,hx,rfl⟩
      have he : x=vpLine m v (c x) := hx.2
      change u*C<vpSize P (vpLine m v (c x))
      rw [←he]
      exact hlarge x hx.1.2
    let ν := μ.map c
    letI : IsProbabilityMeasure ν := isProbabilityMeasure_map hc.measurable.aemeasurable
    have hSmass : μ.real A≤ν.real S := by
      rw [show ν.real S=μ.real (c ⁻¹' S) from by rw [measureReal_def,Measure.map_apply hc.measurable hS.measurableSet]; rfl]
      exact measureReal_mono (fun x hx=>⟨x,hx,rfl⟩)
    have hHmass : μ.real B≤ν.real H := by
      rw [show ν.real H=μ.real (c ⁻¹' H) from by rw [measureReal_def,Measure.map_apply hc.measurable hH.measurableSet]; rfl]
      exact measureReal_mono (fun x hx=>⟨x,hx,rfl⟩)
    obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0:ℝ)).mp (hK.image hc).isBounded
    have hcb : ∀ᵐ x ∂μ,|c x|≤R := by
      unfold μ ambientLaw
      rw [ae_map_iff measurable_subtype_coe.aemeasurable
        (measurableSet_le hc.abs.measurable measurable_const)]
      apply ae_of_all
      intro x
      have H := hR (show c x.val∈c '' K from ⟨x.val,x.2,rfl⟩)
      rw [Metric.mem_closedBall,Real.dist_eq,sub_zero] at H
      exact H
    have hp := actual_power_affine_dilation hσ hσ1 hΛ hc hAc hnull ⟨R,hcb⟩ hS hT
    have hD : H⊆(realDilation S T)ᶜ :=
      (show H⊆{x | u*(chebT k).eval d<vpSize P (vpLine m v x)} from hHf).trans
      (actual_realDilation_sublevel_exclusion hk hP m v hS hu hd hSf)
    have hcomp := measureReal_add_measureReal_compl (μ:=ν) hS.measurableSet
    rw [measureReal_univ_eq_one] at hcomp
    have hcomp' : ν.real Sᶜ≤1-μ.real F := by linarith [hAmass.trans hSmass]
    exact hBmass.trans (hHmass.trans ((measureReal_mono hD).trans (hp.trans
      (positiveTailClock_mono hσ (by linarith) measureReal_nonneg (sub_nonneg.mpr measureReal_le_one) hcomp'))))

theorem actual_compact_powerConcave_polynomial_closed_mass {σ : ℝ} (hσ : 0<σ) (hσ1 : σ<1) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Λ0 : State K) (hΛ0 : PowerConcaveMeasure σ (ambientLaw Λ0)) (hK : IsCompact K)
    {P : VectorPolynomial n V} {k : ℕ} (hk : 1≤k) (hP : vpDegreeLE P k)
    {u d : ℝ} (hu : 0≤u) (hd : 1<d)
    {F E : Set (RealCoords n)} (hF : IsClosed F) (hE : IsClosed E)
    (hsmall : ∀ x∈F, vpSize P x≤u) (hlarge : ∀ x∈E, u*(chebT k).eval d<vpSize P x) :
    (ambientLaw Λ0).real E≤positiveTailClock σ ((1+d)/2) (1-(ambientLaw Λ0).real F) := by
  obtain ⟨Λ,m,v,hΛ,hFM,hEM,hline⟩ := actual_compact_powerConcave_line_localization hσ hK hF hE Λ0 hΛ0
  exact hEM.trans ((power_polynomial_line_supported_closed_mass hσ hσ1 Λ hΛ hK hk hP hu hd hF hE hsmall hlarge m v hline).trans
    (positiveTailClock_mono hσ (by linarith) (sub_nonneg.mpr measureReal_le_one)
      (sub_nonneg.mpr measureReal_le_one) (by linarith)))

end CompactProbability
open CompactProbability

theorem actual_powerConcave_polynomial_compact_events {n : ℕ} {μ : Measure (RealCoords n)}
    [IsProbabilityMeasure μ] {σ : ℝ} (hσ : 0<σ) (hσ1 : σ<1) (hμ : PowerConcaveMeasure σ μ)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P : VectorPolynomial n V} {k : ℕ} (hk : 1≤k) (hP : vpDegreeLE P k) {u d : ℝ} (hu : 0≤u) (hd : 1<d)
    {F E : Set (RealCoords n)} (hF : IsCompact F) (hE : IsCompact E)
    (hsmall : ∀ x∈F, vpSize P x≤u) (hlarge : ∀ x∈E, u*(chebT k).eval d<vpSize P x) :
    μ.real E≤positiveTailClock σ ((1+d)/2) (1-μ.real F) := by
  by_cases h0 : μ.real F=0
  · rw [h0,sub_zero,positiveTailClock_one]
    exact measureReal_le_one
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : RealCoords n)).mp
    (hF.union hE).isBounded
  let K := Metric.closedBall (0 : RealCoords n) R
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKc : Convex ℝ K := convex_closedBall _ _
  have hFK : F⊆K := subset_union_left.trans hR
  have hEK : E⊆K := subset_union_right.trans hR
  have hpos : 0<μ K := by
    have hreal : 0<μ.real F := lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
    exact (pos_iff_ne_zero.mpr (show μ F≠0 from fun h=>by simp [measureReal_def,h] at hreal)).trans_le (measure_mono hFK)
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let Λ := restrictionState hK hpos
  have hΛ : PowerConcaveMeasure σ (ambientLaw Λ) := by
    rw [restrictionState_ambientLaw hK hpos]
    exact normalizedRestriction_powerConcave hσ hμ hK.measurableSet hKc hpos
  have H := actual_compact_powerConcave_polynomial_closed_mass hσ hσ1 Λ hΛ hK hk hP hu hd
    hF.isClosed hE.isClosed hsmall hlarge
  rw [restrictionState_ambientLaw hK hpos] at H
  let ν := normalizedRestriction μ K
  letI := normalizedRestriction_probability hpos
  have hKpos : 0<μ.real K := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have hK1 : μ.real K≤1 := measureReal_le_one
  have hmono : ∀ A⊆K, MeasurableSet A→μ.real A≤ν.real A := by
    intro A hAK hA
    unfold ν
    rw [normalizedRestriction_real μ hA,inter_eq_left.mpr hAK]
    exact (le_div_iff₀ hKpos).2 (mul_le_of_le_one_right measureReal_nonneg hK1)
  exact (hmono E hEK hE.measurableSet).trans (H.trans
    (positiveTailClock_mono hσ (by linarith) (sub_nonneg.mpr measureReal_le_one)
      (sub_nonneg.mpr measureReal_le_one) (by linarith [hmono F hFK hF.measurableSet])))

/-- Open-level tail on the genuine positive-concave probability, via inner
regularity of the true source and high-level events. -/
theorem actual_powerConcave_polynomial_tail {n : ℕ} {μ : Measure (RealCoords n)}
    [IsProbabilityMeasure μ] {σ : ℝ} (hσ : 0<σ) (hσ1 : σ<1) (hμ : PowerConcaveMeasure σ μ)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P : VectorPolynomial n V} {k : ℕ} (hk : 1≤k) (hP : vpDegreeLE P k) {u d : ℝ} (hu : 0≤u) (hd : 1<d) :
    μ.real {x | u*(chebT k).eval d<vpSize P x}≤positiveTailClock σ ((1+d)/2) (μ.real {x | u<vpSize P x}) := by
  let F := {x | vpSize P x≤u}
  let E := {x | u*(chebT k).eval d<vpSize P x}
  have hF : MeasurableSet F := measurableSet_le (vpSize_measurable P) measurable_const
  have hE : MeasurableSet E := measurableSet_lt measurable_const (vpSize_measurable P)
  obtain ⟨KF,hKF,hKFc,hKFl⟩ := compact_mass_approximation μ hF
  obtain ⟨KE,hKE,hKEc,hKEl⟩ := compact_mass_approximation μ hE
  have HH : ∀ N, μ.real (KE N)≤positiveTailClock σ ((1+d)/2) (1-μ.real (KF N)) := fun N=>
    actual_powerConcave_polynomial_compact_events hσ hσ1 hμ hk hP hu hd (hKFc N) (hKEc N)
      (fun x hx=>hKF N hx) (fun x hx=>hKE N hx)
  have hlim := (positiveTailClock_continuous hσ ((1+d)/2)).continuousAt.tendsto.comp
    ((tendsto_const_nhds (x:=(1:ℝ))).sub hKFl)
  have h := le_of_tendsto_of_tendsto hKEl hlim (Eventually.of_forall HH)
  have hcompl := measureReal_add_measureReal_compl (μ:=μ) hF
  rw [measureReal_univ_eq_one,show Fᶜ={x | u<vpSize P x} by ext x; simp [F,not_le]] at hcompl
  have he : 1-μ.real F=μ.real {x | u<vpSize P x} := by linarith
  rwa [he] at h

end
end R193.Actual
