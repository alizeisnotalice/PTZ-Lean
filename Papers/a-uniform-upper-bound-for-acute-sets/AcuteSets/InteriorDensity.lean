import AcuteSets.RadiusEstimates

noncomputable section
namespace AcuteSets
open Set MeasureTheory Filter Metric
open scoped ENNReal Pointwise InnerProductSpace
variable {n m : ℕ}

/-- Actual nonnegative-distance Lebesgue density obtained from the closed
survival tail of the true tangent-radius law. -/
def radiusTailDensity (μ : Measure ℝ) : ℝ→ℝ≥0∞ := (Ici (0:ℝ)).indicator (fun s=>μ (Ici s))

theorem radiusTailDensity_measurable (μ : Measure ℝ) : Measurable (radiusTailDensity μ) := by
  unfold radiusTailDensity
  exact (show Antitone (fun s : ℝ=>μ (Ici s)) from fun _ _ h=>measure_mono (Ici_subset_Ici.mpr h)).measurable.indicator measurableSet_Ici

/-- Exact Tonelli calculation for the survival-density measure at every
nonnegative threshold, inclusive of radius atoms. -/
theorem radiusTailDensity_tail (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hi : ∀ g : ℝ→ℝ,Continuous g→Integrable g μ) {v : ℝ} (hv : 0≤v) :
    (volume.withDensity (radiusTailDensity μ)) (Ici v)=ENNReal.ofReal (stopLoss μ v) := by
  rw [withDensity_apply _ measurableSet_Ici,radiusTailDensity,lintegral_indicator measurableSet_Ici,
    Measure.restrict_restrict measurableSet_Ici,inter_eq_right.mpr (Ici_subset_Ici.mpr hv)]
  let T : Set (ℝ×ℝ) := {p | p.1≤p.2}
  have hmT : MeasurableSet T := measurableSet_le measurable_fst measurable_snd
  let ν : Measure ℝ := volume.restrict (Ici v)
  have h1 := Measure.prod_apply (μ:=ν) (ν:=μ) hmT
  have h2 := Measure.prod_apply_symm (μ:=ν) (ν:=μ) hmT
  have he1 (u : ℝ) : (fun r : ℝ=>(u,r)) ⁻¹' T=Ici u := rfl
  have he2 (r : ℝ) : (fun u : ℝ=>(u,r)) ⁻¹' T=Iic r := rfl
  simp_rw [he1] at h1
  simp_rw [he2] at h2
  have he3 (r : ℝ) : ν (Iic r)=ENNReal.ofReal (r-v) := by
    unfold ν
    rw [Measure.restrict_apply measurableSet_Iic,show Iic r∩Ici v=Icc v r by ext x;simp [and_comm],Real.volume_Icc]
  simp_rw [he3] at h2
  change (∫⁻ u in Ici v,μ (Ici u))=ENNReal.ofReal (stopLoss μ v)
  rw [←h1,h2]
  unfold stopLoss
  have hnn : ∀ᵐ r ∂μ,0≤max (r-v) 0 := ae_of_all _ (fun _=>le_max_right _ _)
  rw [integral_eq_lintegral_of_nonneg_ae hnn ((continuous_id.sub (continuous_const : Continuous (fun _ : ℝ=>v))).max continuous_const).aestronglyMeasurable]
  have hfin := (hi (fun r=>max (r-v) 0) ((continuous_id.sub continuous_const).max continuous_const)).lintegral_lt_top
  rw [ENNReal.ofReal_toReal hfin.ne]
  apply lintegral_congr_ae
  apply ae_of_all
  intro r
  change ENNReal.ofReal (r-v)=ENNReal.ofReal (max (r-v) 0)
  by_cases h : 0≤r-v
  · rw [max_eq_left h]
  · rw [max_eq_right (le_of_not_ge h),ENNReal.ofReal_zero,ENNReal.ofReal_eq_zero.mpr (le_of_not_ge h)]

/-- The density measure has total mass equal to the closed tail at zero. -/
theorem radiusTailDensity_univ (μ : Measure ℝ) :
    (volume.withDensity (radiusTailDensity μ)) univ=(volume.withDensity (radiusTailDensity μ)) (Ici 0) := by
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,withDensity_apply _ measurableSet_Ici,
    radiusTailDensity,lintegral_indicator measurableSet_Ici,lintegral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici,inter_self]

/-- The actual interior-distance law associated with the minimum slack
of the real finite halfspace body. -/
def interiorSlackLaw (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ) : Measure ℝ :=
  Measure.map (minSlack N b) (normalizedBody (halfspaceBody N b))

theorem minSlack_continuous (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ) : Continuous (minSlack N b) := by
  unfold minSlack
  exact Continuous.finset_inf'_apply Finset.univ_nonempty (fun i _=>continuous_const.sub (continuous_const.inner continuous_id))

theorem normalizedBody_ae_mem (C : Set (Point (n+1))) (hC : MeasurableSet C) : ∀ᵐ x ∂normalizedBody C,x∈C := by
  rw [ae_iff,normalizedBody,Measure.smul_apply,smul_eq_mul]
  change (volume C)⁻¹*(volume.restrict C) Cᶜ=0
  rw [Measure.restrict_apply hC.compl,compl_inter_self,measure_empty,mul_zero]

theorem interiorSlackLaw_probability (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hC : IsCompact (halfspaceBody N b)) (hpos : 0<volume.real (halfspaceBody N b)) :
    IsProbabilityMeasure (interiorSlackLaw N b) := by
  letI := normalizedBody_probability hC hpos
  exact isProbabilityMeasure_map (minSlack_continuous N b).measurable.aemeasurable

/-- Every nonnegative-threshold tail of the true interior-distance law
is exactly the normalized erosion volume. -/
theorem interiorSlackLaw_tail (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hC : IsCompact (halfspaceBody N b)) (hpos : 0<volume.real (halfspaceBody N b)) {v : ℝ} (hv : 0≤v) :
    interiorSlackLaw N b (Ici v)=ENNReal.ofReal (erosionFraction N b v) := by
  have hm := (minSlack_continuous N b).measurable
  rw [interiorSlackLaw,Measure.map_apply hm measurableSet_Ici,normalizedBody,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply (hm measurableSet_Ici)]
  have he : minSlack N b ⁻¹' Ici v∩halfspaceBody N b=erodedBody N b v := by
    ext x;constructor
    · rintro ⟨hx,_⟩ i
      have hh := minSlack_le N b x i
      change v≤minSlack N b x at hx
      change minSlack N b x≤b i-⟪N i,x⟫_ℝ at hh
      change ⟪N i,x⟫_ℝ≤b i-v
      linarith
    · intro hx
      refine ⟨?_,?_⟩
      · change v≤minSlack N b x
        apply Finset.le_inf'
        intro i _
        have h := hx i
        change v≤b i-⟪N i,x⟫_ℝ
        linarith
      · intro i
        exact (hx i).trans (sub_le_self _ hv)
  rw [he,erosionFraction,div_eq_mul_inv,measureReal_def,measureReal_def,←ENNReal.toReal_inv,←ENNReal.toReal_mul,mul_comm]
  have hfV : volume (erodedBody N b v)≠∞ := (erodedBody_compact hC hv).measure_ne_top
  exact (ENNReal.ofReal_toReal (ENNReal.mul_ne_top hfV (ENNReal.inv_ne_top.mpr (ENNReal.toReal_pos_iff.mp hpos).1.ne'))).symm

/-- For negative thresholds, the true distance law has all mass in the
closed tail because it is supported on the nonnegative line. -/
theorem interiorSlackLaw_negative_tail (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hC : IsCompact (halfspaceBody N b)) (hpos : 0<volume.real (halfspaceBody N b)) {v : ℝ} (hv : v≤0) :
    interiorSlackLaw N b (Ici v)=1 := by
  letI := interiorSlackLaw_probability N b hC hpos
  have he : minSlack N b ⁻¹' Ici v∩halfspaceBody N b=halfspaceBody N b := by
    apply inter_eq_right.mpr
    intro x hx
    exact hv.trans (minSlack_nonneg hx)
  rw [interiorSlackLaw,Measure.map_apply (minSlack_continuous N b).measurable measurableSet_Ici,
    normalizedBody,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply ((minSlack_continuous N b).measurable measurableSet_Ici),he]
  exact ENNReal.inv_mul_cancel (ENNReal.toReal_pos_iff.mp hpos).1.ne' hC.measure_ne_top

/-- True interior distance to the compact body's actual topological
boundary has exactly the surface-derived radius survival density. -/
theorem actual_interior_distance_density (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hN : ∀ i,‖N i‖=1) (hC : IsCompact (halfspaceBody N b)) (hpos : 0<volume.real (halfspaceBody N b))
    (hp : Function.Injective (fun i=>(N i,b i))) (hne : ∀ i,(positiveCoeffs N i).Nonempty)
    (B : Fin (m+1)→OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) (hB : ∀ i,B i 0=N i)
    (hA : facetArea N b B=volume.real (halfspaceBody N b)) :
    Measure.map (fun x=>infDist x (frontier (halfspaceBody N b))) (normalizedBody (halfspaceBody N b))=
      volume.withDensity (radiusTailDensity (radiusLaw N b hne B)) := by
  let μ := radiusLaw N b hne B
  letI := radiusLaw_probability N b hC hpos hne B hA
  letI := interiorSlackLaw_probability N b hC hpos
  have hmean := radiusLaw_mean N b hN hC hpos hp hne B hB
  have hi := radiusLaw_integrable N b hC hpos hne B
  have hF (v : ℝ) (hv : 0≤v) : erosionFraction N b v=stopLoss μ v := erosionFraction_eq_radiusIntegral N b hN hC hp hne B hB hv
  have hmap : (fun x=>infDist x (frontier (halfspaceBody N b)))=ᵐ[normalizedBody (halfspaceBody N b)] minSlack N b := by
    filter_upwards [normalizedBody_ae_mem (halfspaceBody N b) hC.measurableSet] with x hx
    exact minSlack_eq_boundaryDist N b hN hC hx
  rw [Measure.map_congr hmap]
  change interiorSlackLaw N b=volume.withDensity (radiusTailDensity μ)
  apply Measure.ext_of_Ici
  intro v
  by_cases hv : 0≤v
  · rw [interiorSlackLaw_tail N b hC hpos hv,radiusTailDensity_tail μ hi hv,←hF v hv]
  · have hv' := le_of_not_ge hv
    have hν0 : (volume.withDensity (radiusTailDensity μ)) (Ici 0)=1 := by
      rw [radiusTailDensity_tail μ hi le_rfl,←hF 0 le_rfl,erosionFraction_zero N b hpos,ENNReal.ofReal_one]
    have hν : (volume.withDensity (radiusTailDensity μ)) (Ici v)=(volume.withDensity (radiusTailDensity μ)) (Ici 0) := by
      rw [withDensity_apply _ measurableSet_Ici,withDensity_apply _ measurableSet_Ici,radiusTailDensity,
        lintegral_indicator measurableSet_Ici,lintegral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici,
        Measure.restrict_restrict measurableSet_Ici,inter_eq_left.mpr (Ici_subset_Ici.mpr hv'),inter_self]
    rw [interiorSlackLaw_negative_tail N b hC hpos hv',hν,hν0]

end AcuteSets
