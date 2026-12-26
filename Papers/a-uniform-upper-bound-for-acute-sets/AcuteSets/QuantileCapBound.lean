import AcuteSets.DirectionalQuantile

noncomputable section
namespace AcuteSets
open Set MeasureTheory Filter
open scoped InnerProductSpace ENNReal Pointwise
variable {n : ℕ}

/-- Bounded real functions restricted to a bounded interval have true
Bochner integrals; monotonicity is needed only for measurability. -/
theorem bounded_monotone_integrable {Q : ℝ→ℝ} (hQ : Monotone Q)
    {L R : ℝ} (hb : ∀ x,Q x∈Icc L R) (a b : ℝ) : IntegrableOn Q (Ioo a b) volume := by
  haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo a b)) := ⟨by simp⟩
  apply (integrable_const (max |L| |R|)).mono'
  · exact hQ.measurable.aestronglyMeasurable
  apply ae_of_all
  intro x
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le L).trans (hb x).1),
    (hb x).2.trans ((le_abs_self R).trans (le_max_right _ _))⟩

theorem bounded_monotone_integrable_neg {Q : ℝ→ℝ} (hQ : Monotone Q)
    {L R : ℝ} (hb : ∀ x,Q x∈Icc L R) (a b : ℝ) : IntegrableOn (fun x=>-Q x) (Ioo a b) volume :=
  (bounded_monotone_integrable hQ hb a b).neg

/-- Exact scaling on the open probability interval. -/
theorem quantile_scale_integral (Q : ℝ→ℝ) {r : ℝ} (hr : 0<r) :
    r*(∫ u in Ioo 0 1,Q (r*u))=∫ t in Ioo 0 r,Q t := by
  rw [←integral_Ioc_eq_integral_Ioo,←integral_Ioc_eq_integral_Ioo,
    ←intervalIntegral.integral_of_le zero_le_one,←intervalIntegral.integral_of_le hr.le,
    intervalIntegral.integral_comp_mul_left Q hr.ne',smul_eq_mul,mul_zero,mul_one,←mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]

/-- The normalized Lebesgue law of a true compact body integrates every
continuous scalar function of a projection. -/
theorem compact_normalized_integrable {C : Set (Point (n+1))} (hC : IsCompact C)
    (hpos : 0<volume.real C) (f : Point (n+1)→ℝ) (hf : Continuous f) :
    Integrable f (normalizedBody C) :=
  (hf.continuousOn.integrableOn_compact hC).smul_measure (ENNReal.inv_ne_top.mpr (ENNReal.toReal_pos_iff.mp hpos).1.ne')

/-- Actual cap comparison for arbitrary compact B,D with B−B=2D in the
chosen transformed coordinates. -/
theorem generic_matching_cap_mass {A G B D : Set (Point (n+1))}
    (hA : MeasurableSet A) (hG : MeasurableSet G) (hD : MeasurableSet D)
    (hAB : A⊆B) (hGB : G⊆B) (hBD : B-B=(2:ℝ) • D)
    (he : volume A=volume G) (a : Point (n+1)) (t s : ℝ)
    (ht : ∀ x∈A,t≤⟪a,x⟫_ℝ) (hs : ∀ x∈G,⟪a,x⟫_ℝ≤s) :
    volume A≤volume (D∩{x | (t-s)/2≤⟪a,x⟫_ℝ}) := by
  apply halfDifference_equalVolume hA hG
    (hD.inter (measurableSet_le measurable_const (continuous_const.inner continuous_id).measurable)) he
  have hsub : (1/2:ℝ) • A+(1/2:ℝ) • (-G)⊆D := by
    rw [←smul_add,←sub_eq_add_neg]
    have h : A-G⊆B-B := by
      rintro _ ⟨p,hp,q,hq,rfl⟩
      exact sub_mem_sub (hAB hp) (hGB hq)
    have hh : (1/2:ℝ) • (A-G)⊆(1/2:ℝ) • (B-B) := by
      rintro _ ⟨x,hx,rfl⟩
      exact smul_mem_smul_set (h hx)
    rwa [hBD,smul_smul,show (1/2:ℝ)*2=1 by norm_num,one_smul] at hh
  intro x hx
  refine ⟨hsub hx,?_⟩
  rcases hx with ⟨u,⟨p,hp,rfl⟩,v,⟨z,hz,rfl⟩,rfl⟩
  have hq : -z∈G := by simpa using hz
  change (t-s)/2≤⟪a,(1/2:ℝ) • p+(1/2:ℝ) • z⟫_ℝ
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,show z=-(-z) by simp,inner_neg_right]
  linarith [ht p hp,hs (-z) hq]

/-- Negative-part moment equals half the absolute moment under a true
mean-zero law. -/
theorem compact_negpart_integral {D : Set (Point (n+1))} (hD : IsCompact D)
    (hpos : 0<volume.real D) (a : Point (n+1))
    (hmean : ∫ x,⟪a,x⟫_ℝ ∂normalizedBody D=0) :
    (∫ x,max (-⟪a,x⟫_ℝ) 0 ∂normalizedBody D)=(∫ x,|⟪a,x⟫_ℝ| ∂normalizedBody D)/2 := by
  have hi := compact_normalized_integrable hD hpos (fun x=>⟪a,x⟫_ℝ) (continuous_const.inner continuous_id)
  have hj := compact_normalized_integrable hD hpos (fun x=>|⟪a,x⟫_ℝ|) (continuous_const.inner continuous_id).abs
  have he : (fun x : Point (n+1)=>max (-⟪a,x⟫_ℝ) 0)=fun x=>(|⟪a,x⟫_ℝ|-⟪a,x⟫_ℝ)/2 := by
    funext x
    by_cases h : 0≤⟪a,x⟫_ℝ
    · rw [max_eq_right (neg_nonpos.mpr h),abs_of_nonneg h,sub_self,zero_div]
    · have hn := le_of_not_ge h
      rw [max_eq_left (neg_nonneg.mpr hn),abs_of_nonpos hn]
      ring
  rw [he,integral_div,integral_sub hj hi,hmean,sub_zero]

/-- Exact integrated equal-volume cap comparison of the published Lemma
2.2, proved using real quantiles, actual compact bodies and true BM.
The same theorem works for all equal positive-volume subfamilies A,G. -/
theorem compact_cap_mean_bound {A G B D : Set (Point (n+1))}
    (hA : IsCompact A) (hG : IsCompact G) (hD : IsCompact D)
    (hApos : 0<volume.real A) (hDpos : 0<volume.real D)
    (hAG : volume.real A=volume.real G) (hAD : volume.real A≤volume.real D)
    (hAB : A⊆B) (hGB : G⊆B) (hBD : B-B=(2:ℝ) • D)
    {a : Point (n+1)} (ha : ‖a‖=1)
    (hmean : ∫ x,⟪a,x⟫_ℝ ∂normalizedBody D=0) :
    (volume.real A/volume.real D)*((∫ x,⟪a,x⟫_ℝ ∂normalizedBody A)-
      (∫ x,⟪a,x⟫_ℝ ∂normalizedBody G)) ≤ ∫ x,|⟪a,x⟫_ℝ| ∂normalizedBody D := by
  have hGpos : 0<volume.real G := hAG ▸ hApos
  have hnega : ‖-a‖=1 := by rwa [norm_neg]
  obtain ⟨QA,hQA,hQAlaw,hQAcap,_,LA,RA,hQAb⟩ := directional_quantile_representation hA hApos hnega
  obtain ⟨QG,hQG,hQGlaw,hQGcap,_,LG,RG,hQGb⟩ := directional_quantile_representation hG hGpos ha
  obtain ⟨QD,hQD,hQDlaw,_,hQDle,LD,RD,hQDb⟩ := directional_quantile_representation hD hDpos hnega
  let r := volume.real A/volume.real D
  have hr : 0<r := div_pos hApos hDpos
  have hr1 : r≤1 := (div_le_one hDpos).mpr hAD
  have hpoint (u : ℝ) (hu : u∈Ioo (0:ℝ) 1) : QD (r*u)≤(QA u+QG u)/2 := by
    let A' := A∩{x | ⟪-a,x⟫_ℝ≤QA u}
    let G' := G∩{x | ⟪a,x⟫_ℝ≤QG u}
    have hA' : IsCompact A' := hA.inter_right (isClosed_le (continuous_const.inner continuous_id) continuous_const)
    have hG' : IsCompact G' := hG.inter_right (isClosed_le (continuous_const.inner continuous_id) continuous_const)
    have hAeq : volume.real A'=u*volume.real A := hQAcap u hu
    have hGeq : volume.real G'=u*volume.real G := hQGcap u hu
    have hvol : volume A'=volume G' := (ENNReal.toReal_eq_toReal hA'.measure_ne_top hG'.measure_ne_top).mp (by rw [←measureReal_def,←measureReal_def,hAeq,hGeq,hAG])
    have hcap := generic_matching_cap_mass hA'.measurableSet hG'.measurableSet hD.measurableSet
      (inter_subset_left.trans hAB) (inter_subset_left.trans hGB) hBD hvol a (-QA u) (QG u)
      (by intro x hx; have hh:=hx.2; change ⟪-a,x⟫_ℝ≤QA u at hh; rw [inner_neg_left] at hh; linarith)
      (by intro x hx; exact hx.2)
    have he : D∩{x | (-QA u-QG u)/2≤⟪a,x⟫_ℝ}=D∩{x | ⟪-a,x⟫_ℝ≤(QA u+QG u)/2} := by
      ext x; simp only [mem_inter_iff,mem_setOf_eq,inner_neg_left]; constructor <;> rintro ⟨hx,hy⟩ <;> exact ⟨hx,by linarith⟩
    rw [he] at hcap
    have hcap' := (ENNReal.toReal_le_toReal hA'.measure_ne_top (hD.inter_right (isClosed_le (continuous_const.inner continuous_id) continuous_const)).measure_ne_top).mpr hcap
    apply hQDle (r*u) ⟨mul_pos hr hu.1,by nlinarith [mul_le_mul_of_nonneg_right hr1 hu.1.le,hu.2]⟩ ((QA u+QG u)/2)
    change r*u*volume.real D≤volume.real (D∩{x | ⟪-a,x⟫_ℝ≤(QA u+QG u)/2})
    have hre : r*u*volume.real D=u*volume.real A := by dsimp [r]; field_simp [hDpos.ne']; ring
    rwa [hre,←hAeq,measureReal_def,measureReal_def]
  have hiA := bounded_monotone_integrable hQA hQAb 0 1
  have hiG := bounded_monotone_integrable hQG hQGb 0 1
  have hmD : Monotone (fun u=>QD (r*u)) := hQD.comp (fun _ _ h=>mul_le_mul_of_nonneg_left h hr.le)
  have hiD := bounded_monotone_integrable hmD (fun u=>hQDb (r*u)) 0 1
  have hcmp := setIntegral_mono_on (hiD.const_mul 2) (hiA.add hiG) measurableSet_Ioo
    (fun u hu=>by change 2*QD (r*u)≤QA u+QG u; linarith [hpoint u hu])
  rw [integral_const_mul] at hcmp
  change 2*(∫ u in Ioo 0 1,QD (r*u))≤∫ u in Ioo 0 1,QA u+QG u at hcmp
  rw [integral_add hiA hiG] at hcmp
  have hAA := directional_quantile_integral hQA hQAlaw id continuous_id.stronglyMeasurable
  have hGG := directional_quantile_integral hQG hQGlaw id continuous_id.stronglyMeasurable
  simp only [id,inner_neg_left,integral_neg] at hAA hGG
  rw [hAA,hGG] at hcmp
  have hpneg : r*(∫ u in Ioo 0 1,-QD (r*u))≤∫ u in Ioo 0 1,max (-QD u) 0 := by
    rw [quantile_scale_integral (fun t=>-QD t) hr]
    have hi : IntegrableOn (fun u=>max (-QD u) 0) (Ioo 0 1) := by
      apply (bounded_monotone_integrable hQD hQDb 0 1).norm.mono' ((hQD.measurable.neg.max measurable_const).aestronglyMeasurable)
      apply ae_of_all
      intro u
      rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _),Real.norm_eq_abs]
      exact max_le (neg_le_abs _) (abs_nonneg _)
    have hs : Ioo (0:ℝ) r⊆Ioo 0 1 := Ioo_subset_Ioo_right hr1
    exact (setIntegral_mono_on (bounded_monotone_integrable_neg hQD hQDb 0 r) (hi.mono_set hs)
      measurableSet_Ioo (fun u _=>le_max_left _ _)).trans
      (setIntegral_mono_set hi (ae_of_all _ (fun u=>le_max_right _ _)) (ae_of_all _ hs))
  rw [integral_neg] at hpneg
  have hDint := directional_quantile_integral hQD hQDlaw (fun t=>max (-t) 0) (continuous_neg.max continuous_const).stronglyMeasurable
  simp only [inner_neg_left,neg_neg] at hDint
  -- QD is a quantile of the negative projection, so its negative part
  -- transports to the positive part of the original projection.
  have hmeanNeg : ∫ x,⟪-a,x⟫_ℝ ∂normalizedBody D=0 := by
    simp only [inner_neg_left,integral_neg,hmean,neg_zero]
  have hmoment := compact_negpart_integral hD hDpos (-a) hmeanNeg
  simp only [inner_neg_left,neg_neg,abs_neg] at hmoment
  rw [hDint,hmoment] at hpneg
  have hh := mul_le_mul_of_nonneg_left hcmp hr.le
  change r*((∫ x,⟪a,x⟫_ℝ ∂normalizedBody A)-(∫ x,⟪a,x⟫_ℝ ∂normalizedBody G))≤_
  linarith [hh,hpneg]

end AcuteSets
