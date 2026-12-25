import R411.ThinSphereMarginal
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal Pointwise
noncomputable section
set_option maxHeartbeats 2200000

lemma thinNormalize_pos_smul {k : ℕ} (base : ThinSphere k) {t : ℝ} (ht : 0<t) (z : DVec k) :
    thinNormalize base (t•z)=thinNormalize base z := by
  by_cases hz : z=0
  · simp [hz]
  · have htz : t•z≠0 := smul_ne_zero ht.ne' hz
    apply Subtype.ext
    rw [thinNormalize_val base _ htz,thinNormalize_val base _ hz,norm_smul,Real.norm_eq_abs,abs_of_pos ht,smul_smul]
    congr 1
    field_simp [ht.ne',norm_ne_zero_iff.mpr hz]

def thinRadiusDirectionLaw {k : ℕ} (base : ThinSphere k) : Measure (ℝ×ThinSphere k) :=
  Measure.map (fun z : DVec k=>(‖z‖,thinNormalize base z)) (thinBallProbability k)

instance thinRadiusDirectionLaw_prob {k : ℕ} (base : ThinSphere k) : IsProbabilityMeasure (thinRadiusDirectionLaw base) :=
  isProbabilityMeasure_map (measurable_norm.prodMk (thinNormalize_measurable base)).aemeasurable

def thinRadiusCDF (k : ℕ) (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((max 0 (min 1 t))^k)

lemma thinRadiusDirectionLaw_rectangle {k : ℕ} (base : ThinSphere k) (t : ℝ)
    {A : Set (ThinSphere k)} (hA : MeasurableSet A) :
    thinRadiusDirectionLaw base (Iic t ×ˢ A)=thinRadiusCDF k t*thinSphereReference base A := by
  have hk : 0<k := by
    by_contra! H
    haveI : Subsingleton (DVec k) := by
      have h : k=0 := by omega
      subst k
      infer_instance
    have H' := thinSphere_norm base
    rw [Subsingleton.elim base.val 0,norm_zero] at H'
    norm_num at H'
  letI := thinNontrivial_of_sphere base
  let C := thinNormalize base ⁻¹' A
  have hC : MeasurableSet C := (thinNormalize_measurable base) hA
  have Hmass : thinSphereReference base A=(volume (ball (0:DVec k) 1))⁻¹*volume (C∩ball 0 1) := by
    rw [thinSphereReference,Measure.map_apply (thinNormalize_measurable base) hA,thinBallProbability,
      Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hC]
  have Hjoint : thinRadiusDirectionLaw base (Iic t ×ˢ A)=
      thinBallProbability k (closedBall 0 t∩C) := by
    unfold thinRadiusDirectionLaw
    rw [Measure.map_apply (measurable_norm.prodMk (thinNormalize_measurable base)) (measurableSet_Iic.prod hA)]
    congr 1
    ext z
    simp [mem_preimage,C,mem_closedBall,dist_zero_right]
  rw [Hjoint,Hmass]
  by_cases ht : t≤0
  · rw [thinRadiusCDF,max_eq_left ((min_le_right _ _).trans ht),zero_pow hk.ne',ENNReal.ofReal_zero,zero_mul]
    have hsub : closedBall (0:DVec k) t∩C⊆{0} := by
      rintro z ⟨hz,_⟩
      have HH : ‖z‖≤0 := by rw [mem_closedBall,dist_zero_right] at hz; exact hz.trans ht
      exact mem_singleton_iff.mpr (norm_eq_zero.mp (le_antisymm HH (norm_nonneg _)))
    exact le_antisymm ((measure_mono hsub).trans (by
      have H := thinBallProbability_ac k (show volume ({0}:Set (DVec k))=0 from measure_singleton _)
      rw [H])) (zero_le _)
  have ht' : 0<t := lt_of_not_ge ht
  by_cases h1 : 1≤t
  · have H : (closedBall (0:DVec k) t∩C)∩ball 0 1=C∩ball 0 1 := by
      ext z
      constructor
      · rintro ⟨⟨hz,hc⟩,hb⟩; exact ⟨hc,hb⟩
      · rintro ⟨hc,hb⟩
        exact ⟨⟨ball_subset_closedBall.trans (closedBall_subset_closedBall h1) hb,hc⟩,hb⟩
    rw [thinRadiusCDF,min_eq_left h1,max_eq_right zero_le_one,one_pow,ENNReal.ofReal_one,one_mul,
      thinBallProbability,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply (measurableSet_closedBall.inter hC),H]
  have h1' : t<1 := lt_of_not_ge h1
  have hNull : thinBallProbability k (sphere (0:DVec k) t)=0 :=
    thinBallProbability_ac k (Measure.addHaar_sphere volume 0 t)
  have hAE : (closedBall (0:DVec k) t∩C : Set (DVec k))=ᵐ[thinBallProbability k] (ball 0 t∩C : Set (DVec k)) := by
    have hh : ∀ᵐ z : DVec k ∂thinBallProbability k,z∉sphere 0 t := by rw [ae_iff]; simp only [not_not]; exact hNull
    filter_upwards [hh] with z hz
    change (z∈closedBall 0 t ∧ z∈C)=(z∈ball 0 t ∧ z∈C)
    simp only [mem_closedBall,mem_ball,dist_zero_right] at *
    have hne : ‖z‖≠t := by simpa using hz
    rw [le_iff_lt_or_eq,or_iff_left hne]
  rw [measure_congr hAE,thinBallProbability,Measure.smul_apply,smul_eq_mul,
    Measure.restrict_apply (measurableSet_ball.inter hC)]
  have H : (ball (0:DVec k) t∩C)∩ball 0 1=ball 0 t∩C :=
    inter_eq_left.mpr (Set.inter_subset_left.trans (ball_subset_ball h1'.le))
  have hScale : ball (0:DVec k) t∩C=t • (ball (0:DVec k) 1∩C) := by
    ext z
    rw [mem_smul_set_iff_inv_smul_mem₀ ht'.ne']
    simp only [mem_inter_iff,mem_ball,dist_zero_right,C,mem_preimage]
    rw [thinNormalize_pos_smul base (inv_pos.mpr ht'),norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht'),
      inv_mul_lt_iff₀ ht',mul_one]
  rw [H,hScale,Measure.addHaar_smul_of_nonneg volume ht'.le,finrank_euclideanSpace_fin,
    thinRadiusCDF,min_eq_right h1'.le,max_eq_right ht'.le]
  rw [inter_comm (ball (0:DVec k) 1) C]
  ac_rfl

def thinRadiusDensity (k : ℕ) (t : ℝ) := ENNReal.ofReal ((k:ℝ)*t^(k-1))

def thinRadiusLaw (k : ℕ) : Measure ℝ :=
  (volume.restrict (Ioo 0 1)).withDensity (thinRadiusDensity k)

lemma thinRadiusDensity_Ioc {k : ℕ} (hk : 0<k) {b : ℝ} (hb : 0≤b) :
    (∫⁻ t in Ioc 0 b,thinRadiusDensity k t)=ENNReal.ofReal (b^k) := by
  unfold thinRadiusDensity
  have hIntegrable : IntegrableOn (fun t : ℝ=>(k:ℝ)*t^(k-1)) (Ioc 0 b) :=
    (continuous_const.mul (continuous_id.pow (k-1))).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hIntegrable]
  · rw [← intervalIntegral.integral_of_le hb,intervalIntegral.integral_const_mul,integral_pow]
    congr 1
    have hk' : 1≤k := by omega
    rw [show k-1+1=k by omega,Nat.cast_sub hk']
    simp [zero_pow hk.ne',show (k:ℝ)≠0 by positivity]
    field_simp
  · filter_upwards [self_mem_ae_restrict (measurableSet_Ioc : MeasurableSet (Ioc (0:ℝ) b))] with t ht
    exact mul_nonneg (by positivity) (pow_nonneg ht.1.le _)

lemma thinRadiusLaw_Iic {k : ℕ} (hk : 0<k) (t : ℝ) :
    thinRadiusLaw k (Iic t)=thinRadiusCDF k t := by
  unfold thinRadiusLaw thinRadiusCDF
  rw [withDensity_apply _ measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic]
  by_cases ht : t≤0
  · rw [show Iic t∩Ioo (0:ℝ) 1=∅ by ext z; simp only [mem_inter_iff,mem_Iic,mem_Ioo,mem_empty_iff_false]; exact ⟨fun h=>not_lt_of_ge (h.1.trans ht) h.2.1,False.elim⟩,
      Measure.restrict_empty,lintegral_zero_measure,max_eq_left ((min_le_right _ _).trans ht),zero_pow hk.ne',ENNReal.ofReal_zero]
  have ht' : 0<t := lt_of_not_ge ht
  by_cases h1 : 1≤t
  · rw [show Iic t∩Ioo (0:ℝ) 1=Ioo 0 1 from inter_eq_right.mpr (fun z hz=>hz.2.le.trans h1),
      Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ:=(volume:Measure ℝ))),thinRadiusDensity_Ioc hk (by norm_num),
      min_eq_left h1,max_eq_right zero_le_one]
  have h1' : t<1 := lt_of_not_ge h1
  rw [show Iic t∩Ioo (0:ℝ) 1=Ioc 0 t by
    ext z; simp only [mem_inter_iff,mem_Iic,mem_Ioo,mem_Ioc]
    exact ⟨fun h=>⟨h.2.1,h.1⟩,fun h=>⟨h.2,h.1,h.2.trans_lt h1'⟩⟩,
    thinRadiusDensity_Ioc hk ht'.le,min_eq_right h1'.le,max_eq_right ht'.le]

lemma thinRadiusLaw_prob {k : ℕ} (hk : 0<k) : IsProbabilityMeasure (thinRadiusLaw k) := by
  constructor
  unfold thinRadiusLaw
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ:=volume)),thinRadiusDensity_Ioc hk (by norm_num)]
  simp

lemma thinRadiusLaw_le_uniform (k : ℕ) : thinRadiusLaw k≤(k:ℝ≥0∞) • volume.restrict (Icc 0 1) := by
  apply Measure.le_iff.mpr
  intro A hA
  unfold thinRadiusLaw
  rw [withDensity_apply _ hA,Measure.restrict_restrict hA,Measure.smul_apply,smul_eq_mul,
    Measure.restrict_apply hA]
  have hB : (∫⁻ t in A∩Ioo (0:ℝ) 1,thinRadiusDensity k t)≤∫⁻ _ in A∩Ioo (0:ℝ) 1,(k:ℝ≥0∞) := by
    apply lintegral_mono_ae
    filter_upwards [self_mem_ae_restrict (hA.inter measurableSet_Ioo)] with t ht
    unfold thinRadiusDensity
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [pow_le_one₀ (n:=k-1) ht.2.1.le ht.2.2.le])
  refine hB.trans ?_
  rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  exact mul_le_mul_left' (measure_mono (inter_subset_inter_right _ Ioo_subset_Icc_self)) _

/-- Actual product probability law of radius and direction in the
uniform unit Euclidean ball. All Borel sets, not merely continuous
functions: compare radial distribution functions for each spherical
Borel set and use product measure uniqueness. -/
theorem thinRadiusDirectionLaw_product {k : ℕ} (base : ThinSphere k) :
    thinRadiusDirectionLaw base=(thinRadiusLaw k).prod (thinSphereReference base) := by
  have hk : 0<k := by
    by_contra! H
    haveI : Subsingleton (DVec k) := by
      have h : k=0 := by omega
      subst k
      infer_instance
    have H' := thinSphere_norm base
    rw [Subsingleton.elim base.val 0,norm_zero] at H'
    norm_num at H'
  letI := thinRadiusLaw_prob hk
  symm
  apply Measure.prod_eq
  intro B A hB hA
  let μ := thinRadiusDirectionLaw base
  let F : ℝ×ThinSphere k→ℝ := Prod.fst
  let ν := Measure.map F (μ.restrict (univ×ˢ A))
  let muA := thinSphereReference base A • thinRadiusLaw k
  have hF : Measurable F := measurable_fst
  have hRect (D : Set ℝ) (hD : MeasurableSet D) : ν D=μ (D×ˢ A) := by
    rw [show ν=Measure.map F (μ.restrict (univ×ˢ A)) from rfl,Measure.map_apply hF hD,
      Measure.restrict_apply (hF hD)]
    congr 1
    ext z; simp [F]
  have hν : ν=muA := by
    apply Measure.ext_of_Iic
    intro t
    rw [hRect _ measurableSet_Iic,show μ=thinRadiusDirectionLaw base from rfl,thinRadiusDirectionLaw_rectangle base t hA,
      show muA=thinSphereReference base A • thinRadiusLaw k from rfl,Measure.smul_apply,smul_eq_mul,thinRadiusLaw_Iic hk,mul_comm]
  change μ (B×ˢ A)=_
  rw [← hRect B hB,hν]
  simp [muA,Measure.smul_apply,smul_eq_mul,mul_comm]

lemma thinSphere_reconstruction {k : ℕ} (base : ThinSphere k) (x : DVec k) :
    ‖x‖•(thinNormalize base x:DVec k)=x := by
  by_cases hx : x=0
  · simp [hx]
  · rw [thinNormalize_val base x hx,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),one_smul]

lemma thinBallProbability_polar {k : ℕ} (base : ThinSphere k) :
    thinBallProbability k=Measure.map (fun z : ℝ×ThinSphere k=>z.1•(z.2:DVec k))
      ((thinRadiusLaw k).prod (thinSphereReference base)) := by
  rw [← thinRadiusDirectionLaw_product base,thinRadiusDirectionLaw,Measure.map_map (by fun_prop)
    (measurable_norm.prodMk (thinNormalize_measurable base))]
  have H : (fun z : ℝ×ThinSphere k=>z.1•(z.2:DVec k)) ∘ (fun z : DVec k=>(‖z‖,thinNormalize base z))=id :=
    funext (thinSphere_reconstruction base)
  rw [H,Measure.map_id]

lemma thinRadius_prod_le {k : ℕ} (base : ThinSphere k) :
    (thinRadiusLaw k).prod (thinSphereReference base) ≤
      (k:ℝ≥0∞) • ((volume.restrict (Icc 0 1)).prod (thinSphereReference base)) := by
  rw [← Measure.prod_smul_left]
  apply Measure.le_iff.mpr
  intro S hS
  rw [Measure.prod_apply hS,Measure.prod_apply hS]
  exact lintegral_mono' (thinRadiusLaw_le_uniform k) (fun _=>le_rfl)

lemma thinBallProbability_polar_le {k : ℕ} (base : ThinSphere k) :
    thinBallProbability k≤(k:ℝ≥0∞) • Measure.map (fun z : ℝ×ThinSphere k=>z.1•(z.2:DVec k))
      ((volume.restrict (Icc 0 1)).prod (thinSphereReference base)) := by
  rw [thinBallProbability_polar base,← Measure.map_smul]
  exact Measure.map_mono (thinRadius_prod_le base) (by fun_prop)

lemma thinLineInterval_unit_split :
    lineIntervalProbability 1=(2:ℝ≥0∞)⁻¹ • ((volume.restrict (Icc (0:ℝ) 1))+
      Measure.map Neg.neg (volume.restrict (Icc (0:ℝ) 1))) := by
  have hN : Measure.map Neg.neg (volume.restrict (Icc (0:ℝ) 1))=volume.restrict (Icc (-1) 0) := by
    have H := (Measure.measurePreserving_neg (volume:Measure ℝ)).restrict_preimage (s:=Icc (-1:ℝ) 0) measurableSet_Icc
    rw [show Neg.neg ⁻¹' Icc (-1:ℝ) 0=Icc 0 1 by ext t; simp] at H
    exact H.map_eq
  rw [hN,lineIntervalProbability,show ENNReal.ofReal (1/(2*(1:ℝ)))=(2:ℝ≥0∞)⁻¹ by rw [ENNReal.ofReal_div_of_pos (by positivity)]; norm_num [one_div]]
  congr 1
  rw [← Measure.restrict_union₀ (show AEDisjoint volume (Icc (0:ℝ) 1) (Icc (-1) 0) from by
    unfold AEDisjoint
    have H : Icc (0:ℝ) 1∩Icc (-1) 0={0} := by ext t; simp; constructor <;> intro h <;> aesop (add safe forward le_antisymm)
    rw [H,measure_singleton]) measurableSet_Icc.nullMeasurableSet]
  congr 1
  ext t
  simp
  constructor
  · intro h
    by_cases ht : 0≤t <;> [exact Or.inl ⟨ht,h.2⟩; exact Or.inr ⟨h.1,le_of_lt (not_le.mp ht)⟩]
  · rintro (h|h) <;> constructor <;> linarith [h.1,h.2]

/-- For a reflection-invariant direction probability, radial uniform
[0,1] and signed uniform [-1,1] induce the same actual vector law. -/
lemma thinPositiveRadius_eq_signed {k : ℕ} (base : ThinSphere k) :
    Measure.map (fun z : ℝ×ThinSphere k=>z.1•(z.2:DVec k)) ((volume.restrict (Icc 0 1)).prod (thinSphereReference base))=
      Measure.map (fun z : ℝ×ThinSphere k=> -z.1•(z.2:DVec k)) ((lineIntervalProbability 1).prod (thinSphereReference base)) := by
  let σ := thinSphereReference base
  let μ := volume.restrict (Icc (0:ℝ) 1)
  let F (z : ℝ×ThinSphere k) := z.1•(z.2:DVec k)
  let G (z : ℝ×ThinSphere k) := -z.1•(z.2:DVec k)
  let N := thinSphereAction ((LinearIsometryEquiv.neg ℝ : DVec k ≃ₗᵢ[ℝ] DVec k))
  have hN : Measure.map N σ=σ := thinSphereReference_invariant base _
  have hNM : Measurable N := (thinSphereAction_isometry _).continuous.measurable
  have hF : Measurable F := by fun_prop
  have hG : Measurable G := by fun_prop
  have hMF : Measure.map G (μ.prod σ)=Measure.map F (μ.prod σ) := by
    have H := Measure.map_prod_map μ σ measurable_id hNM
    rw [Measure.map_id,hN] at H
    rw [H,Measure.map_map hG (measurable_id.prodMap hNM)]
    have He : G ∘ Prod.map id N=F := by
      funext z
      change -(z.1)•(-(z.2:DVec k))=_
      simp [F]
    rw [He,← H]
  have hMG : Measure.map G ((Measure.map Neg.neg μ).prod σ)=Measure.map F (μ.prod σ) := by
    have H := Measure.map_prod_map μ σ measurable_neg measurable_id
    rw [Measure.map_id] at H
    rw [H,Measure.map_map hG (measurable_neg.prodMap measurable_id)]
    have He : G ∘ Prod.map Neg.neg id=F := by funext z; simp [G,F]
    rw [He]
  change Measure.map F (μ.prod σ)=Measure.map G ((lineIntervalProbability 1).prod σ)
  rw [thinLineInterval_unit_split,Measure.prod_smul_left,Measure.add_prod,Measure.map_smul,Measure.map_add _ _ hG,hMF,hMG]
  rw [← two_smul ℝ≥0∞,smul_smul,ENNReal.inv_mul_cancel (by norm_num) (by norm_num),one_smul]

/-- Exact unit-radius polar domination by the actual signed line
probability and uniform sphere direction. This is the measure-level
version of the original paper's polar k factor. -/
theorem thinBallProbability_signed_le {k : ℕ} (base : ThinSphere k) :
    thinBallProbability k≤(k:ℝ≥0∞) •
      Measure.map (fun z : ℝ×ThinSphere k=> -z.1•(z.2:DVec k))
        ((lineIntervalProbability 1).prod (thinSphereReference base)) := by
  rw [← thinPositiveRadius_eq_signed base]
  exact thinBallProbability_polar_le base

lemma thinBallProbability_scale {k : ℕ} {r : ℝ} (hr : 0<r) :
    Measure.map (fun z : DVec k=>r•z) (thinBallProbability k)=
      (volume (ball (0:DVec k) r))⁻¹ • volume.restrict (ball 0 r) := by
  ext S hS
  rw [thinBallProbability,Measure.map_apply (measurable_const_smul r) hS,
    Measure.smul_apply,smul_eq_mul,Measure.restrict_apply (hS.preimage (measurable_const_smul r)),
    Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hS]
  have hE : ((fun z : DVec k=>r•z) ⁻¹' S)∩ball 0 1=
      (fun z : DVec k=>r•z) ⁻¹' (S∩ball 0 r) := by
    ext z
    simp only [mem_inter_iff,mem_preimage,mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    rw [mul_lt_iff_lt_one_right hr]
  rw [hE,Measure.addHaar_preimage_smul volume hr.ne',finrank_euclideanSpace_fin,
    abs_of_nonneg (by positivity),Measure.addHaar_ball_of_pos volume 0 hr,finrank_euclideanSpace_fin,
    ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl ENNReal.ofReal_ne_top),
    ENNReal.ofReal_inv_of_pos (by positivity)]
  ac_rfl

lemma lineIntervalProbability_scale {r : ℝ} (hr : 0<r) :
    Measure.map (fun t : ℝ=>r*t) (lineIntervalProbability 1)=lineIntervalProbability r := by
  ext S hS
  have hm : Measurable (fun t : ℝ=>r*t) := measurable_const.mul measurable_id
  rw [Measure.map_apply hm hS,lineIntervalProbability,lineIntervalProbability,
    Measure.smul_apply,smul_eq_mul,Measure.restrict_apply (hS.preimage hm),
    Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hS]
  have hE : ((fun t : ℝ=>r*t) ⁻¹' S)∩Icc (-1) 1=(fun t : ℝ=>r•t) ⁻¹' (S∩Icc (-r) r) := by
    ext t
    simp only [mem_inter_iff,mem_preimage,mem_Icc,smul_eq_mul]
    constructor
    · rintro ⟨hS',h1,h2⟩
      refine ⟨hS',?_,?_⟩ <;> nlinarith [mul_le_mul_of_nonneg_left h1 hr.le,mul_le_mul_of_nonneg_left h2 hr.le]
    · rintro ⟨hS',h1,h2⟩
      refine ⟨hS',?_,?_⟩
      · exact le_of_mul_le_mul_left (by simpa using h1) hr
      · exact le_of_mul_le_mul_left (by simpa using h2) hr
  rw [hE,Measure.addHaar_preimage_smul volume hr.ne',Module.finrank_self, pow_one,abs_of_nonneg (by positivity),
    ← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp [hr.ne']

/-- Actual arbitrary-radius normalized disk measure is dominated by the
signed line parameter with the proven uniform sphere direction law.
No external polar-coordinate theorem is used. -/
theorem thinDiskProbability_polar_signed {k m : ℕ} (W : ActualGrassmannian k m) (base : ThinSphere k)
    {r : ℝ} (hr : 0<r) :
    thinDiskProbability W r≤(k:ℝ≥0∞) • Measure.map
      (fun z : ℝ×ThinSphere k=> -z.1•actualPlaneFrame W z.2.val)
      ((lineIntervalProbability r).prod (thinSphereReference base)) := by
  let L := actualPlaneFrame W
  let R (z : DVec k) := r•z
  let F (z : ℝ×ThinSphere k) : DVec k := -z.1•z.2.val
  let G (z : ℝ×ThinSphere k) : DVec m := -z.1•L z.2.val
  have hmR : Measurable R := measurable_const_smul r
  have hmL : Measurable L := L.continuous.measurable
  have hmF : Measurable F := by fun_prop
  have hmG : Measurable G := by fun_prop
  have H := Measure.map_mono (thinBallProbability_signed_le base) hmR
  rw [Measure.map_smul,thinBallProbability_scale hr] at H
  have H' := Measure.map_mono H hmL
  simp only [Measure.map_smul] at H'
  rw [Measure.map_map hmR hmF,Measure.map_map hmL (hmR.comp hmF)] at H'
  unfold thinDiskProbability
  rw [Measure.map_smul]
  letI : IsFiniteMeasure (lineIntervalProbability 1) := ⟨by
    rw [lineIntervalProbability,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
  have hmS : Measurable (fun t : ℝ=>r*t) := measurable_const.mul measurable_id
  change (volume (ball (0:DVec k) r))⁻¹ • Measure.map L (volume.restrict (ball 0 r))≤
    (k:ℝ≥0∞) • Measure.map G ((lineIntervalProbability r).prod (thinSphereReference base))
  rw [← lineIntervalProbability_scale hr,← Measure.map_id (μ:=thinSphereReference base),
    Measure.map_prod_map _ _ hmS measurable_id,Measure.map_map hmG (hmS.prodMap measurable_id)]
  have He : G ∘ Prod.map (fun t : ℝ=>r*t) id = L ∘ R ∘ F := by
    funext z
    change -(r*z.1)•L z.2.val=L (r•(-z.1•z.2.val))
    rw [map_smul,map_smul,smul_smul]
    congr 1
    ring
  rw [He]
  exact H'

end
end R411
