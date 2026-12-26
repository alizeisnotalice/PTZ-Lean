import R324.ActualWeightedFamilyMaxAverage
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 12000000
variable {n N:ℕ}

def finiteAngularMaxSq (Ω f:Vec (n+2)→ℂ)(r:Time N→ℝ)(x:Vec (n+2)):ℝ≥0∞:=
  familyMaxSq (fun p:Interval N=>angularTruncation Ω f (r p.1) (r p.2) x)
def finiteFrameMaxSq (Ω f:Vec (n+2)→ℂ)(Q:O (n+2))(r:Time N→ℝ)(x:Vec (n+2)):ℝ≥0∞:=
  familyMaxSq (fun p:Interval N=>planarTruncation Ω f Q (r p.1) (r p.2) x)

lemma actual_planar_max_slice_L2 (r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i)
    {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)
    (Q:O (n+2))(hKzero:(∫z,frameKernelComplex Ω Q z ∂circleProb)=0)
    {A:ℝ}(hA:0<A)(hMod:orliczModular circleProb (frameKernelComplex Ω Q) A≤1):
    (∫⁻x,finiteFrameMaxSq Ω f Q r x ∂volume)≤
      planarUnitMaxBudget*ENNReal.ofReal (A^2)*(∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume):=by
  let F:Vec (n+2)→ℝ≥0∞:=finiteFrameMaxSq Ω f Q r
  let G:Vec (n+2)→ℝ≥0∞:=fun x=>ENNReal.ofReal (‖f x‖^2)
  have hF:Measurable F:=familyMaxSq_measurable _
    (fun p=>(planarTruncation_joint_measurable hmΩ hmf (r p.1) (r p.2)).comp (measurable_const.prodMk measurable_id))
  have hG:Measurable G:=(hmf.norm.pow_const 2).ennreal_ofReal
  have hMP:=frameChart_volume_preserving Q
  have hEqF:(∫⁻x,F x ∂(volume:Measure (Vec (n+2))))=
      ∫⁻z:Vec 2×Vec n,F (frameChart Q z) ∂(volume:Measure (Vec 2)).prod (volume:Measure (Vec n)):=by
    rw [←hMP.map_eq,lintegral_map hF hMP.measurable]
  have hEqG:(∫⁻x,G x ∂(volume:Measure (Vec (n+2))))=
      ∫⁻z:Vec 2×Vec n,G (frameChart Q z) ∂(volume:Measure (Vec 2)).prod (volume:Measure (Vec n)):=by
    rw [←hMP.map_eq,lintegral_map hG hMP.measurable]
  change (∫⁻x,F x ∂volume)≤_
  rw [hEqF,show (∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume)=∫⁻x,G x ∂volume from rfl,hEqG]
  change (∫⁻z,(F ∘ frameChart Q) z ∂(volume:Measure (Vec 2)).prod (volume:Measure (Vec n)))≤
    planarUnitMaxBudget*ENNReal.ofReal (A^2)*(∫⁻z,(G ∘ frameChart Q) z ∂(volume:Measure (Vec 2)).prod (volume:Measure (Vec n)))
  rw [lintegral_prod_symm _ (hF.comp hMP.measurable).aemeasurable,
    lintegral_prod_symm _ (hG.comp hMP.measurable).aemeasurable,
    ←lintegral_const_mul'' _ (Measurable.lintegral_prod_left' (hG.comp hMP.measurable)).aemeasurable]
  apply lintegral_mono
  intro y
  have hKP:Measurable (frameKernelComplex Ω Q):=(frameKernel_joint_measurable hmΩ).comp (measurable_const.prodMk measurable_id)
  have hGP:Measurable (sliceFunction Q f y):=frame_slice_measurable Q hmf y
  have h:=actual_planar_max_raw_L2 hKP hKzero hA hMod r hr hr0 hGP (fun x=>hM (frameChart Q (x,y)))
  change (∫⁻x,finiteFrameMaxSq Ω f Q r (frameChart Q (x,y)))≤planarUnitMaxBudget*ENNReal.ofReal (A^2)*(∫⁻x,ENNReal.ofReal (‖f (frameChart Q (x,y))‖^2))
  unfold finiteFrameMaxSq familyMaxSq
  simp_rw [actual_slice_planarTruncation]
  exact h

/-- Unconditional dimension-independent strong L² maximal truncation
over any finite monotone positive radial set, all ordered inner/outer
pairs, actual rough measurable mean-zero angular input. -/
theorem actual_dim_free_finite_max_L2 (r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i)
    {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0){M:ℝ}(hM:∀x,‖f x‖≤M)
    {A:ℝ}(hA:0<A)(hMod:orliczModular (sphereLaw n) Ω A≤1):
    (∫⁻x,finiteAngularMaxSq Ω f r x)≤
      ENNReal.ofReal ((4*A)^2)*planarUnitMaxBudget*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
  have hΩ:Integrable Ω (sphereLaw n):=orlicz_g_integrable hmΩ hA (hMod.trans_lt ENNReal.one_lt_top)
  let a:O (n+2)×Vec (n+2)→Interval N→ℂ:=fun p i=>planarTruncation Ω f p.1 (r i.1) (r i.2) p.2
  have ha:∀i,Measurable (fun p=>a p i):=fun i=>planarTruncation_joint_measurable hmΩ hmf _ _
  have hai:∀x i,Integrable (fun Q=>a (Q,x) i) (orthoHaar (n+2)):=by
    intro x i
    by_cases h:r i.1<r i.2
    · exact planarTruncation_integrable_frame hmΩ hΩ hmf hM x (hr0 _) h
    · have he:Set.Ioc (r i.1) (r i.2)=∅:=Set.Ioc_eq_empty h
      simp [a,planarTruncation,radialResponse,he]
  let w:O (n+2)→ℝ:=frameScale Ω A
  have hw:Measurable w:=frameScale_measurable hmΩ hA
  have hwP:∀Q,0<w Q:=frameScale_pos Ω hA
  have hwI:Integrable w (orthoHaar (n+2)):=frameScale_integrable hmΩ hA hMod
  let H:ℝ:=∫Q,w Q ∂orthoHaar (n+2)
  have hH:0<H:=by
    have hLower:∀Q,2*A≤w Q:=by intro Q;unfold w frameScale;exact le_mul_of_one_le_right (by positivity) (le_max_left _ _)
    have hh:=integral_mono (integrable_const (2*A)) hwI hLower
    simp only [integral_const,Measure.real_def,measure_univ,ENNReal.toReal_one,one_smul] at hh
    exact (by positivity:0<2*A).trans_le hh
  have hHB:H≤4*A:=(frame_actual_orlicz_budget hmΩ hA hMod).2.2.2
  have hInt:(∫⁻Q,ENNReal.ofReal (w Q) ∂orthoHaar (n+2))=ENNReal.ofReal H:=
    (ofReal_integral_eq_lintegral_ofReal hwI (Eventually.of_forall fun Q=>(hwP Q).le)).symm
  let B:ℝ≥0∞:=planarUnitMaxBudget*(∫⁻x,ENNReal.ofReal (‖f x‖^2))
  have hRows:∀ᵐQ∂orthoHaar (n+2),(∫⁻x,familyMaxSq (a (Q,x)))≤ENNReal.ofReal ((w Q)^2)*B:=by
    filter_upwards [actual_frame_kernel_mean_zero hmΩ hΩ,frameScale_admissible_ae hmΩ hA hMod] with Q hQ hS
    have hh:=actual_planar_max_slice_L2 r hr hr0 hmΩ hmf hM Q hQ.2 (frameScale_pos Ω hA Q) hS
    exact hh.trans_eq (by unfold B w;ring)
  have h:=actual_weighted_family_max_average_L2 volume (orthoHaar (n+2)) a ha hai w hw hwP H hH hInt B hRows
  have he:∀x i,angularTruncation Ω f (r i.1) (r i.2) x=∫Q,a (Q,x) i ∂orthoHaar (n+2):=by
    intro x i
    by_cases h:r i.1<r i.2
    · exact actual_radial_annulus_representation hmΩ hΩ hZero hmf hM x (hr0 _) h
    · have he:Set.Ioc (r i.1) (r i.2)=∅:=Set.Ioc_eq_empty h
      simp [a,angularTruncation,planarTruncation,radialResponse,he]
  simp_rw [finiteAngularMaxSq,he]
  refine h.trans ?_
  unfold B
  rw [mul_assoc]
  exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hH.le hHB 2)) _
end
end R324
