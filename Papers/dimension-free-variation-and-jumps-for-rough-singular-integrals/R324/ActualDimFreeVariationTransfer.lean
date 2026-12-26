import R324.ActualVariationTransfer
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2200000
variable {n N:ℕ}

theorem actual_planar_variation_slice {p q C:ℝ}(hPlane:PlanarFiniteVariationAt p q C)
    (ε:Time N→ℝ)(R:ℝ)(hε:Monotone ε)(hR:∀i,0<ε i∧ε i<R)
    {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)
    (Q:O (n+2))(hKzero:(∫z,frameKernelComplex Ω Q z ∂circleProb)=0)
    {A:ℝ}(hA:0<A)(hMod:orliczModular circleProb (frameKernelComplex Ω Q) A≤1):
    (∫⁻x,(finiteVariationPower (fun i=>planarTruncation Ω f Q (ε i) R x) q)^(p/q) ∂volume)≤
      ENNReal.ofReal ((C*A)^p)*(∫⁻x,ENNReal.ofReal (‖f x‖^p) ∂volume):=by
  let F:Vec (n+2)→ℝ≥0∞:=fun x=>(finiteVariationPower (fun i=>planarTruncation Ω f Q (ε i) R x) q)^(p/q)
  let G:Vec (n+2)→ℝ≥0∞:=fun x=>ENNReal.ofReal (‖f x‖^p)
  have hF:Measurable F:=(finiteVariationPower_measurable _
    (fun i=>(planarTruncation_joint_measurable hmΩ hmf (ε i) R).comp (measurable_const.prodMk measurable_id)) q).pow_const (p/q)
  have hG:Measurable G:=(hmf.norm.pow_const _).ennreal_ofReal
  have hMP:=frameChart_volume_preserving Q
  have hEqF:(∫⁻x,F x ∂(volume:Measure (Vec (n+2))))=
      ∫⁻z:Vec 2×Vec n,F (frameChart Q z) ∂(volume:Measure (Vec 2)).prod (volume:Measure (Vec n)):=by
    rw [←hMP.map_eq,lintegral_map hF hMP.measurable]
  have hEqG:(∫⁻x,G x ∂(volume:Measure (Vec (n+2))))=
      ∫⁻z:Vec 2×Vec n,G (frameChart Q z) ∂(volume:Measure (Vec 2)).prod (volume:Measure (Vec n)):=by
    rw [←hMP.map_eq,lintegral_map hG hMP.measurable]
  change (∫⁻x,F x ∂volume)≤ENNReal.ofReal ((C*A)^p)*(∫⁻x,G x ∂volume)
  rw [hEqF,hEqG]
  change (∫⁻z,(F ∘ frameChart Q) z ∂(volume:Measure (Vec 2)).prod (volume:Measure (Vec n)))≤
    ENNReal.ofReal ((C*A)^p)*(∫⁻z,(G ∘ frameChart Q) z ∂(volume:Measure (Vec 2)).prod (volume:Measure (Vec n)))
  rw [lintegral_prod_symm _ (hF.comp hMP.measurable).aemeasurable,
      lintegral_prod_symm _ (hG.comp hMP.measurable).aemeasurable]
  rw [←lintegral_const_mul'' _ (Measurable.lintegral_prod_left' (hG.comp hMP.measurable)).aemeasurable]
  apply lintegral_mono
  intro y
  have hKP:Measurable (frameKernelComplex Ω Q):=
    (frameKernel_joint_measurable hmΩ).comp (measurable_const.prodMk measurable_id)
  have hGP:Measurable (sliceFunction Q f y):=frame_slice_measurable Q hmf y
  have hB:∃M:ℝ,∀x:Vec 2,‖sliceFunction Q f y x‖≤M:=⟨M,fun x=>hM _⟩
  have hh:=hPlane N ε R hε hR (frameKernelComplex Ω Q) (sliceFunction Q f y) hKP hGP hKzero hB A hA hMod
  simpa only [F,G,Function.comp_apply,actual_slice_planarTruncation,sliceFunction] using hh

/-- Actual M/V transfer for finite physical truncations is direct via
tilted Haar averages and genuine variation Minkowski. The sole outstanding
analytic premise is literal planar variation. -/
theorem actual_dim_free_finite_variation_transfer {p q C:ℝ}(hp:1≤p)(hq:1≤q)
    (hC:0<C)(hPlane:PlanarFiniteVariationAt p q C)
    (ε:Time N→ℝ)(R:ℝ)(hε:Monotone ε)(hR:∀i,0<ε i∧ε i<R)
    {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0){M:ℝ}(hM:∀x,‖f x‖≤M)
    {A L:ℝ}(hA:0<A)(hL:0<L)(hMod:orliczModular (sphereLaw n) Ω A≤1)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^p) ∂volume)≤ENNReal.ofReal (L^p)):
    (∫⁻x,(finiteVariationPower (fun i=>angularTruncation Ω f (ε i) R x) q)^(p/q) ∂volume)≤
      ENNReal.ofReal ((4*C*A*L)^p):=by
  have hp0:0<p:=zero_lt_one.trans_le hp
  have hq0:0<q:=zero_lt_one.trans_le hq
  have hΩ:Integrable Ω (sphereLaw n):=orlicz_g_integrable hmΩ hA (hMod.trans_lt ENNReal.one_lt_top)
  let a:O (n+2)×Vec (n+2)→Time N→ℂ:=fun p i=>planarTruncation Ω f p.1 (ε i) R p.2
  have ha:∀i,Measurable (fun p=>a p i):=fun i=>planarTruncation_joint_measurable hmΩ hmf _ _
  have hai:∀x i,Integrable (fun Q=>a (Q,x) i) (orthoHaar (n+2)):=fun x i=>
    planarTruncation_integrable_frame hmΩ hΩ hmf hM x (hR i).1 (hR i).2
  let w:O (n+2)→ℝ:=fun Q=>C*frameScale Ω A Q*L
  have hw:Measurable w:=(measurable_const.mul (frameScale_measurable hmΩ hA)).mul_const L
  have hwP:∀Q,0<w Q:=fun Q=>mul_pos (mul_pos hC (frameScale_pos Ω hA Q)) hL
  have hwI:Integrable w (orthoHaar (n+2)):=
    ((frameScale_integrable hmΩ hA hMod).const_mul C).mul_const L
  let H:ℝ:=∫Q,w Q ∂orthoHaar (n+2)
  have hH:0<H:=by
    have hLower:∀Q,C*(2*A)*L≤w Q:=by
      intro Q
      unfold w frameScale
      apply mul_le_mul_of_nonneg_right _ hL.le
      apply mul_le_mul_of_nonneg_left _ hC.le
      exact le_mul_of_one_le_right (by positivity) (le_max_left _ _)
    have hh:=integral_mono (integrable_const (C*(2*A)*L)) hwI hLower
    simp only [integral_const,Measure.real_def,measure_univ,ENNReal.toReal_one,one_smul] at hh
    exact (by positivity:0<C*(2*A)*L).trans_le hh
  have hHB:H≤4*C*A*L:=by
    unfold H w
    rw [integral_mul_const,integral_const_mul]
    have hh:∫Q,frameScale Ω A Q ∂orthoHaar (n+2)≤4*A:=(frame_actual_orlicz_budget hmΩ hA hMod).2.2.2
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hC.le) hL.le).trans_eq (by ring)
  have hInt:(∫⁻Q,ENNReal.ofReal (w Q) ∂orthoHaar (n+2))=ENNReal.ofReal H:=
    (ofReal_integral_eq_lintegral_ofReal hwI (Eventually.of_forall fun Q=>(hwP Q).le)).symm
  have hqs:q*(p/q)=p:=by field_simp [hq0.ne']
  have hJ:∀ᵐQ∂orthoHaar (n+2),∫⁻x,(finiteVariationPower (a (Q,x)) q)^(p/q) ∂volume≤
      ENNReal.ofReal ((w Q)^(q*(p/q))):=by
    filter_upwards [actual_frame_kernel_mean_zero hmΩ hΩ,frameScale_admissible_ae hmΩ hA hMod] with Q hQ hS
    rw [hqs]
    refine (actual_planar_variation_slice hPlane ε R hε hR hmΩ hmf hM Q hQ.2 (frameScale_pos Ω hA Q) hS).trans ?_
    refine (mul_le_mul_left' hInput _).trans_eq ?_
    rw [←ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg hC.le (frameScale_pos Ω hA Q).le) _),
      ←Real.mul_rpow (mul_nonneg hC.le (frameScale_pos Ω hA Q).le) hL.le]
  have hAvg:=actual_weighted_finite_variation_average volume (orthoHaar (n+2)) a ha hai w hw hwP H hH hInt hq
    (div_pos hp0 hq0) (by rw [hqs];exact hp) hJ
  have hEq:∀x i,angularTruncation Ω f (ε i) R x=∫Q,a (Q,x) i ∂orthoHaar (n+2):=fun x i=>
    actual_radial_annulus_representation hmΩ hΩ hZero hmf hM x (hR i).1 (hR i).2
  simp_rw [hEq]
  rw [hqs] at hAvg
  exact hAvg.trans (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hH.le hHB hp0.le))
end
end R324
