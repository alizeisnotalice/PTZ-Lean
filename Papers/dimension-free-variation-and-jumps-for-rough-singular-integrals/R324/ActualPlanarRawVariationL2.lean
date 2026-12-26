import R324.ActualPlanarBoundedVariationL2
import R324.ActualPlanarRawJumpL2
import R324.ActualDimFreeVariationTransfer
import R324.ActualDimFreeJumpTransfer
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate BigOperators
noncomputable section
set_option maxHeartbeats 2400000

theorem actual_planar_unit_variation_raw_L2 {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0)(hMod:orliczModular circleProb K 1≤1)
    {N:ℕ}(r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i)(R:ℝ)(hR:∀i,r i≤R)
    {g:Vec 2→ℂ}(hmg:Measurable g){M:ℝ}(hM:∀x,‖g x‖≤M)
    {q:ℝ}(hq:2<q):
    (∫⁻x,(finiteVariationPower (fun i:Time N=>planeAnnulus K g (r i) R x) q)^(2/q))≤
      planarUnitVariationBudget q*(∫⁻x,ENNReal.ofReal (‖g x‖^2)):=by
  let e:Plane≃Vec 2:=WithLp.equiv 2 (Fin 2→ℝ)
  have hMP:MeasurePreserving e (volume:Measure Plane) (volume:Measure (Vec 2)):=PiLp.volume_preserving_equiv (Fin 2)
  let f:Plane→ℂ:=fun x=>g (e x)
  have hmf:Measurable f:=hmg.comp hMP.measurable
  have hfB:∀x,‖f x‖≤M:=fun x=>hM _
  have hK:=orlicz_g_integrable hmK (by norm_num:0<(1:ℝ)) (hMod.trans_lt ENNReal.one_lt_top)
  have he:∀i x,euclideanPlaneAnnulus K f (r i) R x=planeAnnulus K g (r i) R (e x):=by
    intro i x
    rw [actual_euclideanPlaneAnnulus_eq hmK hK hmf hfB (hr0 i) (hR i)]
    congr 1
  have h:=actual_planar_unit_variation_bounded_L2 hmK hZero hMod r hr hr0 R hR hmf hfB hq
  simp_rw [he] at h
  let F:Vec 2→ℝ≥0∞:=fun x=>(finiteVariationPower (fun i=>planeAnnulus K g (r i) R x) q)^(2/q)
  let G:Vec 2→ℝ≥0∞:=fun x=>ENNReal.ofReal (‖g x‖^2)
  have hF:Measurable F:=(finiteVariationPower_measurable _ (fun i=>planeAnnulus_measurable hmK hmg (r i) R) _).pow_const _
  have hG:Measurable G:=hmg.norm.pow_const 2 |>.ennreal_ofReal
  change (∫⁻x:Plane,F (e x))≤planarUnitVariationBudget q*(∫⁻x:Plane,G (e x)) at h
  rw [←lintegral_map hF hMP.measurable,←lintegral_map hG hMP.measurable,hMP.map_eq] at h
  exact h


def planarVariationC2 (q:ℝ):ℝ:=Real.sqrt (planarUnitVariationBudget q).toReal
lemma planarVariationC2_pos (q:ℝ):0<planarVariationC2 q:=
  Real.sqrt_pos.mpr (ENNReal.toReal_pos (planarUnitVariationBudget_pos q).ne' (planarUnitVariationBudget_ne_top q))
lemma planarVariationC2_squared (q:ℝ):ENNReal.ofReal ((planarVariationC2 q)^2)=planarUnitVariationBudget q:=by
  unfold planarVariationC2
  rw [Real.sq_sqrt ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (planarUnitVariationBudget_ne_top q)]

/-- The literal planar variation premise fully discharged at p=2. -/
theorem actual_PlanarFiniteVariationAt_two {q:ℝ}(hq:2<q):PlanarFiniteVariationAt 2 q (planarVariationC2 q):=by
  intro N r R hr hR K g hmK hmg hZero hB A hA hMod
  obtain ⟨M,hM⟩:=hB
  let c:=A⁻¹
  have hc:0<c:=inv_pos.mpr hA
  let Q:Circle→ℂ:=fun z=>c•K z
  have hmQ:Measurable Q:=measurable_const.smul hmK
  have hQ0:∫z,Q z ∂circleProb=0:=by unfold Q;rw [integral_smul,hZero,smul_zero]
  have hQM:orliczModular circleProb Q 1≤1:=by
    unfold orliczModular at *
    simpa only [Q,c,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hA),div_one,div_eq_mul_inv,inv_one,mul_one,mul_comm] using hMod
  have h:=actual_planar_unit_variation_raw_L2 hmQ hQ0 hQM r hr (fun i=>(hR i).1) R (fun i=>(hR i).2.le) hmg hM hq
  have he:∀x i,planeAnnulus Q g (r i) R x=c•planeAnnulus K g (r i) R x:=fun x i=>planeAnnulus_kernel_smul K g c _ _ _
  have hq0:0<q:=by linarith
  have hs:0≤2/q:=by positivity
  have hSq:∀x:Vec 2,(finiteVariationPower (fun i=>planeAnnulus Q g (r i) R x) q)^(2/q)=
      ENNReal.ofReal (c^2)*(finiteVariationPower (fun i=>planeAnnulus K g (r i) R x) q)^(2/q):=by
    intro x
    simp_rw [he,finiteVariationPower_smul _ hc.le hq0.le]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hs,ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hc.le _) hs,←Real.rpow_mul hc.le,
      show q*(2/q)=2 by field_simp,Real.rpow_two]
  simp_rw [hSq] at h
  let V:=fun x:Vec 2=>(finiteVariationPower (fun i=>planeAnnulus K g (r i) R x) q)^(2/q)
  have hV:Measurable V:=(finiteVariationPower_measurable _ (fun i=>planeAnnulus_measurable hmK hmg (r i) R) _).pow_const _
  rw [lintegral_const_mul _ hV] at h
  simp only [Real.rpow_two]
  change (∫⁻x,V x)≤ENNReal.ofReal ((planarVariationC2 q*A)^2)*(∫⁻x,ENNReal.ofReal (‖g x‖^2))
  apply (ENNReal.mul_le_mul_left (ne_of_gt (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hc))) ENNReal.ofReal_ne_top).1
  rw [←mul_assoc,←ENNReal.ofReal_mul (sq_nonneg _)]
  have hE:c^2*(planarVariationC2 q*A)^2=(planarVariationC2 q)^2:=by unfold c;field_simp;ring
  rw [hE,planarVariationC2_squared]
  exact h

/-- Actual dimensional result p=2, every q>2, all finite physical radial
sample lists and arbitrary bounded measurable input. -/
theorem actual_dim_free_finite_variation_L2 {n N:ℕ}{q:ℝ}(hq:2<q)
    (r:Time N→ℝ)(R:ℝ)(hr:Monotone r)(hR:∀i,0<r i∧r i<R)
    {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0){M:ℝ}(hM:∀x,‖f x‖≤M)
    {A L:ℝ}(hA:0<A)(hL:0<L)(hMod:orliczModular (sphereLaw n) Ω A≤1)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume)≤ENNReal.ofReal (L^2)):
    (∫⁻x,(finiteVariationPower (fun i=>angularTruncation Ω f (r i) R x) q)^(2/q) ∂volume)≤
      ENNReal.ofReal ((4*planarVariationC2 q*A*L)^2):=by
  simpa only [Real.rpow_two] using actual_dim_free_finite_variation_transfer (p:=2) (q:=q)
    (by norm_num) (by linarith) (planarVariationC2_pos q) (actual_PlanarFiniteVariationAt_two hq)
    r R hr hR hmΩ hmf hZero hM hA hL hMod (by simpa only [Real.rpow_two] using hInput)
end
end R324
