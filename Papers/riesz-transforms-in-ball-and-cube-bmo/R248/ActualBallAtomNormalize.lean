import R248.ActualBallUpperSlice
import R248.ActualCubeEndpoint

/-! Genuine centered ball atoms and affine normalization, with
the actual complex data split into physical real vector fields. -/
namespace R248.Actual
open Real MeasureTheory Filter Set Metric Finset Complex
open scoped ENNReal Topology Classical RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

theorem ballRegion_volume_real {d:ℕ} (hd:0<d) (c:Space d) {r:ℝ} (hr:0<r):
    regionVolume (geometricRegion .ball c r)=r^d*ballVolume d:=by
  change (volume (closedBall c r)).toReal=_
  rw [Measure.addHaar_closedBall volume c hr.le,finrank_euclideanSpace_fin,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  letI:Nontrivial (Space d):=by
    haveI:Nonempty (Fin d):=Fin.pos_iff_nonempty.mp hd
    infer_instance
  unfold ballVolume Measure.real
  rw [Measure.addHaar_closedBall_eq_addHaar_ball]

theorem affine_ball_membership {d:ℕ} (c:Space d) {r R:ℝ} (hr:0<r) (x:Space d):
    c+r • x∈geometricRegion .ball c (r*R) ↔ x∈closedBall (0:Space d) R:=by
  change c+r • x∈closedBall c (r*R) ↔ x∈closedBall 0 R
  rw [mem_closedBall,mem_closedBall,dist_eq_norm,dist_zero_right,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_le_mul_left hr]

def ballAtomComponent {d:ℕ} (c:Space d) (r:ℝ) (A:Fin d→L2Space d) (L:ℂ→L[ℝ]ℝ) (i:Fin d) (x:Space d):ℝ:=
  (ballVolume d*r^d)*L (atomRep (geometricRegion .ball c r) (A i) (c+r • x))

def ballAtomQ {d:ℕ} (c:Space d) (r:ℝ) (A:Fin d→L2Space d) (L:ℂ→L[ℝ]ℝ) (x:Space d):Space d:=
  (heatCoordEquiv d).symm (fun i=>ballAtomComponent c r A L i x)

theorem ballAtomQ_apply {d:ℕ} (c:Space d) (r:ℝ) (A:Fin d→L2Space d) (L:ℂ→L[ℝ]ℝ) (x:Space d) (i:Fin d):
    ballAtomQ c r A L x i=ballAtomComponent c r A L i x:=rfl

theorem ballAtomComponent_actual {d:ℕ} (hd:0<d) (c:Space d) {r:ℝ} (hr:0<r)
    {A:Fin d→L2Space d} (hA:IsBMOAtom (geometricRegion .ball c r) A)
    (L:ℂ→L[ℝ]ℝ) (hL:∀ z,|L z| ≤ ‖z‖):
    (∀ i,Measurable (ballAtomComponent c r A L i)) ∧
    (∀ i,Integrable (ballAtomComponent c r A L i)) ∧
    (∀ i,Integrable (fun x=>(ballAtomComponent c r A L i x)^2)) ∧
    (∀ i,∫ x,ballAtomComponent c r A L i x=0) ∧
    (∑ i,∫ x,(ballAtomComponent c r A L i x)^2)≤ballVolume d:=by
  let S:=geometricRegion .ball c r
  let f:=fun i:Fin d=>fun x=>L (atomRep S (A i) x)
  let q:=ballAtomComponent c r A L
  let V:=ballVolume d
  let B:=V*r^d
  have hV:0<V:=ballVolume_pos hd
  have hB:0<B:=mul_pos hV (pow_pos hr _)
  have hS:MeasurableSet S:=(geometricRegion_closed .ball c r).measurableSet
  have hp:=region_volume_pos_finite .ball c r hr
  have hf:∀ i:Fin d,Measurable (f i):=fun i=>L.continuous.measurable.comp (atomRep_measurable hS (A i))
  have hI (i:Fin d):Integrable (f i):=L.integrable_comp (atomRep_integrable hS hp.2 hA i)
  have hA2 (i:Fin d):Integrable (fun x=>‖atomRep S (A i) x‖^2):=
    (l2_norm_sq_integrable (A i)).congr ((atomRep_ae hA i).symm.mono (fun x h=>congrArg (fun z:ℂ=>‖z‖^2) h))
  have hf2 (i:Fin d):Integrable (fun x=>(f i x)^2):=by
    apply (hA2 i).mono' ((hf i).pow_const (2:ℕ)).aestronglyMeasurable
    exact Eventually.of_forall fun x=>by
      rw [Real.norm_of_nonneg (sq_nonneg _),←sq_abs (f i x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hL _) 2
  have hZ:∀ i:Fin d,∫ x,f i x=0:=by
    intro i
    unfold f
    rw [L.integral_comp_comm (atomRep_integrable hS hp.2 hA i),atomRep_integral_zero hS hA i,map_zero]
  have hq:∀ i x,q i x=B*f i (c+r • x):=fun i x=>rfl
  refine ⟨fun i=>measurable_const.mul ((hf i).comp (measurable_const.add (measurable_const.smul measurable_id))),
    fun i=>(affine_integrable (hI i) c hr).const_mul B,?_,?_,?_⟩
  · intro i
    apply ((affine_integrable (hf2 i) c hr).const_mul (B^2)).congr
    exact Eventually.of_forall fun x=>by
      change B^2*(f i (c+r • x))^2=(q i x)^2
      rw [hq];ring
  · intro i
    change (∫ x,q i x)=0
    simp_rw [hq,integral_const_mul,affine_integral (f i) c hr,hZ,smul_zero,mul_zero]
  · have hEn:∀ i:Fin d,(∫ x,(f i x)^2)≤‖A i‖^2:=by
      intro i
      rw [l2_norm_sq_integral]
      calc
        _≤∫ x,‖atomRep S (A i) x‖^2:=integral_mono (hf2 i) (hA2 i)
          (fun x=>by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hL (atomRep S (A i) x)) 2)
        _=_:=integral_congr_ae ((atomRep_ae hA i).mono (fun x h=>congrArg (fun z:ℂ=>‖z‖^2) h))
    have hE:∀ i:Fin d,(∫ x,(q i x)^2)=V*B*(∫ x,(f i x)^2):=by
      intro i
      simp_rw [hq,mul_pow,integral_const_mul,affine_integral (fun x=>(f i x)^2) c hr,smul_eq_mul]
      unfold B
      field_simp [hr.ne'] <;> ring
    change (∑ i,∫ x,(q i x)^2)≤V
    simp_rw [hE,←Finset.mul_sum]
    have hSum:=hA.2.2
    rw [ballRegion_volume_real hd c hr,show r^d*ballVolume d=B by unfold B V;ring] at hSum
    calc
      _≤V*B*∑ i,‖A i‖^2:=mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _=>hEn i) (by positivity)
      _≤V*B*B⁻¹:=mul_le_mul_of_nonneg_left hSum (by positivity)
      _=V:=by rw [mul_assoc,mul_inv_cancel₀ hB.ne',mul_one]

theorem ballAtomQ_actual {d:ℕ} (hd:0<d) (c:Space d) {r:ℝ} (hr:0<r)
    {A:Fin d→L2Space d} (hA:IsBMOAtom (geometricRegion .ball c r) A)
    (L:ℂ→L[ℝ]ℝ) (hL:∀ z,|L z| ≤ ‖z‖):
    let Q:=ballAtomQ c r A L
    Measurable Q ∧ Integrable Q ∧ Integrable (fun x=>‖Q x‖^2) ∧
      (∫ x,‖Q x‖^2)≤ballVolume d ∧
      (∀ x,1<‖x‖→Q x=0) ∧ (∀ w:Space d,∫ y,⟪Q y,w⟫_ℝ=0):=by
  let Q:=ballAtomQ c r A L
  let q:=ballAtomComponent c r A L
  obtain ⟨hqm,hqi,hq2,hqz,hqE⟩:=ballAtomComponent_actual hd c hr hA L hL
  have hM:Measurable Q:= (heatCoordEquiv d).symm.measurable.comp (measurable_pi_lambda _ hqm)
  have hS:∀ x,1<‖x‖→Q x=0:=by
    intro x hx
    have hOut:c+r • x∉geometricRegion .ball c r:=by
      intro h
      have H: c+r • x∈geometricRegion .ball c (r*1):=by simpa only [mul_one] using h
      have HH: x∈closedBall (0:Space d) 1:=(affine_ball_membership c hr x).mp H
      exact (not_le_of_gt hx) (by simpa [mem_closedBall,dist_eq_norm] using HH)
    apply PiLp.ext
    intro i
    change ballAtomQ c r A L x i=0
    rw [ballAtomQ_apply,ballAtomComponent,atomRep,indicator_of_notMem hOut,map_zero,mul_zero]
  have hE:∀ x:Space d,‖Q x‖^2=∑ i,(q i x)^2:=by
    intro x
    simpa only [ballAtomQ_apply,Real.norm_eq_abs,sq_abs] using PiLp.norm_sq_eq_of_L2 (fun _:Fin d=>ℝ) (Q x)
  have hSq:Integrable (fun x=>‖Q x‖^2):=(integrable_finset_sum _ (fun i _=>hq2 i)).congr
    (Eventually.of_forall fun x=>(hE x).symm)
  have hB:(∫ x,‖Q x‖^2)≤ballVolume d:=by
    simp_rw [hE]
    change (∫ x,∑ i:Fin d,(ballAtomComponent c r A L i x)^2)≤_
    rw [integral_finset_sum _ (fun i _=>hq2 i)]
    exact hqE
  have hLp:MemLp Q 2 volume:=(memLp_two_iff_integrable_sq_norm hM.aestronglyMeasurable).mpr hSq
  let S:=closedBall (0:Space d) 1
  letI:IsFiniteMeasure (volume.restrict S:Measure (Space d)):=⟨by rw [Measure.restrict_apply_univ];exact (isCompact_closedBall _ _).measure_lt_top⟩
  have hQI:IntegrableOn Q S:=(hLp.restrict S).integrable (by norm_num)
  have hQI':Integrable (S.indicator Q):=(integrable_indicator_iff measurableSet_closedBall).mpr hQI
  have hI:Integrable Q:=hQI'.congr (Eventually.of_forall fun x=>by
    by_cases h:x∈S
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h,hS x (lt_of_not_ge (fun H=>h (by simpa [S,mem_closedBall,dist_eq_norm] using H)))])
  have hZ:∀ w:Space d,∫ y,⟪Q y,w⟫_ℝ=0:=by
    intro w
    have he:∀ y:Space d,⟪Q y,w⟫_ℝ=∑ i:Fin d,q i y*w i:=by
      intro y;rw [PiLp.inner_apply]
      apply Finset.sum_congr rfl
      intro i hi
      change ⟪ballAtomQ c r A L y i,w i⟫_ℝ=ballAtomComponent c r A L i y*w i
      rw [ballAtomQ_apply,RCLike.inner_apply]
      simp [mul_comm]
    simp_rw [he]
    change (∫ y,∑ i:Fin d,ballAtomComponent c r A L i y*w i)=0
    rw [integral_finset_sum _ (fun i _=>(hqi i).mul_const _)]
    simp_rw [integral_mul_const,hqz,zero_mul]
    simp
  exact ⟨hM,hI,hSq,hB,hS,hZ⟩

end
end R248.Actual
