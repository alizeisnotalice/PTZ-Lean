import R411.ThinReflectionLaw
import R411.ThinUniformCapLaw
import R411.ThinMeasurableResidual
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000

abbrev ThinSphere (k : ℕ) := sphere (0:DVec k) 1

lemma thinSphere_norm {k : ℕ} (x : ThinSphere k) : ‖(x:DVec k)‖=1 := by simpa using x.property

instance thinSphere_compact (k : ℕ) : CompactSpace (ThinSphere k) :=
  isCompact_iff_compactSpace.mp (isCompact_sphere _ _)

def thinNormalize {k : ℕ} (base : ThinSphere k) (z : DVec k) : ThinSphere k :=
  if h : z=0 then base else ⟨‖z‖⁻¹•z,by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩

lemma thinNormalize_val {k : ℕ} (base : ThinSphere k) (z : DVec k) (hz : z≠0) :
    (thinNormalize base z:DVec k)=‖z‖⁻¹•z := by rw [thinNormalize,dif_neg hz]

lemma thinNormalize_measurable {k : ℕ} (base : ThinSphere k) : Measurable (thinNormalize base) := by
  apply Measurable.subtype_mk
  have H : (fun z : DVec k=>(thinNormalize base z:DVec k)) = fun z=>if z=0 then (base:DVec k) else ‖z‖⁻¹•z := by
    funext z
    by_cases h : z=0 <;> simp [thinNormalize,h]
  change Measurable (fun z : DVec k=>(thinNormalize base z:DVec k))
  rw [H]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const (measurable_norm.inv.smul measurable_id)

def thinSphereAction {k : ℕ} (L : DVec k ≃ₗᵢ[ℝ] DVec k) (x : ThinSphere k) : ThinSphere k :=
  ⟨L (x:DVec k),by rw [mem_sphere,dist_zero_right,L.norm_map,thinSphere_norm]⟩

lemma thinSphereAction_isometry {k : ℕ} (L : DVec k ≃ₗᵢ[ℝ] DVec k) :
    Isometry (thinSphereAction L) := by
  apply Isometry.of_dist_eq
  intro x y
  exact L.dist_map x.val y.val

lemma thinNormalize_equivariant {k : ℕ} (base : ThinSphere k) (L : DVec k ≃ₗᵢ[ℝ] DVec k)
    (x : DVec k) (hx : x≠0) :
    thinNormalize base (L x)=thinSphereAction L (thinNormalize base x) := by
  apply Subtype.ext
  have H : L x≠0 := fun h=>hx (L.injective (by simpa using h))
  rw [thinNormalize_val base _ H]
  change ‖L x‖⁻¹•L x=L (thinNormalize base x:DVec k)
  rw [L.norm_map,thinNormalize_val base x hx,map_smul]

def thinBallProbability (m : ℕ) : Measure (DVec m) :=
  (volume (ball (0:DVec m) 1))⁻¹ • volume.restrict (ball 0 1)

instance thinBallProbability_prob (m : ℕ) : IsProbabilityMeasure (thinBallProbability m) := by
  constructor
  unfold thinBallProbability
  rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  exact ENNReal.inv_mul_cancel (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne

lemma thinBallProbability_ac (m : ℕ) : thinBallProbability m≪(volume:Measure (DVec m)) := by
  intro s hs
  unfold thinBallProbability
  rw [Measure.smul_apply,smul_eq_mul]
  have H := (Measure.restrict_le_self (s:=ball 0 1) (μ:=(volume:Measure (DVec m)))) s
  rw [hs] at H
  rw [le_zero_iff.mp H,mul_zero]

lemma thinBallProbability_preserving {m : ℕ} (L : DVec m ≃ₗᵢ[ℝ] DVec m) :
    MeasurePreserving L (thinBallProbability m) (thinBallProbability m) := by
  have H := L.measurePreserving.restrict_preimage (s:=ball (0:DVec m) 1) measurableSet_ball
  have hp : L ⁻¹' ball (0:DVec m) 1=ball 0 1 := by ext x; simp [mem_ball,dist_zero_right,L.norm_map]
  rw [hp] at H
  refine ⟨L.continuous.measurable,?_⟩
  unfold thinBallProbability
  rw [Measure.map_smul,H.map_eq]

def thinSphereReference {k : ℕ} (base : ThinSphere k) : Measure (ThinSphere k) :=
  Measure.map (thinNormalize base) (thinBallProbability k)

instance thinSphereReference_prob {k : ℕ} (base : ThinSphere k) : IsProbabilityMeasure (thinSphereReference base) :=
  isProbabilityMeasure_map (thinNormalize_measurable base).aemeasurable

lemma thinNontrivial_of_sphere {k : ℕ} (base : ThinSphere k) : Nontrivial (DVec k) :=
  ⟨⟨base.val,0,fun h=>by have H := thinSphere_norm base; rw [h,norm_zero] at H; norm_num at H⟩⟩

lemma thinSphereReference_invariant {k : ℕ} (base : ThinSphere k) (L : DVec k ≃ₗᵢ[ℝ] DVec k) :
    Measure.map (thinSphereAction L) (thinSphereReference base)=thinSphereReference base := by
  letI := thinNontrivial_of_sphere base
  have hL := thinSphereAction_isometry L
  unfold thinSphereReference
  rw [Measure.map_map hL.continuous.measurable (thinNormalize_measurable base)]
  have hAE : (fun x=>thinSphereAction L (thinNormalize base x))=ᵐ[thinBallProbability k] (fun x=>thinNormalize base (L x)) := by
    have h0 : ∀ᵐ x : DVec k ∂volume,x≠0 := by
      rw [ae_iff]
      simpa using (measure_singleton (0:DVec k) : volume ({0}:Set (DVec k))=0)
    filter_upwards [(thinBallProbability_ac k).ae_le h0] with x hx
    exact (thinNormalize_equivariant base L x hx).symm
  change Measure.map (fun x=>thinSphereAction L (thinNormalize base x)) (thinBallProbability k)=_
  rw [Measure.map_congr hAE]
  change Measure.map (thinNormalize base ∘ L) (thinBallProbability k)=_
  rw [← Measure.map_map (thinNormalize_measurable base) L.continuous.measurable,
    (thinBallProbability_preserving L).map_eq]

/-- Reflection-invariant sphere law gives exactly constant mass on each
radius's caps. -/
lemma thinSphere_invariant_constant_balls {k : ℕ} (μ : Measure (ThinSphere k))
    (hInv : ∀ u : DVec k,Measure.map (thinSphereAction (thinReflection u)) μ=μ)
    (x y : ThinSphere k) (r : ℝ) : μ (ball x r)=μ (ball y r) := by
  let L := thinReflection (x.val-y.val)
  have hXY : thinSphereAction L x=y := Subtype.ext (thinReflection_transitive x.val y.val (thinSphere_norm x) (thinSphere_norm y))
  have hIso := thinSphereAction_isometry L
  have hE : thinSphereAction L ⁻¹' ball y r=ball x r := by
    ext z
    rw [mem_preimage,mem_ball,mem_ball,← hXY,hIso.dist_eq]
  rw [← hE,← Measure.map_apply hIso.continuous.measurable measurableSet_ball,hInv]

lemma thinNormalize_continuousAt {k : ℕ} (base : ThinSphere k) {x : DVec k} (hx : x≠0) :
    ContinuousAt (thinNormalize base) x := by
  have H : (fun z : DVec k=> (thinNormalize base z:DVec k))=ᶠ[nhds x](fun z=>‖z‖⁻¹•z) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with z hz
    exact thinNormalize_val base z hz
  have HC : ContinuousAt (fun z : DVec k=>(thinNormalize base z:DVec k)) x :=
    ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hx)).smul continuousAt_id).congr H.symm
  exact HC.codRestrict (fun z=>(thinNormalize base z).property)

lemma thinSphereReference_positive_balls {k : ℕ} (base x : ThinSphere k) {r : ℝ} (hr : 0<r) :
    0<thinSphereReference base (ball x r) := by
  let z : DVec k := (1/2:ℝ)•x.val
  have hZ : ‖z‖=1/2 := by simp [z,norm_smul,thinSphere_norm,Real.norm_eq_abs,abs_of_nonneg]
  have hz : z≠0 := by intro h; rw [h,norm_zero] at hZ; norm_num at hZ
  have hN : thinNormalize base z=x := by
    apply Subtype.ext
    rw [thinNormalize_val base z hz,hZ]
    unfold z
    rw [smul_smul]
    norm_num
  have hAt := thinNormalize_continuousAt base hz
  have H : thinNormalize base ⁻¹' ball x r∈nhds z := by
    apply hAt
    rw [hN]
    exact ball_mem_nhds _ hr
  have H' : ball (0:DVec k) 1∈nhds z := isOpen_ball.mem_nhds (by simp [mem_ball,hZ]; norm_num)
  obtain ⟨δ,hδ,hSub⟩ := Metric.mem_nhds_iff.mp (inter_mem H H')
  rw [thinSphereReference,Measure.map_apply (thinNormalize_measurable base) measurableSet_ball,thinBallProbability,
    Measure.smul_apply,smul_eq_mul,Measure.restrict_apply (measurableSet_ball.preimage (thinNormalize_measurable base))]
  exact ENNReal.mul_pos (ENNReal.inv_pos.mpr measure_ball_lt_top.ne).ne' ((measure_ball_pos volume z hδ).trans_le (measure_mono hSub)).ne'

/-- The normalized unit-ball direction law is the unique sphere law
invariant under all hyperplane reflections. -/
theorem thinSphere_eq_reference_of_reflections {k : ℕ} (base : ThinSphere k) (μ : Measure (ThinSphere k))
    [IsProbabilityMeasure μ]
    (hInv : ∀ u : DVec k, Measure.map (thinSphereAction (thinReflection u)) μ=μ) :
    μ=thinSphereReference base := by
  letI : Nonempty (ThinSphere k) := ⟨base⟩
  refine unique_probability_constant_balls μ (thinSphereReference base) ?_ ?_
  · intro r hr
    exact ⟨μ (ball base r),fun x=>thinSphere_invariant_constant_balls μ hInv x base r⟩
  · intro r hr
    exact ⟨thinSphereReference base (ball base r),thinSphereReference_positive_balls base base hr,
      fun x=>thinSphere_invariant_constant_balls (thinSphereReference base) (fun u=>thinSphereReference_invariant base _) x base r⟩

/-- Actual random intersection direction: use one extra row (the head),
project it perpendicular to the span of the projected remaining rows.
Its nonzero probability law is derived, not postulated. -/
def thinRandomWResidual {k m r : ℕ} (W : ActualGrassmannian k m) (w : Fin (r+1)→DVec m) : DVec k :=
  let J := ContinuousLinearMap.adjoint (actualPlaneFrame W).toContinuousLinearMap
  thinResidual r (fun i=>J (w i.succ)) (J (w 0))

def thinRandomWDirection {k m r : ℕ} (W : ActualGrassmannian k m) (base : ThinSphere k)
    (w : Fin (r+1)→DVec m) : ThinSphere k :=
  thinNormalize base (thinRandomWResidual W w)

lemma thinRandomWResidual_measurable {k m r : ℕ} (W : ActualGrassmannian k m) :
    Measurable (thinRandomWResidual (r:=r) W) := by
  let J := ContinuousLinearMap.adjoint (actualPlaneFrame W).toContinuousLinearMap
  have hTail : Measurable (fun w : Fin (r+1)→DVec m=>fun i : Fin r=>J (w i.succ)) :=
    measurable_pi_lambda _ (fun i=>J.continuous.measurable.comp (measurable_pi_apply i.succ))
  have hHead : Measurable (fun w : Fin (r+1)→DVec m=>J (w 0)) := J.continuous.measurable.comp (measurable_pi_apply 0)
  exact (thinResidual_measurable r).comp (hTail.prodMk hHead)

lemma thinRandomWDirection_measurable {k m r : ℕ} (W : ActualGrassmannian k m) (base : ThinSphere k) :
    Measurable (thinRandomWDirection (r:=r) W base) := (thinNormalize_measurable base).comp (thinRandomWResidual_measurable W)

lemma thinRandomWResidual_nonzero_ae {k m r : ℕ} (W : ActualGrassmannian k m) (hr : r+1≤k) :
    ∀ᵐ w : Fin (r+1)→DVec m ∂thinRandomRowsMeasure (r+1) m,thinRandomWResidual W w≠0 := by
  let L := actualPlaneFrame W
  let J := ContinuousLinearMap.adjoint L.toContinuousLinearMap
  have hJ : Function.Surjective J := fun x=>⟨L x,thinFrame_adjoint_left_inverse L x⟩
  filter_upwards [(thinRandomRowsMeasure_ac (r+1) m).ae_le (thinProjectedRows_independent_ae J hJ hr)] with w hw
  have H := (linearIndependent_fin_succ.mp hw).2
  change thinResidual r (fun i=>J (w i.succ)) (J (w 0))≠0
  exact fun h=>H ((thinResidual_eq_zero_iff_span r _ _).mp h)

lemma thinRandomWResidual_reflection {k m r : ℕ} (W : ActualGrassmannian k m) (u : DVec k)
    (w : Fin (r+1)→DVec m) :
    thinRandomWResidual W (fun i=>thinReflection (actualPlaneFrame W u) (w i))=
      thinReflection u (thinRandomWResidual W w) := by
  unfold thinRandomWResidual
  simp_rw [thinReflection_frame_adjoint]
  exact thinResidual_equivariant (thinReflection u).toLinearIsometry r _ _

/-- The actual random W-direction is invariant under every reflection
on W, by simultaneous ambient-row reflection and exact equivariance
of the measurable residual. Exceptional zero directions are null. -/
theorem thinRandomWDirection_invariant {k m r : ℕ} (W : ActualGrassmannian k m) (base : ThinSphere k)
    (hr : r+1≤k) (u : DVec k) :
    Measure.map (thinSphereAction (thinReflection u))
      (Measure.map (thinRandomWDirection W base) (thinRandomRowsMeasure (r+1) m))=
    Measure.map (thinRandomWDirection W base) (thinRandomRowsMeasure (r+1) m) := by
  let J := thinRandomWDirection (r:=r) W base
  let R (w : Fin (r+1)→DVec m) := fun i=>thinReflection (actualPlaneFrame W u) (w i)
  have hR := thinRandomRows_rotation_preserving (r:=r+1) (thinReflection (actualPlaneFrame W u))
  have hJ := thinRandomWDirection_measurable (r:=r) W base
  have hS := (thinSphereAction_isometry (thinReflection u)).continuous.measurable
  rw [Measure.map_map hS hJ]
  have hAE : (thinSphereAction (thinReflection u) ∘ J)=ᵐ[thinRandomRowsMeasure (r+1) m] (J ∘ R) := by
    filter_upwards [thinRandomWResidual_nonzero_ae W hr] with w hw
    change thinSphereAction (thinReflection u) (thinNormalize base (thinRandomWResidual W w)) =
      thinNormalize base (thinRandomWResidual W (R w))
    rw [show thinRandomWResidual W (R w)=thinReflection u (thinRandomWResidual W w) from thinRandomWResidual_reflection W u w]
    exact (thinNormalize_equivariant base (thinReflection u) _ hw).symm
  rw [Measure.map_congr hAE,← Measure.map_map hJ hR.measurable,hR.map_eq]

/-- Full actual marginal direction law for the common random row
construction. In particular r=k−1 yields true uniform unoriented lines
in every fixed W simultaneously (with the orientation selected by the
extra random row). This proves the rotational-invariance portion of the
paper's Haar argument without a nonconstructive Haar uniqueness premise. -/
theorem thinRandomWDirection_marginal {k m r : ℕ} (W : ActualGrassmannian k m) (base : ThinSphere k)
    (hr : r+1≤k) :
    Measure.map (thinRandomWDirection W base) (thinRandomRowsMeasure (r+1) m)=thinSphereReference base := by
  let μ := Measure.map (thinRandomWDirection W base) (thinRandomRowsMeasure (r+1) m)
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_map (thinRandomWDirection_measurable W base).aemeasurable
  exact thinSphere_eq_reference_of_reflections base μ (thinRandomWDirection_invariant W base hr)

end
end R411
