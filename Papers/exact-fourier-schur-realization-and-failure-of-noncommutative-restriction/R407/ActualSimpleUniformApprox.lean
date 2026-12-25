import R407.ActualFiniteCornerIdentification
import Mathlib.MeasureTheory.Function.SimpleFuncDense
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 220000

/-- Any measurable bounded function into a proper normed group has
finite-valued measurable uniform approximants. Constructed from an actual
finite compact ball cover and mathlib's nearest-point simple functions. -/
theorem bounded_measurable_uniform_simple {X V:Type*}[MeasurableSpace X]
    [NormedAddCommGroup V][ProperSpace V][MeasurableSpace V][BorelSpace V]
    (f:X→V)(hf:Measurable f){C ε:ℝ}(hC:∀x,‖f x‖≤C)(hε:0<ε):
    ∃q:SimpleFunc X V,∀x,‖q x-f x‖<ε := by
  obtain ⟨S,hS,hFin,hCover⟩:=
    (isCompact_closedBall (0:V) C).finite_cover_balls hε
  letI:Fintype S:=hFin.fintype
  let e:ℕ→V:=fun n=>if hn:n<Fintype.card S then ((Fintype.equivFin S).symm ⟨n,hn⟩).val else 0
  let q:SimpleFunc X V:=(SimpleFunc.nearestPt e (Fintype.card S)).comp f hf
  refine ⟨q,fun x=>?_⟩
  have hx:f x∈Metric.closedBall (0:V) C:=by simpa only [Metric.mem_closedBall,dist_zero_right] using hC x
  obtain ⟨y,hy,hxy⟩:=Set.mem_iUnion₂.mp (hCover hx)
  let z:S:=⟨y,hy⟩
  let k:Fin (Fintype.card S):=Fintype.equivFin S z
  have hk:e k.val=y:=by simp [e,k,k.isLt,z]
  have hdist:=SimpleFunc.edist_nearestPt_le e (f x) k.isLt.le
  change edist (q x) (f x)≤edist (e k.val) (f x) at hdist
  rw [hk,edist_dist,edist_dist] at hdist
  have hd:dist (q x) (f x)≤dist y (f x):=
    (ENNReal.ofReal_le_ofReal_iff (dist_nonneg :0≤dist y (f x))).mp hdist
  rw [←dist_eq_norm]
  exact hd.trans_lt (by simpa only [dist_comm] using Metric.mem_ball.mp hxy)

variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (D:Set (RealMat d)) (hD:MeasurableSet D)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]

lemma orbitMatrixUnit_norm_le (a:D→ℂ)(ha:Measurable a){C:ℝ}(hC0:0≤C)(hC:∀x,‖a x‖≤C)(t s:Γ):
    ‖orbitMatrixUnit D hD a ha hC0 hC t s‖≤C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC0
  intro f
  unfold orbitMatrixUnit orbitDiagonal
  rw [ContinuousLinearMap.comp_apply]
  apply (boundedMul_norm (weightedCorner D a t ∘ Prod.fst) ((weightedCorner_measurable D a ha t).comp measurable_fst)
    (fun p=>weightedCorner_bound D a hC0 hC t p.1) (orbitShiftOp D hD (t*s⁻¹) f)).trans
  have h:‖orbitShiftOp D hD (t*s⁻¹) f‖=‖f‖:=(Lp.compMeasurePreservingₗᵢ ℂ (orbitShiftMap D (t*s⁻¹))
    (orbitShiftMap_preserving D hD (t*s⁻¹)) (p:=2) (E:=ℂ)).norm_map f
  rw [h]

lemma orbitMatrixUnit_sub_coeff (a b:D→ℂ)(ha:Measurable a)(hb:Measurable b)
    {C C' δ:ℝ}(hC:0≤C)(hC':0≤C')(hδ:0≤δ)
    (hA:∀x,‖a x‖≤C)(hB:∀x,‖b x‖≤C')(hAB:∀x,‖a x-b x‖≤δ)(t s:Γ):
    orbitMatrixUnit D hD a ha hC hA t s-orbitMatrixUnit D hD b hb hC' hB t s=
      orbitMatrixUnit D hD (fun x=>a x-b x) (ha.sub hb) hδ hAB t s := by
  ext f
  filter_upwards [orbitMatrixUnit_ae D hD a ha hC hA t s f,
    orbitMatrixUnit_ae D hD b hb hC' hB t s f,
    orbitMatrixUnit_ae D hD (fun x=>a x-b x) (ha.sub hb) hδ hAB t s f,
    Lp.coeFn_sub (orbitMatrixUnit D hD a ha hC hA t s f) (orbitMatrixUnit D hD b hb hC' hB t s f)] with p h1 h2 h3 h4
  change ((orbitMatrixUnit D hD a ha hC hA t s f)-(orbitMatrixUnit D hD b hb hC' hB t s f)) p=_
  rw [h4]
  change orbitMatrixUnit D hD a ha hC hA t s f p-orbitMatrixUnit D hD b hb hC' hB t s f p=_
  rw [h1,h2,h3]
  by_cases ht:p.1.2=t
  · simp only [ht,if_pos];ring
  · simp [ht]

/-- Uniform change in every finite coefficient changes the actual block
operator norm by at most the total entry error. This deliberately uses the
honest operator norm, with no unproved direct-integral representation. -/
theorem weightedBlock_uniform_diff {I:Type*}[Fintype I](ι:I↪Γ)
    (a b:I→I→D→ℂ)(ha:∀i j,Measurable (a i j))(hb:∀i j,Measurable (b i j))
    {C C' δ:ℝ}(hC:0≤C)(hC':0≤C')(hδ:0≤δ)
    (hA:∀i j x,‖a i j x‖≤C)(hB:∀i j x,‖b i j x‖≤C')
    (hAB:∀i j x,‖a i j x-b i j x‖≤δ):
    ‖(∑i:I,∑j:I,orbitMatrixUnit D hD (a i j) (ha i j) hC (hA i j) (ι i) (ι j))-
      (∑i:I,∑j:I,orbitMatrixUnit D hD (b i j) (hb i j) hC' (hB i j) (ι i) (ι j))‖≤
      (Fintype.card I:ℝ)^2*δ := by
  rw [←Finset.sum_sub_distrib]
  simp_rw [←Finset.sum_sub_distrib,orbitMatrixUnit_sub_coeff D hD _ _ _ _ hC hC' hδ _ _ (hAB _ _)]
  calc
    _≤∑i:I,‖∑j:I,orbitMatrixUnit D hD (fun x=>a i j x-b i j x) ((ha i j).sub (hb i j)) hδ (hAB i j) (ι i) (ι j)‖:=
      norm_sum_le _ _
    _≤∑i:I,∑j:I,δ:=by
      apply Finset.sum_le_sum
      intro i hi
      apply (norm_sum_le _ _).trans
      exact Finset.sum_le_sum (fun j _=>orbitMatrixUnit_norm_le D hD _ _ hδ (hAB i j) (ι i) (ι j))
    _=_:=by simp [pow_two,mul_assoc]
end
end R407
