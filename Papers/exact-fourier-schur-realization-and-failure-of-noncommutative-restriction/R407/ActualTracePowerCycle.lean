import R407.ActualTraceSemifinite
import R407.ActualTraceTracialGeneral
import Mathlib.Topology.UniformSpace.Dini
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 300000

section Generic
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Actual bounded Hilbert operators intertwine every continuous real
spectral function, with no finite-dimensional spectrum assumption. -/
theorem actual_cfc_intertwine (A B C:HOp H) (hB:IsSelfAdjoint B)(hC:IsSelfAdjoint C)
    (hABC:A*B=C*A) (g:ℝ→ℝ)(hg:Continuous g) :
    A*cfc g B=cfc g C*A := by
  let S:=spectrum ℝ B∪spectrum ℝ C
  have hS:IsCompact S:=(spectrum.isCompact B).union (spectrum.isCompact C)
  letI : CompactSpace S:=isCompact_iff_compactSpace.mp hS
  let hBS:spectrum ℝ B⊆S:=subset_union_left
  let hCS:spectrum ℝ C⊆S:=subset_union_right
  let φ:=cfcHomSuperset hB hBS
  let ψ:=cfcHomSuperset hC hCS
  let P:C(S,ℝ)→Prop:=fun f=>A*φ f=ψ f*A
  have hClosed:IsClosed {f:C(S,ℝ)|P f}:=by
    change IsClosed {f:C(S,ℝ)|A*φ f=ψ f*A}
    exact isClosed_eq (continuous_const.mul (cfcHomSuperset_continuous _ hBS))
      ((cfcHomSuperset_continuous _ hCS).mul continuous_const)
  have hAll(f:C(S,ℝ)):P f := by
    refine ContinuousMap.induction_on_of_compact (p:=P) ?_ ?_ ?_ ?_ ?_ ?_ f
    · intro r
      change A*φ (ContinuousMap.const S r)=ψ (ContinuousMap.const S r)*A
      rw [show ContinuousMap.const S r=algebraMap ℝ C(S,ℝ) r from rfl,AlgHomClass.commutes,AlgHomClass.commutes]
      exact (Algebra.commutes r A).symm
    · change A*φ ((ContinuousMap.id ℝ).restrict S)=ψ ((ContinuousMap.id ℝ).restrict S)*A
      rw [show φ ((ContinuousMap.id ℝ).restrict S)=B from cfcHomSuperset_id _ hBS,
        show ψ ((ContinuousMap.id ℝ).restrict S)=C from cfcHomSuperset_id _ hCS]
      exact hABC
    · change A*φ (star ((ContinuousMap.id ℝ).restrict S))=ψ (star ((ContinuousMap.id ℝ).restrict S))*A
      rw [map_star,map_star,show φ ((ContinuousMap.id ℝ).restrict S)=B from cfcHomSuperset_id _ hBS,
        show ψ ((ContinuousMap.id ℝ).restrict S)=C from cfcHomSuperset_id _ hCS,hB.star_eq,hC.star_eq]
      exact hABC
    · intro f h hf hh
      change A*φ (f+h)=ψ (f+h)*A
      change A*φ f=ψ f*A at hf
      change A*φ h=ψ h*A at hh
      rw [map_add,map_add,mul_add,add_mul,hf,hh]
    · intro f h hf hh
      change A*φ (f*h)=ψ (f*h)*A
      change A*φ f=ψ f*A at hf
      change A*φ h=ψ h*A at hh
      rw [map_mul,map_mul,←mul_assoc,hf,mul_assoc,hh,←mul_assoc]
    · intro f hf
      exact hClosed.mem_of_frequently_of_tendsto hf tendsto_id
  let G:C(S,ℝ):=⟨_,hg.continuousOn.restrict⟩
  have hφ:φ G=cfc g B:=by rw [cfc_apply g B _ hg.continuousOn];rfl
  have hψ:ψ G=cfc g C:=by rw [cfc_apply g C _ hg.continuousOn];rfl
  have hh:=hAll G
  change A*φ G=ψ G*A at hh
  rwa [hφ,hψ] at hh

def cycleRegularizer (r:ℝ)(n:ℕ)(t:ℝ):ℝ :=
  (max t 0)^r/(max t 0+1/((n:ℝ)+1))

lemma cycleRegularizer_nonneg (r:ℝ)(n:ℕ)(t:ℝ):0≤cycleRegularizer r n t := by
  unfold cycleRegularizer
  apply div_nonneg (Real.rpow_nonneg (le_max_right _ _) _)
  positivity

lemma cycleRegularizer_continuous {r:ℝ}(hr:0<r)(n:ℕ):
    Continuous (cycleRegularizer r n) := by
  unfold cycleRegularizer
  exact ((Real.continuous_rpow_const hr.le).comp (continuous_id.max continuous_const)).div
    (by fun_prop) (fun x=>by have h:0≤ max x 0:=le_max_right _ _;positivity)

lemma cycleRegularized_cfc_tendsto (A:HOp H)(hA:0≤A) {r:ℝ}(hr:0<r):
    Tendsto (fun n:ℕ=>cfc (fun t:ℝ=>t*cycleRegularizer r n t) A) atTop
      (𝓝 (cfc (fun t:ℝ=>t^r) A)) := by
  let hS:=IsSelfAdjoint.of_nonneg hA
  let F (n:ℕ):C(spectrum ℝ A,ℝ):=
    ⟨fun t=>t.val*cycleRegularizer r n t.val,
      (continuous_id.mul (cycleRegularizer_continuous hr n)).comp continuous_subtype_val⟩
  let f:C(spectrum ℝ A,ℝ):=⟨fun t=>t.val^r,(Real.continuous_rpow_const hr.le).comp continuous_subtype_val⟩
  have hMono:Monotone F:=by
    intro n m hnm t
    have ht:0≤t.val:=spectrum_nonneg_of_nonneg hA t.property
    change t.val*cycleRegularizer r n t.val≤t.val*cycleRegularizer r m t.val
    apply mul_le_mul_of_nonneg_left _ ht
    unfold cycleRegularizer
    rw [max_eq_left ht]
    apply div_le_div_of_nonneg_left (Real.rpow_nonneg ht _)
    · positivity
    · apply add_le_add_left
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hnm)
  have hPt (t:spectrum ℝ A):Tendsto (fun n=>F n t) atTop (𝓝 (f t)) := by
    have ht:0≤t.val:=spectrum_nonneg_of_nonneg hA t.property
    change Tendsto (fun n:ℕ=>t.val*cycleRegularizer r n t.val) atTop (𝓝 (t.val^r))
    by_cases hz:t.val=0
    · simp [hz,Real.zero_rpow hr.ne']
    · unfold cycleRegularizer
      rw [max_eq_left ht]
      have he:Tendsto (fun n:ℕ=>t.val+1/((n:ℝ)+1)) atTop (𝓝 (t.val+0)):=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at he
      have hh:Tendsto (fun n:ℕ=>t.val*(t.val^r/(t.val+1/((n:ℝ)+1)))) atTop (𝓝 (t.val*(t.val^r/t.val))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.div he hz)
      convert hh using 1
      field_simp
  have hLim:=ContinuousMap.tendsto_of_monotone_of_pointwise hMono hPt
  have h: Tendsto (fun n=>(cfcHom (R:=ℝ) hS) (F n)) atTop (𝓝 ((cfcHom (R:=ℝ) hS) f)):=
    (cfcHom_continuous hS).continuousAt.tendsto.comp hLim
  have hE (n:ℕ):cfc (fun t:ℝ=>t*cycleRegularizer r n t) A=(cfcHom (R:=ℝ) hS) (F n):=
    cfc_apply _ _ hS (continuous_id.mul (cycleRegularizer_continuous hr n)).continuousOn
  have hf:cfc (fun t:ℝ=>t^r) A=(cfcHom (R:=ℝ) hS) f:=
    cfc_apply _ _ hS (Real.continuous_rpow_const hr.le).continuousOn
  simpa only [←hE,←hf] using h

lemma cycleRegularized_le (A:HOp H)(hA:0≤A) {r:ℝ}(hr:0<r)(n:ℕ):
    cfc (fun t:ℝ=>t*cycleRegularizer r n t) A≤cfc (fun t:ℝ=>t^r) A := by
  apply (cfc_le_iff _ _ A (continuous_id.mul (cycleRegularizer_continuous hr n)).continuousOn
    (Real.continuous_rpow_const hr.le).continuousOn (IsSelfAdjoint.of_nonneg hA)).mpr
  intro t ht
  have ht0:0≤t:=spectrum_nonneg_of_nonneg hA ht
  unfold cycleRegularizer
  rw [max_eq_left ht0,←mul_div_assoc]
  apply (div_le_iff₀ (by positivity)).mpr
  change t*t^r≤t^r*(t+1/((n:ℝ)+1))
  rw [mul_add,mul_comm t]
  exact le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg ht0 r) (by positivity))
end Generic

section Trace
variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (D:Set (RealMat d)) (hD:MeasurableSet D)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]

/-- True trace cyclic equality for each strictly positive spectral power,
on every bounded member of the actual spatial group VN. The regularized
powers are obtained from W*W and WW* and normality; p<2 is included. -/
theorem localizedTraceWeight_power_cycle (T:OrbitOp (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD))) {r:ℝ}(hr:0<r):
    localizedTraceWeight D hD (cfc (fun t:ℝ=>t^r) (star T*T))=
      localizedTraceWeight D hD (cfc (fun t:ℝ=>t^r) (T*star T)) := by
  let B:=star T*T
  let C:=T*star T
  have hB:0≤B:=star_mul_self_nonneg T
  have hC:0≤C:=mul_star_self_nonneg T
  have hBm:B∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)):=
    actual_bicomm_mul _ (tensorVN_star_mem_general D hD T hT) hT
  have hCm:C∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)):=
    actual_bicomm_mul _ hT (tensorVN_star_mem_general D hD T hT)
  let Bn(n:ℕ):=cfc (fun t:ℝ=>t*cycleRegularizer r n t) B
  let Cn(n:ℕ):=cfc (fun t:ℝ=>t*cycleRegularizer r n t) C
  have hEq (n:ℕ):localizedTraceWeight D hD (Bn n)=localizedTraceWeight D hD (Cn n) := by
    let g:=cycleRegularizer r n
    let q:ℝ→ℝ:=fun t=>Real.sqrt (g t)
    have hg:Continuous g:=cycleRegularizer_continuous hr n
    have hq:Continuous q:=Real.continuous_sqrt.comp hg
    let W:=T*cfc q B
    have hW:W∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)):=
      actual_bicomm_mul _ hT (tensor_cfc_mem_of_bicommutant _ B hBm (IsSelfAdjoint.of_nonneg hB) q hq)
    have hQ:IsSelfAdjoint (cfc q B):=cfc_predicate _ _
    have hQQ:cfc q B*cfc q B=cfc g B:=by
      rw [←cfc_mul q q B hq.continuousOn hq.continuousOn]
      exact cfc_congr (fun t ht=>Real.mul_self_sqrt (cycleRegularizer_nonneg _ _ _))
    have hComm:Commute (cfc q B) B:=(commute_real_cfc B B (IsSelfAdjoint.of_nonneg hB) (Commute.refl _) q hq).symm
    have hInt:T*cfc g B=cfc g C*T:=actual_cfc_intertwine T B C (IsSelfAdjoint.of_nonneg hB)
      (IsSelfAdjoint.of_nonneg hC) (by simp [B,C,mul_assoc]) g hg
    have hWB:star W*W=Bn n:=by
      change star (T*cfc q B)*(T*cfc q B)=_
      rw [StarMul.star_mul,hQ.star_eq,←mul_assoc (cfc q B*star T),mul_assoc (cfc q B) (star T) T]
      change (cfc q B*B)*cfc q B=_
      rw [hComm.eq,mul_assoc,hQQ]
      calc
        B*cfc g B=cfc (fun t:ℝ=>t) B*cfc g B:=by rw [cfc_id' ℝ B (IsSelfAdjoint.of_nonneg hB)]
        _=Bn n:=(cfc_mul (fun t:ℝ=>t) g B continuous_id.continuousOn hg.continuousOn).symm
    have hWC:W*star W=Cn n:=by
      change (T*cfc q B)*star (T*cfc q B)=_
      rw [StarMul.star_mul,hQ.star_eq,mul_assoc T,←mul_assoc (cfc q B),hQQ,
        ←mul_assoc T,hInt,mul_assoc]
      change cfc g C*C=_
      calc
        cfc g C*C=cfc g C*cfc (fun t:ℝ=>t) C:=by rw [cfc_id' ℝ C (IsSelfAdjoint.of_nonneg hC)]
        _=cfc (fun t:ℝ=>g t*t) C:=(cfc_mul g (fun t:ℝ=>t) C hg.continuousOn continuous_id.continuousOn).symm
        _=Cn n:=cfc_congr (fun t ht=>mul_comm _ _)
    rw [←hWB,←hWC]
    exact localizedTraceWeight_tracial_general D hD W hW
  have hBn:Tendsto Bn atTop (𝓝 (cfc (fun t:ℝ=>t^r) B)):=cycleRegularized_cfc_tendsto B hB hr
  have hCn:Tendsto Cn atTop (𝓝 (cfc (fun t:ℝ=>t^r) C)):=cycleRegularized_cfc_tendsto C hC hr
  have hEval (v:orbitHilbert (Γ:=Γ) D):Continuous (fun A:OrbitOp (Γ:=Γ) D=>A v):=
    (ContinuousLinearMap.apply ℂ (orbitHilbert (Γ:=Γ) D) v).continuous
  have hDom (A A':OrbitOp (Γ:=Γ) D)(h:A≤A')(v:orbitHilbert (Γ:=Γ) D):
      Complex.re ⟪v,A v⟫_ℂ≤Complex.re ⟪v,A' v⟫_ℂ:=by
    have hh:=actual_positive_quad (A'-A) (sub_nonneg.mpr h) v
    rw [ContinuousLinearMap.sub_apply,inner_sub_right,Complex.sub_re] at hh
    exact sub_nonneg.mp hh
  have hL:=localizedTraceWeight_normal D hD atTop Bn _ (fun n v=>hDom _ _ (cycleRegularized_le B hB hr n) v)
    (fun v=>(hEval v).continuousAt.tendsto.comp hBn)
  have hR:=localizedTraceWeight_normal D hD atTop Cn _ (fun n v=>hDom _ _ (cycleRegularized_le C hC hr n) v)
    (fun v=>(hEval v).continuousAt.tendsto.comp hCn)
  change localizedTraceWeight D hD (cfc (fun t:ℝ=>t^r) B)=localizedTraceWeight D hD (cfc (fun t:ℝ=>t^r) C)
  rw [hL,hR]
  simp_rw [hEq]
end Trace
end
end R407
