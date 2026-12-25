import R407.ActualTraceNormTriangle
import Mathlib.Analysis.Normed.Module.Completion
namespace R407
open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 280000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]

abbrev TrueOrbitVNSet := Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD))

lemma actualTraceMoment_zero {p:ℝ}(hp:0<p):
    actualTraceMoment (Γ:=Γ) D hD p 0=0:=by
  unfold actualTraceMoment
  rw [star_zero,zero_mul,cfc_apply_zero]
  simp [Real.zero_rpow (by positivity: p/2≠0),localizedTraceWeight]

/-- Actual CFC homogeneity under complex scalar multiplication, including
zero and infinite trace, from spectral scaling and true trace homogeneity. -/
theorem actualTraceMoment_smul (T:OrbitOp (Γ:=Γ) D)(c:ℂ){p:ℝ}(hp:0<p):
    actualTraceMoment D hD p (c•T)=ENNReal.ofReal (‖c‖^p)*actualTraceMoment D hD p T := by
  let B:=star T*T
  let f:ℝ→ℝ:=fun t=>t^(p/2)
  have hB:IsSelfAdjoint B:=IsSelfAdjoint.star_mul_self T
  have hB0:0≤B:=star_mul_self_nonneg T
  have hf:Continuous f:=Real.continuous_rpow_const (by positivity)
  have hScale:star (c•T)*(c•T)=((‖c‖^2:ℝ):ℂ)•B := by
    rw [star_smul,smul_mul_assoc,mul_smul_comm,smul_smul]
    have he:star c*c=((‖c‖^2:ℝ):ℂ):=by
      rw [Complex.star_def,←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq]
    rw [he]
  have hCfc:cfc f (((‖c‖^2:ℝ):ℂ)•B)=((‖c‖^p:ℝ):ℂ)•cfc f B := by
    have hs:cfc (fun t:ℝ=>‖c‖^2*t) B=(‖c‖^2:ℝ)•B:=cfc_const_mul_id _ B hB
    change cfc (fun t:ℝ=>‖c‖^2*t) B=((‖c‖^2:ℝ):ℂ)•B at hs
    rw [←hs,←cfc_comp' f (fun t:ℝ=>‖c‖^2*t) B hf.continuousOn (by fun_prop) hB]
    have hfun:cfc (fun t:ℝ=>f (‖c‖^2*t)) B=cfc (fun t=>‖c‖^p*f t) B:=by
      apply cfc_congr
      intro t ht
      have ht0:=spectrum_nonneg_of_nonneg hB0 ht
      change (‖c‖^2*t)^(p/2)=‖c‖^p*t^(p/2)
      rw [Real.mul_rpow (sq_nonneg _) ht0,←Real.rpow_natCast,←Real.rpow_mul (norm_nonneg c)]
      congr 1
      norm_num <;> ring
    rw [hfun,cfc_const_mul _ _ _ hf.continuousOn]
    rfl
  unfold actualTraceMoment
  rw [hScale,hCfc,actual_real_smul_trace D hD _ (Real.rpow_nonneg (norm_nonneg _) _)]

theorem actualTracePNorm_smul (T:OrbitOp (Γ:=Γ) D)(c:ℂ){p:ℝ}(hp:0<p):
    actualTracePNorm D hD p (c•T)=‖c‖*actualTracePNorm D hD p T := by
  unfold actualTracePNorm
  rw [actualTraceMoment_smul D hD T c hp,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _),
    Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _) ENNReal.toReal_nonneg,
    ←Real.rpow_mul (norm_nonneg c),show p*(1/p)=1 by field_simp,Real.rpow_one]

theorem actualTraceMoment_definite (T:OrbitOp (Γ:=Γ) D)
    (hT:T∈TrueOrbitVNSet D hD){p:ℝ}(hp:0<p):
    actualTraceMoment D hD p T=0↔T=0 := by
  constructor
  · intro hz
    let B:=star T*T
    let A:=cfc (fun t:ℝ=>t^(p/2)) B
    have hB0:0≤B:=star_mul_self_nonneg T
    have hA0:0≤A:=cfc_nonneg (fun t ht=>Real.rpow_nonneg (spectrum_nonneg_of_nonneg hB0 ht) _)
    have hAm:A∈TrueOrbitVNSet D hD:=
      tensor_cfc_mem_of_bicommutant _ _ (actual_bicomm_mul _ (tensorVN_star_mem_general D hD T hT) hT)
        (IsSelfAdjoint.star_mul_self T) _ (Real.continuous_rpow_const (by positivity))
    have hAz:A=0:=localizedTraceWeight_faithful_positive D hD A hAm hA0 hz
    have hh:cfc (fun t:ℝ=>t^(2/p)) A=B := by
      unfold A
      rw [←cfc_comp' (fun t:ℝ=>t^(2/p)) (fun t:ℝ=>t^(p/2)) B
        (Real.continuous_rpow_const (by positivity)).continuousOn (Real.continuous_rpow_const (by positivity)).continuousOn
        (IsSelfAdjoint.of_nonneg hB0)]
      have he:cfc (fun t:ℝ=>(t^(p/2))^(2/p)) B=cfc (fun t:ℝ=>t) B:=by
        apply cfc_congr
        intro t ht
        change (t^(p/2))^(2/p)=t
        rw [←Real.rpow_mul (spectrum_nonneg_of_nonneg hB0 ht),show p/2*(2/p)=1 by field_simp,Real.rpow_one]
      rw [he,cfc_id' ℝ B (IsSelfAdjoint.of_nonneg hB0)]
    rw [hAz,cfc_apply_zero,Real.zero_rpow (by positivity:2/p≠0),map_zero] at hh
    apply ContinuousLinearMap.ext
    intro v
    have he:=actual_square_inner T v
    change Complex.re ⟪v,B v⟫_ℂ=‖T v‖^2 at he
    rw [←hh,ContinuousLinearMap.zero_apply,inner_zero_right,Complex.zero_re] at he
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (T v)])
  · rintro rfl
    exact actualTraceMoment_zero D hD hp

theorem actualTracePNorm_definite (T:OrbitOp (Γ:=Γ) D)
    (hT:T∈TrueOrbitVNSet D hD){p:ℝ}(hp:0<p)(hTf:actualTraceMoment D hD p T≠∞):
    actualTracePNorm D hD p T=0↔T=0 := by
  unfold actualTracePNorm
  rw [Real.rpow_eq_zero ENNReal.toReal_nonneg (by positivity:1/p≠0),ENNReal.toReal_eq_zero_iff]
  simp only [hTf,or_false,actualTraceMoment_definite D hD T hT hp]

theorem actualTraceMoment_unitary_left (T U:OrbitOp (Γ:=Γ) D)(hU:star U*U=1)(p:ℝ):
    actualTraceMoment D hD p (U*T)=actualTraceMoment D hD p T := by
  unfold actualTraceMoment
  rw [StarMul.star_mul,mul_assoc (star T),←mul_assoc (star U),hU,one_mul]

theorem actualTraceMoment_star (T:OrbitOp (Γ:=Γ) D)(hT:T∈TrueOrbitVNSet D hD){p:ℝ}(hp:0<p):
    actualTraceMoment D hD p (star T)=actualTraceMoment D hD p T := by
  unfold actualTraceMoment
  rw [star_star,←localizedTraceWeight_power_cycle D hD T hT (by positivity:p/2>0)]

theorem actualTraceMoment_unitary_right (T U:OrbitOp (Γ:=Γ) D)
    (hT:T∈TrueOrbitVNSet D hD)(hUm:U∈TrueOrbitVNSet D hD)(hU:U*star U=1){p:ℝ}(hp:0<p):
    actualTraceMoment D hD p (T*U)=actualTraceMoment D hD p T := by
  rw [←actualTraceMoment_star D hD (T*U) (actual_bicomm_mul _ hT hUm) hp,StarMul.star_mul,
    actualTraceMoment_unitary_left D hD (star T) (star U) (by rw [star_star,hU]),
    actualTraceMoment_star D hD T hT hp]

lemma trueOrbitVN_add (T U:OrbitOp (Γ:=Γ) D)(hT:T∈TrueOrbitVNSet D hD)(hU:U∈TrueOrbitVNSet D hD):
    T+U∈TrueOrbitVNSet D hD:=by
  apply Set.mem_centralizer_iff.mpr
  intro B hB
  rw [mul_add,add_mul,Set.mem_centralizer_iff.mp hT B hB,Set.mem_centralizer_iff.mp hU B hB]

lemma trueOrbitVN_smul (T:OrbitOp (Γ:=Γ) D)(hT:T∈TrueOrbitVNSet D hD)(c:ℂ):
    c•T∈TrueOrbitVNSet D hD:=by
  apply Set.mem_centralizer_iff.mpr
  intro B hB
  rw [mul_smul_comm,smul_mul_assoc,Set.mem_centralizer_iff.mp hT B hB]

lemma trueOrbitVN_one : (1:OrbitOp (Γ:=Γ) D)∈TrueOrbitVNSet D hD:=by
  apply Set.mem_centralizer_iff.mpr
  simp

/-- The actual bounded finite trace-p members form a concrete complex
submodule of the genuine group VN operators. -/
def trueTraceLpSubmodule (p:ℝ)(hp:1≤p):Submodule ℂ (OrbitOp (Γ:=Γ) D) where
  carrier:={T|T∈TrueOrbitVNSet D hD∧actualTraceMoment D hD p T≠∞}
  zero_mem':=⟨by apply Set.mem_centralizer_iff.mpr;simp,
    by rw [actualTraceMoment_zero D hD (zero_lt_one.trans_le hp)];exact ENNReal.zero_ne_top⟩
  add_mem':=by
    intro T U hT hU
    exact ⟨trueOrbitVN_add D hD T U hT.1 hU.1,actualTraceMoment_add_finite D hD T U hT.1 hU.1 hp hT.2 hU.2⟩
  smul_mem':=by
    intro c T hT
    exact ⟨trueOrbitVN_smul D hD T hT.1 c,by
      rw [actualTraceMoment_smul D hD T c (zero_lt_one.trans_le hp)]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT.2⟩

def ActualTraceLpCore (p:ℝ)[Fact (1≤p)]:Type _ :=
  trueTraceLpSubmodule (Γ:=Γ) D hD p (Fact.out:(1:ℝ)≤p)

instance (p:ℝ)[Fact (1≤p)]:AddCommGroup (ActualTraceLpCore (Γ:=Γ) D hD p):=
  inferInstanceAs (AddCommGroup (trueTraceLpSubmodule D hD p (Fact.out:(1:ℝ)≤p)))
instance (p:ℝ)[Fact (1≤p)]:Module ℂ (ActualTraceLpCore (Γ:=Γ) D hD p):=
  inferInstanceAs (Module ℂ (trueTraceLpSubmodule D hD p (Fact.out:(1:ℝ)≤p)))
instance (p:ℝ)[Fact (1≤p)]:Norm (ActualTraceLpCore (Γ:=Γ) D hD p):=
  ⟨fun a=>actualTracePNorm D hD p a.val⟩

def actualTraceNormedCore (p:ℝ)[Fact (1≤p)]:NormedSpace.Core ℂ (ActualTraceLpCore (Γ:=Γ) D hD p) where
  norm_nonneg a:=actualTracePNorm_nonneg D hD p a.val
  norm_smul c a:=actualTracePNorm_smul D hD a.val c (zero_lt_one.trans_le (Fact.out:(1:ℝ)≤p))
  norm_triangle a b:=actualTracePNorm_triangle D hD a.val b.val a.property.1 b.property.1 (Fact.out:(1:ℝ)≤p) a.property.2 b.property.2
  norm_eq_zero_iff a:=by
    change actualTracePNorm D hD p a.val=0↔a=0
    rw [actualTracePNorm_definite D hD a.val a.property.1 (zero_lt_one.trans_le (Fact.out:(1:ℝ)≤p)) a.property.2]
    exact ⟨fun h=>Subtype.ext h,fun h=>congrArg Subtype.val h⟩

instance (p:ℝ)[Fact (1≤p)]:NormedAddCommGroup (ActualTraceLpCore (Γ:=Γ) D hD p):=
  NormedAddCommGroup.ofCore (actualTraceNormedCore D hD p)
instance (p:ℝ)[Fact (1≤p)]:NormedSpace ℂ (ActualTraceLpCore (Γ:=Γ) D hD p):=
  NormedSpace.ofCore (actualTraceNormedCore D hD p)

abbrev ActualTraceLpCompletion (p:ℝ)[Fact (1≤p)]:Type _ :=
  UniformSpace.Completion (ActualTraceLpCore (Γ:=Γ) D hD p)

end
end R407
