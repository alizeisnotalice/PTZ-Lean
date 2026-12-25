import R407.ActualTraceSupportLimit
namespace R407
open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 300000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]

lemma tracePNorm_tendsto_zero (Y:ℕ→OrbitOp (Γ:=Γ) D){p:ℝ}(hp:0<p)
    (h:Tendsto (fun n=>actualTraceMoment D hD p (Y n)) atTop (𝓝 0)):
    Tendsto (fun n=>actualTracePNorm D hD p (Y n)) atTop (𝓝 0) := by
  have ht:= (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h
  have ht':Tendsto (fun n=>(actualTraceMoment D hD p (Y n)).toReal) atTop (𝓝 0):=by
    simpa only [Function.comp_apply,ENNReal.toReal_zero] using ht
  have hh:= (Real.continuous_rpow_const (by positivity:0≤1/p)).continuousAt.tendsto.comp ht'
  simpa only [Function.comp_apply,actualTracePNorm,Real.zero_rpow (by positivity:1/p≠0)] using hh

lemma orbitFiniteComplement_proj (n:ℕ):
    (1-orbitFiniteP (Γ:=Γ) D hD n)^2=1-orbitFiniteP D hD n ∧
    IsSelfAdjoint (1-orbitFiniteP (Γ:=Γ) D hD n) := by
  let P:=orbitFiniteP (Γ:=Γ) D hD n
  have hP2:P^2=P:=(orbitFiniteP_proj D hD n).1
  have hPs:IsSelfAdjoint P:=(orbitFiniteP_proj D hD n).2
  constructor
  · change (1-P)^2=1-P
    calc
      (1-P)^2=1-P-P+P^2:=by noncomm_ring
      _=1-P:=by rw [hP2];abel
  · change star (1-P)=1-P
    rw [star_sub,star_one,hPs.star_eq]

lemma orbitFiniteComplement_norm_le (n:ℕ):‖1-orbitFiniteP (Γ:=Γ) D hD n‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  exact actual_projection_norm _ (orbitFiniteComplement_proj D hD n).1 (orbitFiniteComplement_proj D hD n).2 v

lemma finiteMoment_of_carrier (Y Q:OrbitOp (Γ:=Γ) D)(hQ:0≤Q)(hQf:localizedTraceWeight D hD Q≠∞)
    (hYQ:Y*Q=Y){p:ℝ}(hp:0<p):actualTraceMoment D hD p Y≠∞:=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQf) (supportedMoment_bound D hD Y Q hQ hYQ hp)

/-- Each left tail of the actual finite projection exhaustion goes to
zero in the original trace-p norm on operators with finite positive right carrier. -/
theorem supported_left_tail (X Q:OrbitOp (Γ:=Γ) D)(hX:X∈TrueOrbitVNSet D hD)
    (hQ:0≤Q)(hQf:localizedTraceWeight D hD Q≠∞)(hXQ:X*Q=X){p:ℝ}(hp:0<p):
    (∀n:ℕ,actualTraceMoment D hD p ((1-orbitFiniteP D hD n)*X)≠∞) ∧
    Tendsto (fun n:ℕ=>actualTracePNorm D hD p ((1-orbitFiniteP D hD n)*X)) atTop (𝓝 0) := by
  let Y (n:ℕ):=(1-orbitFiniteP (Γ:=Γ) D hD n)*X
  have hYm (n:ℕ):Y n∈TrueOrbitVNSet D hD:=actual_bicomm_mul _
    (trueOrbitVN_sub D hD _ _ (trueOrbitVN_one D hD) (orbitFiniteP_mem D hD n)) hX
  have hYQ (n:ℕ):Y n*Q=Y n:=by unfold Y;rw [mul_assoc,hXQ]
  have hYn (n:ℕ):‖Y n‖≤‖X‖:=by
    apply (norm_mul_le _ _).trans
    exact (mul_le_mul_of_nonneg_right (orbitFiniteComplement_norm_le D hD n) (norm_nonneg _)).trans_eq (one_mul _)
  have hX2:actualTraceMoment D hD 2 X≠∞:=finiteMoment_of_carrier D hD X Q hQ hQf hXQ (by norm_num)
  exact ⟨fun n=>finiteMoment_of_carrier D hD (Y n) Q hQ hQf (hYQ n) hp,
    tracePNorm_tendsto_zero D hD Y hp (supportedMoment_tendsto_zero D hD Y Q hYm hQ hQf hYQ _ hYn hp
      (actualTraceMoment_two_left_tail D hD X hX hX2))⟩

/-- A finite positive two-sided carrier gives actual trace-p corner
convergence for all p≥1. -/
theorem twoCarrier_finite_corner_dense (X Q Q':OrbitOp (Γ:=Γ) D)(hX:X∈TrueOrbitVNSet D hD)
    (hQ:0≤Q)(hQ':0≤Q')(hQf:localizedTraceWeight D hD Q≠∞)(hQ'f:localizedTraceWeight D hD Q'≠∞)
    (hXQ:X*Q=X)(hQX:Q'*X=X){p:ℝ}(hp:1≤p):
    Tendsto (fun n:ℕ=>actualTracePNorm D hD p (X-orbitFiniteP D hD n*X*orbitFiniteP D hD n)) atTop (𝓝 0) := by
  have hp0:0<p:=zero_lt_one.trans_le hp
  let P (n:ℕ):=orbitFiniteP (Γ:=Γ) D hD n
  let Y (n:ℕ):=(1-P n)*X
  let Z (n:ℕ):=X*(1-P n)
  let U (n:ℕ):=P n*Z n
  have hY:=supported_left_tail D hD X Q hX hQ hQf hXQ hp0
  have hstarQ:star X*Q'=star X:=by
    have h:=congrArg star hQX
    rwa [StarMul.star_mul,(IsSelfAdjoint.of_nonneg hQ').star_eq] at h
  have hZs:=supported_left_tail D hD (star X) Q' (tensorVN_star_mem_general D hD X hX) hQ' hQ'f hstarQ hp0
  have hPc (n:ℕ):1-P n∈TrueOrbitVNSet D hD:=trueOrbitVN_sub D hD _ _ (trueOrbitVN_one D hD) (orbitFiniteP_mem D hD n)
  have hYm (n:ℕ):Y n∈TrueOrbitVNSet D hD:=actual_bicomm_mul _ (hPc n) hX
  have hZm (n:ℕ):Z n∈TrueOrbitVNSet D hD:=actual_bicomm_mul _ hX (hPc n)
  have hU (n:ℕ):U n∈TrueOrbitVNSet D hD:=actual_bicomm_mul _ (orbitFiniteP_mem D hD n) (hZm n)
  have hZstar (n:ℕ):star (Z n)=(1-P n)*star X:=by unfold Z;rw [StarMul.star_mul,star_sub,star_one,(orbitFiniteP_proj D hD n).2.star_eq]
  have hZf (n:ℕ):actualTraceMoment D hD p (Z n)≠∞:=by
    have hh:=hZs.1 n
    rw [←hZstar n,actualTraceMoment_star D hD (Z n) (hZm n) hp0] at hh
    exact hh
  have hZlim:Tendsto (fun n=>actualTracePNorm D hD p (Z n)) atTop (𝓝 0):=by
    apply hZs.2.congr
    intro n
    rw [←hZstar n,actualTracePNorm_star D hD _ (hZm n) hp0]
  have hUf (n:ℕ):actualTraceMoment D hD p (U n)≠∞∧actualTracePNorm D hD p (U n)≤actualTracePNorm D hD p (Z n):=
    actualTraceProjection_left D hD (P n) (Z n) (orbitFiniteP_mem D hD n) (hZm n)
      (orbitFiniteP_proj D hD n).1 (orbitFiniteP_proj D hD n).2 hp (hZf n)
  have hUlim:Tendsto (fun n=>actualTracePNorm D hD p (U n)) atTop (𝓝 0):=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hZlim
      (fun n=>actualTracePNorm_nonneg D hD p (U n)) (fun n=>(hUf n).2)
  have hlim:Tendsto (fun n=>actualTracePNorm D hD p (Y n)+actualTracePNorm D hD p (U n)) atTop (𝓝 0):=by
    simpa only [zero_add] using hY.2.add hUlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
  · intro n;exact actualTracePNorm_nonneg D hD p _
  · intro n
    have he:X-P n*X*P n=Y n+U n:=by unfold Y U Z;noncomm_ring
    change actualTracePNorm D hD p (X-P n*X*P n)≤actualTracePNorm D hD p (Y n)+actualTracePNorm D hD p (U n)
    rw [he]
    exact actualTracePNorm_triangle D hD _ _ (hYm n) (hU n) hp (hY.1 n) (hUf n).1
end
end R407
