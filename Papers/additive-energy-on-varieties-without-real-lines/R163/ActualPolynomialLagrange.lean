import R163.ActualMixedDegreeGate
import Mathlib.Analysis.Calculus.LagrangeMultipliers

/-! Actual strictly differentiable polynomial gradients and constrained
maxima on a real polynomial level in a component of an open set. -/
namespace R163.Actual
open Set MvPolynomial Filter
open scoped BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000

theorem actual_poly_strict_gradient {n:ℕ} (P:MvPolynomial (Fin n) ℝ) (x:RealCoords n):
    ∃ L:RealCoords n →L[ℝ] ℝ,HasStrictFDerivAt (fun y=>MvPolynomial.eval y P) L x∧
      ∀ i:Fin n,L (Pi.single i 1)=MvPolynomial.eval x (pderiv i P):=by
  induction P using MvPolynomial.induction_on with
  | C c=>exact ⟨0,by simpa using hasStrictFDerivAt_const (𝕜:=ℝ) c x,fun i=>by simp⟩
  | add p q hp hq=>
    obtain ⟨A,hA,hAp⟩:=hp
    obtain ⟨B,hB,hBp⟩:=hq
    exact ⟨A+B,by simpa only [map_add] using hA.add hB,fun i=>by simp [hAp,hBp]⟩
  | mul_X p j hp=>
    obtain ⟨A,hA,hAp⟩:=hp
    let B:RealCoords n →L[ℝ] ℝ:=ContinuousLinearMap.proj j
    have hB:HasStrictFDerivAt (fun y:RealCoords n=>y j) B x:=hasStrictFDerivAt_apply j x
    refine ⟨MvPolynomial.eval x p • B + x j • A,by simpa only [map_mul,MvPolynomial.eval_X] using hA.mul hB,?_⟩
    intro i
    rw [pderiv_mul]
    by_cases hi:j=i
    · subst j
      simp [B,Pi.single_eq_same,hAp,pderiv_X_self,smul_eq_mul]
      ring
    · simp [B,Pi.single_apply,hi,pderiv_X_of_ne hi,hAp,smul_eq_mul]
      ring

theorem actual_poly_lagrange {n:ℕ} (H Q:MvPolynomial (Fin n) ℝ) (x:RealCoords n)
    (hs:∃ i,MvPolynomial.eval x (pderiv i H)≠0)
    (hmax:IsLocalMaxOn (fun y=>MvPolynomial.eval y Q) {y|MvPolynomial.eval y H=MvPolynomial.eval x H} x):
    ∃ t:ℝ,∀ i:Fin n,MvPolynomial.eval x (pderiv i Q)=t*MvPolynomial.eval x (pderiv i H):=by
  obtain ⟨A,hA,hAp⟩:=actual_poly_strict_gradient H x
  obtain ⟨B,hB,hBp⟩:=actual_poly_strict_gradient Q x
  have hextr:IsLocalExtrOn (fun y=>MvPolynomial.eval y Q) {y|MvPolynomial.eval y H=MvPolynomial.eval x H} x:=Or.inr hmax
  obtain ⟨a,b,hab,h0⟩:=hextr.exists_multipliers_of_hasStrictFDerivAt_1d hA hB
  have hb:b≠0:=by
    intro he
    have ha:a≠0:=fun h=>hab (by ext <;> simp [h,he])
    obtain ⟨i,hi⟩:=hs
    have hh:=congrArg (fun L:RealCoords n →L[ℝ] ℝ=>L (Pi.single i 1)) h0
    change (a • A+b • B) (Pi.single i 1)=0 at hh
    simp [hAp,hBp,he,smul_eq_mul,ha,hi] at hh
  refine ⟨-a/b,fun i=>?_⟩
  have hh:=congrArg (fun L:RealCoords n →L[ℝ] ℝ=>L (Pi.single i 1)) h0
  change (a • A+b • B) (Pi.single i 1)=0 at hh
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,hAp,hBp,smul_eq_mul] at hh
  -- The single real multiplier, with no auxiliary regularity premise.
  field_simp
  nlinarith [hh]

theorem component_positive_local_max_on_closed {n:ℕ}
    (U S:Set (RealCoords n)) (hU:IsOpen U) (hS:IsClosed S)
    (f:RealCoords n→ℝ) (hf:Continuous f)
    (hpos:∀ x,0<f x→x∈U) (hcoerc:∃ R:ℝ,∀ x,R<‖x‖→f x≤0)
    {x:RealCoords n} (hxS:x∈S) (hx:0<f x):
    ∃ y∈connectedComponentIn U x,y∈S∧0<f y∧IsLocalMaxOn f S y := by
  let C:=connectedComponentIn U x
  let H:={z|f x≤f z}
  have hHc:IsClosed H:=isClosed_le continuous_const hf
  obtain ⟨R,hR⟩:=hcoerc
  have hHb:Bornology.IsBounded H:=(Metric.isBounded_closedBall (x:=(0:RealCoords n)) (r:=R)).subset (by
    intro y hy
    change f x≤f y at hy
    change dist y 0≤R
    rw [dist_zero_right]
    by_contra! hn
    exact not_lt_of_ge (hR y hn) (hx.trans_le hy))
  have hH:IsCompact H:=Metric.isCompact_iff_isClosed_bounded.mpr ⟨hHc,hHb⟩
  have hK:IsCompact ((H∩closure C)∩S):=(hH.inter_right isClosed_closure).inter_right hS
  have hxK:x∈(H∩closure C)∩S:=⟨⟨(show f x≤f x from le_rfl),subset_closure (mem_connectedComponentIn (hpos x hx))⟩,hxS⟩
  obtain ⟨y,hy,hymax⟩:=hK.exists_isMaxOn ⟨x,hxK⟩ hf.continuousOn
  have hfy:0<f y:=hx.trans_le hy.1.1
  have hyC:y∈C:=closure_component_inter_open hU (hpos y hfy) hy.1.2
  refine ⟨y,hyC,hy.2,hfy,?_⟩
  have hnear:C∈𝓝[S] y:=mem_nhdsWithin_of_mem_nhds (hU.connectedComponentIn.mem_nhds hyC)
  filter_upwards [hnear,eventually_mem_nhdsWithin (a:=y) (s:=S)] with z hzC hzS
  by_cases h:f x≤f z
  · exact hymax ⟨⟨h,subset_closure hzC⟩,hzS⟩
  · exact (le_of_lt (lt_of_not_ge h)).trans hy.1.1

end
end R163.Actual
