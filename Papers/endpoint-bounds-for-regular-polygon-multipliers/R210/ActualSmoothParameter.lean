import R210.ActualAffineKernels
namespace R210.Actual
open MeasureTheory Set Filter Complex
open scoped ENNReal Classical SchwartzMap
noncomputable section
set_option maxHeartbeats 2600000

def jointPartial {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i:Fin 2) (F:E×Plane→ℂ):E×Plane→ℂ:=fun z=>fderiv ℝ F z (0,axis i)

def jointIter {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i:Fin 2):ℕ→(E×Plane→ℂ)→(E×Plane→ℂ)
  | 0, F => F
  | k+1, F => jointPartial i (jointIter i k F)

lemma jointIter_smooth {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i:Fin 2) (k:ℕ) {F:E×Plane→ℂ} (hF:ContDiff ℝ (↑(⊤:ℕ∞)) F):
    ContDiff ℝ (↑(⊤:ℕ∞)) (jointIter i k F):=by
  induction k with
  | zero=>exact hF
  | succ k ih=>
    unfold jointIter jointPartial
    exact (contDiff_infty_iff_fderiv.mp ih).2.clm_apply contDiff_const

lemma partialIter_support (s:𝓢(Plane,ℂ)) (i:Fin 2) (k:ℕ) :
    tsupport (⇑(partialIter i k s)) ⊆ tsupport (⇑s):=by
  induction k with
  | zero=>rfl
  | succ k ih=>
    apply le_trans _ ih
    apply closure_minimal _ isClosed_closure
    intro x hx
    have H: x∈Function.support (fderiv ℝ (⇑(partialIter i k s))):=by
      intro H
      apply hx
      simp only [partialIter,specPartial,SchwartzMap.pderivCLM_apply]
      change fderiv ℝ (⇑(partialIter i k s)) x=0 at H
      rw [H,ContinuousLinearMap.zero_apply]
    exact support_fderiv_subset ℝ H

/-- True smooth compactly supported slice of a jointly smooth parameter
family, with no assumptions about the derivative bounds. -/
def parameterSlice {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F:E×Plane→ℂ) (hF:ContDiff ℝ (↑(⊤:ℕ∞)) F) (p:E)
    (K:Set Plane) (hK:IsCompact K) (hs:∀ x,x∉K→F (p,x)=0):𝓢(Plane,ℂ):=
  R493.actualSchwartzOfCompact (fun x=>F (p,x)) (hF.comp (contDiff_prodMk_right p))
    (HasCompactSupport.intro (K:=K) hK hs)

lemma parameterSlice_apply {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F:E×Plane→ℂ) (hF:ContDiff ℝ (↑(⊤:ℕ∞)) F) (p:E)
    (K:Set Plane) (hK:IsCompact K) (hs:∀ x,x∉K→F (p,x)=0) (x:Plane):
    parameterSlice F hF p K hK hs x=F (p,x):=rfl

lemma slice_partial_true {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i:Fin 2) (k:ℕ) (F:E×Plane→ℂ) (hF:ContDiff ℝ (↑(⊤:ℕ∞)) F)
    (p:E) (K:Set Plane) (hK:IsCompact K) (hs:∀ x,x∉K→F (p,x)=0):
    ∀ x,partialIter i k (parameterSlice F hF p K hK hs) x=jointIter i k F (p,x):=by
  induction k with
  | zero=>intro x;rfl
  | succ k ih=>
    intro x
    unfold partialIter specPartial jointIter jointPartial
    rw [SchwartzMap.pderivCLM_apply,show ⇑(partialIter i k (parameterSlice F hF p K hK hs))=(fun x=>jointIter i k F (p,x)) from funext ih]
    have H:HasFDerivAt (fun x=>jointIter i k F (p,x))
        ((fderiv ℝ (jointIter i k F) (p,x)).comp (ContinuousLinearMap.inr ℝ E Plane)) x:=
      ((jointIter_smooth i k hF).differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp x (hasFDerivAt_prodMk_right p x)
    rw [H.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply]

/-- Compact parameter control of genuine pure partial derivatives,
uniform throughout a fixed compact spatial support. -/
theorem parameter_derivative_bound {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F:E×Plane→ℂ) (hF:ContDiff ℝ (↑(⊤:ℕ∞)) F)
    (P:Set E) (hP:IsCompact P) (K:Set Plane) (hK:IsCompact K)
    (hs:∀ p∈P,∀ x,x∉K→F (p,x)=0) (i:Fin 2) (k:ℕ):
    ∃ C:ℝ,0≤C ∧ ∀ p (hp:p∈P) x,
      ‖partialIter i k (parameterSlice F hF p K hK (hs p hp)) x‖≤C:=by
  have H:Continuous (fun z:E×Plane=>‖jointIter i k F z‖):=(jointIter_smooth i k hF).continuous.norm
  obtain ⟨C,hC⟩:=(hP.prod hK).bddAbove_image H.continuousOn
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro p hp x
  by_cases hx:x∈K
  · rw [slice_partial_true]
    exact (hC ⟨(p,x),⟨hp,hx⟩,rfl⟩).trans (le_max_left _ _)
  · have hSupp:tsupport (⇑(parameterSlice F hF p K hK (hs p hp)))⊆K:=by
      apply closure_minimal _ hK.isClosed
      intro z hz;by_contra hh;exact hz (hs p hp z hh)
    have hD: x∉tsupport (⇑(partialIter i k (parameterSlice F hF p K hK (hs p hp)))):=
      fun h=>hx (hSupp (partialIter_support _ _ _ h))
    rw [Function.notMem_support.mp (fun h=>hD (subset_tsupport _ h)),norm_zero]
    exact le_max_right _ _

end
end R210.Actual
