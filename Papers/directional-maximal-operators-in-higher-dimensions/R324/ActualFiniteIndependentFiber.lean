import R324.ActualGaussianSemigroup
import Mathlib.MeasureTheory.Integral.Pi
namespace R324
open MeasureTheory ProbabilityTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate BigOperators
noncomputable section
set_option maxHeartbeats 1900000
variable {P:Type*}[MeasurableSpace P][TopologicalSpace P]
variable {n:ℕ}

lemma pi_insertNth_update (i:Fin (n+1))(a:P)(b:Fin n→P)(t:P):
    (i.insertNth (α:=fun _=>P) t b : Fin (n+1)→P)=Function.update (i.insertNth (α:=fun _=>P) a b) i t:=by
  funext j
  rcases i.eq_self_or_eq_succAbove j with h|⟨l,hl⟩
  · subst j
    simp
  · subst j
    rw [Fin.insertNth_apply_succAbove,Function.update_of_ne (Fin.succAbove_ne _ _),Fin.insertNth_apply_succAbove]

/-- Exact zero-mean receiver for one independently sampled coordinate
of a finite actual product probability space. -/
theorem actual_pi_fiber_integral_zero (ν:Fin (n+1)→Measure P)[∀i,IsProbabilityMeasure (ν i)]
    (i:Fin (n+1))(a:P)(F:(Fin (n+1)→P)→ℝ)
    (hF:Integrable F (Measure.pi ν))
    (hZero:∀z:Fin (n+1)→P,(∫t,F (Function.update z i t) ∂ν i)=0):
    (∫z,F z ∂Measure.pi ν)=0:=by
  let e: P×(Fin n→P) ≃ᵐ (Fin (n+1)→P):=(MeasurableEquiv.piFinSuccAbove (fun _=>P) i).symm
  have hMP:MeasurePreserving e ((ν i).prod (Measure.pi fun j=>ν (i.succAbove j))) (Measure.pi ν):=
    (measurePreserving_piFinSuccAbove ν i).symm
  have hi:Integrable (F∘e) ((ν i).prod (Measure.pi fun j=>ν (i.succAbove j))):=
    (hMP.integrable_comp hF.aestronglyMeasurable).2 hF
  rw [←hMP.integral_comp' F]
  change (∫p,(F∘e) p ∂(ν i).prod (Measure.pi fun j=>ν (i.succAbove j)))=0
  rw [integral_prod_symm _ hi]
  have hE:∀z:Fin n→P,(∫t,F (e (t,z)) ∂ν i)=0:=by
    intro z
    have he:∀t:P,e (t,z)=Function.update (i.insertNth (α:=fun _=>P) a z) i t:=by
      intro t
      change i.insertNth (α:=fun _=>P) t z=_
      exact pi_insertNth_update i a z t
    simp_rw [he]
    exact hZero _
  change (∫z:Fin n→P,(∫t,F (e (t,z)) ∂ν i) ∂Measure.pi (fun j=>ν (i.succAbove j)))=0
  simp [hE]
end
end R324
