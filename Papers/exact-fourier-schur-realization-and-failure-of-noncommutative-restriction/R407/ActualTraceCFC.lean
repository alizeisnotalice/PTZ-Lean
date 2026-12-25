import R407.ActualTraceTracial
import Mathlib.Analysis.InnerProductSpace.StarOrder
namespace R407
open scoped ContinuousFunctionalCalculus
open Filter Set
noncomputable section
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

section Generic
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
abbrev HOp (H:Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := H→L[ℂ]H

/-- Every actual bounded operator commuting with self-adjoint A commutes with
its genuine real continuous functional calculus. Explicit proof through
Stone–Weierstrass dense polynomial functions and the closed commutator
equation, not a hypothesized VN spectral closure. -/
theorem commute_real_cfc (A B:HOp H) (hA:IsSelfAdjoint A) (hBA:Commute B A)
    (f:ℝ→ℝ) (hf:Continuous f) :
    Commute B (cfc f A) := by
  let φ:=cfcHom (R:=ℝ) hA
  let p : C(spectrum ℝ A,ℝ)→Prop:=fun g=>Commute B (φ g)
  have hpClosed:IsClosed {g:C(spectrum ℝ A,ℝ)|p g} := by
    change IsClosed {g:C(spectrum ℝ A,ℝ)|B*φ g=φ g*B}
    exact isClosed_eq (continuous_const.mul (cfcHom_continuous hA)) ((cfcHom_continuous hA).mul continuous_const)
  have hp:∀g:C(spectrum ℝ A,ℝ),p g := by
    intro g
    refine ContinuousMap.induction_on_of_compact (p:=p) ?_ ?_ ?_ ?_ ?_ ?_ g
    · intro r
      change Commute B (φ (ContinuousMap.const (spectrum ℝ A) r))
      have hc:ContinuousMap.const (spectrum ℝ A) r=algebraMap ℝ C(spectrum ℝ A,ℝ) r:=rfl
      rw [hc,AlgHomClass.commutes]
      exact (Algebra.commutes r B).symm
    · change Commute B (φ ((ContinuousMap.id ℝ).restrict (spectrum ℝ A)))
      rw [show φ ((ContinuousMap.id ℝ).restrict (spectrum ℝ A))=A from cfcHom_id hA]
      exact hBA
    · change Commute B (φ (star ((ContinuousMap.id ℝ).restrict (spectrum ℝ A))))
      rw [map_star,show φ ((ContinuousMap.id ℝ).restrict (spectrum ℝ A))=A from cfcHom_id hA,hA.star_eq]
      exact hBA
    · intro g h hg hh
      change Commute B (φ (g+h))
      rw [map_add]
      exact hg.add_right hh
    · intro g h hg hh
      change Commute B (φ (g*h))
      rw [map_mul]
      exact hg.mul_right hh
    · intro g hg
      exact hpClosed.mem_of_frequently_of_tendsto hg tendsto_id
  rw [cfc_apply f A hA hf.continuousOn]
  exact hp _

theorem tensor_cfc_mem_of_bicommutant (S:Set (HOp H)) (A:HOp H)
    (hA:A∈Set.centralizer (Set.centralizer S)) (hself:IsSelfAdjoint A)
    (f:ℝ→ℝ) (hf:Continuous f) :
    cfc f A ∈ Set.centralizer (Set.centralizer S) := by
  apply Set.mem_centralizer_iff.mpr
  intro B hB
  exact commute_real_cfc A B hself ((Set.mem_centralizer_iff.mp hA) B hB) f hf

/-- Actual positive operators in the genuine double commutant have a
self-adjoint operator square root inside that same algebra. -/
theorem tensor_positive_sqrt (S:Set (HOp H)) (A:HOp H)
    (hA:A∈Set.centralizer (Set.centralizer S)) (hpos:0≤A) :
    ∃B:HOp H,B∈Set.centralizer (Set.centralizer S)∧IsSelfAdjoint B∧star B*B=A := by
  let B:=cfc Real.sqrt A
  have hself:IsSelfAdjoint A:=IsSelfAdjoint.of_nonneg hpos
  have hBself:IsSelfAdjoint B:=cfc_predicate _ _
  refine ⟨B,tensor_cfc_mem_of_bicommutant S A hA hself Real.sqrt Real.continuous_sqrt,hBself,?_⟩
  rw [hBself.star_eq]
  change cfc Real.sqrt A*cfc Real.sqrt A=A
  rw [←cfc_mul ..]
  have he : cfc (fun x:ℝ=>Real.sqrt x*Real.sqrt x) A=cfc (fun x:ℝ=>x) A :=
    cfc_congr (fun x hx=>Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hpos hx))
  rw [he,cfc_id' ℝ A hself]

end Generic
end
end R407
