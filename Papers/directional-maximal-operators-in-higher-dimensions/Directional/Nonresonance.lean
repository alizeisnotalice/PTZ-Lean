import Directional.Equidistribution
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
namespace Directional
open MeasureTheory Set Metric
open scoped ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 1200000

def frequencyFunctional {I:Type*} [Fintype I] {d:ℕ} (k:I→ℤ) (j:Fin d):
    (I→Fin d→ℝ)→ₗ[ℝ] ℝ where
  toFun := fun ξ=>∑ v,(k v:ℝ)*ξ v j
  map_add' f g:=by simp [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' a f:=by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v hv
    ring

lemma frequencyFunctional_ker_proper {I:Type*} [Fintype I] {d:ℕ}
    {k:I→ℤ} (hk:k≠0) (j:Fin d):LinearMap.ker (frequencyFunctional k j)≠⊤:=by
  classical
  obtain ⟨v,hv⟩:=Function.ne_iff.mp hk
  let f:I→Fin d→ℝ:=fun i _=>if i=v then 1 else 0
  have hf:frequencyFunctional k j f=(k v:ℝ):=by
    change ∑ i,(k i:ℝ)*(if i=v then 1 else 0)=_
    simp [Finset.sum_ite_eq']
  intro htop
  have H:f∈LinearMap.ker (frequencyFunctional k j):=by rw [htop];trivial
  rw [LinearMap.mem_ker,hf] at H
  exact hv (by exact_mod_cast H)

lemma frequencyKernel_null {I:Type*} [Fintype I] {d:ℕ}
    {k:I→ℤ} (hk:k≠0) (j:Fin d):
    volume (LinearMap.ker (frequencyFunctional k j):Set (I→Fin d→ℝ))=0:=
  Measure.addHaar_submodule volume _ (frequencyFunctional_ker_proper hk j)

/-- Actual arbitrary-small perturbation, using countably many null
hyperplane kernels. The first transverse coordinate alone can be made
integer-nonresonant, hence the required vector condition follows. -/
theorem actual_nonresonance_perturbation {I:Type*} [Fintype I] {d:ℕ}
    (hd:0<d) (ξ0:I→Fin d→ℝ) {δ:ℝ} (hδ:0<δ):
    ∃ ξ:I→Fin d→ℝ,dist ξ ξ0<δ ∧ Nonresonant ξ:=by
  classical
  let j:Fin d:=⟨0,hd⟩
  let B:Set (I→Fin d→ℝ):=⋃ k:{k:I→ℤ // k≠0}, (LinearMap.ker (frequencyFunctional k.val j):Set (I→Fin d→ℝ))
  have hB:volume B=0:=measure_iUnion_null (fun k=>frequencyKernel_null k.property j)
  have hball:0<volume (ball ξ0 δ):=measure_ball_pos volume ξ0 hδ
  have hex:∃ ξ∈ball ξ0 δ,ξ∉B:=by
    by_contra! H
    exact hball.ne' (measure_mono_null (show ball ξ0 δ⊆B from H) hB)
  obtain ⟨ξ,hξ,havoid⟩:=hex
  refine ⟨ξ,hξ,fun k hk=>⟨j,?_⟩⟩
  intro H
  apply havoid
  exact mem_iUnion.mpr ⟨⟨k,hk⟩,H⟩

end
end Directional
