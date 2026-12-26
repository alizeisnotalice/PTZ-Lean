import R157.CoronaActualPositiveMultiplier
namespace R157
open Set Filter MeasureTheory
open scoped Topology ENNReal lp BigOperators
noncomputable section
set_option maxHeartbeats 600000
local instance coronaMatrixBoundaryPeriodPos:Fact (0<2*Real.pi):=⟨by positivity⟩
variable {m n l:ℕ}

/-- Genuine a.e. L² matrix assembly. The analytic step supplies
scalar-row products and a finite matrix right-factor identity;
the actual vector boundary equality follows from true finite linear
combinations and scalar a.e. multiplication. -/
theorem corona_boundary_matrix_receiver
    (P:Fin m→Fin n→CoronaBoundedBoundary)
    (U:Fin l→Fin n→Fin m→CoronaBoundedBoundary)(d:Fin l→CoronaBoundedBoundary)
    (b:Fin l→Fin m→CoronaL2)(H:Fin m→CoronaL2)
    (hFactor:∀ᵐz∂coronaHaar,∀i:Fin l,∀t u:Fin m,
        ∑s:Fin n,(P t s).val z*(U i s u).val z=
          if t=u then (d i).val z else 0)
    (hRow:∀t:Fin m,∑i:Fin l,coronaBoundaryCLM (d i) (b i t)=H t):
    let X:=fun s:Fin n=>∑i:Fin l,∑u:Fin m,coronaBoundaryCLM (U i s u) (b i u)
    ∀t:Fin m,∑s:Fin n,coronaBoundaryCLM (P t s) (X s)=H t:=by
  classical
  dsimp only
  let X:=fun s:Fin n=>∑i:Fin l,∑u:Fin m,coronaBoundaryCLM (U i s u) (b i u)
  intro t
  change (∑s:Fin n,coronaBoundaryCLM (P t s) (X s))=H t
  apply Lp.ext
  have hX:∀s:Fin n,X s=ᵐ[coronaHaar] fun z=>
      ∑i:Fin l,∑u:Fin m,(U i s u).val z*b i u z:=by
    intro s
    have hA:∀ᵐz∂coronaHaar,∀i:Fin l,
      (∑u:Fin m,coronaBoundaryCLM (U i s u) (b i u):CoronaL2) z=
        ∑u:Fin m,(U i s u).val z*b i u z:=by
      apply ae_all_iff.2
      intro i
      have hSub:=ae_all_iff.2 (fun u:Fin m=>coronaBoundaryCLM_ae (U i s u) (b i u))
      filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun u=>coronaBoundaryCLM (U i s u) (b i u)),hSub]
        with z hz hAll
      rw [hz,Finset.sum_apply]
      exact Finset.sum_congr rfl (fun u _=>hAll u)
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i=>∑u:Fin m,coronaBoundaryCLM (U i s u) (b i u)),hA]
      with z hz ha
    change X s z=_
    unfold X
    rw [hz,Finset.sum_apply]
    exact Finset.sum_congr rfl (fun i _=>ha i)
  have hTarget:H t=ᵐ[coronaHaar] fun z=>∑i:Fin l,(d i).val z*b i t z:=by
    rw [←hRow t]
    have hAll:=ae_all_iff.2 (fun i:Fin l=>coronaBoundaryCLM_ae (d i) (b i t))
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i=>coronaBoundaryCLM (d i) (b i t)),hAll]
      with z hz hAll
    rw [hz,Finset.sum_apply]
    exact Finset.sum_congr rfl (fun i _=>hAll i)
  have hAllX:=ae_all_iff.2 hX
  have hAllP:=ae_all_iff.2 (fun s:Fin n=>coronaBoundaryCLM_ae (P t s) (X s))
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun s=>coronaBoundaryCLM (P t s) (X s)),
    hAllP,hAllX,hTarget,hFactor] with z hz hp hx ht hf
  rw [hz,Finset.sum_apply,ht]
  simp_rw [hp,hx,Finset.mul_sum]
  calc
    (∑s:Fin n,∑i:Fin l,∑u:Fin m,(P t s).val z*((U i s u).val z*b i u z))=
        ∑i:Fin l,∑u:Fin m,(∑s:Fin n,(P t s).val z*(U i s u).val z)*b i u z:=by
      simp only [Finset.sum_mul,mul_assoc]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      exact Finset.sum_comm
    _=∑i:Fin l,(d i).val z*b i t z:=by
      apply Finset.sum_congr rfl
      intro i hi
      simp_rw [hf i t]
      rw [Finset.sum_eq_single t]
      · simp
      · intro u hu hne;simp [Ne.symm hne]
      · intro hnot;exact (hnot (Finset.mem_univ t)).elim
end
end R157
