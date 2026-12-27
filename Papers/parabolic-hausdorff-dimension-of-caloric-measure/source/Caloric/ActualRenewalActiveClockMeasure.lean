import Caloric.ActualRenewalNormalizedInput

/-! Actual active older/newest clock product and exact normalized
source energy conversion. This removes the last normalization
factor and dummy-phase concern for applying source Lemma7 after
fixing the discarded prefix. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 1800000

theorem renewalExtendActiveTail_measurePreserving {n m:ℕ}(hm:m≤n):
    MeasurePreserving
      (fun v:RenewalFamily (n-m)×RenewalPhase=>renewalExtendActiveTail hm v.1 v.2)
      ((renewalEnvironment (n-m)).prod renewalClockMeasure) (renewalEnvironment (n+1-m)):=by
  let e:Fin ((n-m)+1)≃Fin (n+1-m):=finCongr (by omega)
  let T:=MeasurableEquiv.piCongrLeft (fun _:Fin (n+1-m)=>RenewalPhase) e
  let S:=renewalSplitClock (Fin.last (n-m))
  let hS:=renewalSplitClock_measurePreserving (Fin.last (n-m))
  have hT:MeasurePreserving T (renewalEnvironment ((n-m)+1)) (renewalEnvironment (n+1-m)):=
    measurePreserving_piCongrLeft (fun _:Fin (n+1-m)=>renewalClockMeasure) e
  have hSwap:MeasurePreserving (Prod.swap:RenewalFamily (n-m)×RenewalPhase→RenewalPhase×RenewalFamily (n-m))
      ((renewalEnvironment (n-m)).prod renewalClockMeasure)
      (renewalClockMeasure.prod (renewalEnvironment (n-m))):=
    ⟨measurable_swap,Measure.prod_swap⟩
  have h:=hT.comp ((MeasurePreserving.symm S hS).comp hSwap)
  have he:(fun v:RenewalFamily (n-m)×RenewalPhase=>renewalExtendActiveTail hm v.1 v.2)=
      T∘S.symm∘Prod.swap:=by
    funext v j
    let k:=e.symm j
    have hk:e k=j:=e.apply_symm_apply j
    have hkj:k.val=j.val:=rfl
    rw [←hk]
    change renewalExtendActiveTail hm v.1 v.2 (e k)=T (S.symm (v.2,v.1)) (e k)
    unfold T
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    change renewalExtendActiveTail hm v.1 v.2 (e k)=renewalInsertClock (Fin.last (n-m)) v.1 v.2 k
    induction k using Fin.lastCases with
    | last =>
        rw [renewalInsertClock_same]
        unfold renewalExtendActiveTail
        have hN:¬(e (Fin.last (n-m))).val<n-m:=by change ¬(n-m<n-m);omega
        rw [dif_neg hN]
    | cast i =>
        rw [←Fin.succAbove_last_apply i,renewalInsertClock_other]
        unfold renewalExtendActiveTail
        have hI:(e i.castSucc).val<n-m:=i.isLt
        rw [Fin.succAbove_last_apply,dif_pos hI]
        congr 1
  rw [he]
  exact h

end Caloric.Actual
