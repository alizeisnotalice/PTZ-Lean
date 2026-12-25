import R466.ActualOneKernel
import Mathlib.MeasureTheory.Integral.Pi
namespace R466
open Set Metric MeasureTheory Filter
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

theorem measurable_pi_prod {ι X:Type*} [Fintype ι] [MeasurableSpace X]
    (u:ι→X→ℝ≥0∞) (hu:∀ i,Measurable (u i)):
    Measurable (fun x:ι→X=>∏ i,u i (x i)) :=
  Finset.measurable_prod _ (fun i _=>(hu i).comp (measurable_pi_apply i))

theorem lintegral_fin_prod {X:Type*} [MeasurableSpace X] (μ:Measure X) [SigmaFinite μ]
    {d:ℕ} (u:Fin d→X→ℝ≥0∞) (hu:∀ i,Measurable (u i)):
    (∫⁻ x:Fin d→X,∏ i,u i (x i) ∂Measure.pi (fun _=>μ))=∏ i,∫⁻ t,u i t ∂μ := by
  induction d with
  | zero => simp [Measure.pi_empty_univ]
  | succ n ih =>
    calc
      _=(∫⁻ x:X×(Fin n→X),u 0 x.1*(∏ i:Fin n,u i.succ (x.2 i)) ∂μ.prod (Measure.pi (fun _=>μ))) := by
        let e:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>X) 0
        have H:=((measurePreserving_piFinSuccAbove (fun _:Fin (n+1)=>μ) 0).symm).lintegral_comp_emb
          e.symm.measurableEmbedding (fun x:Fin (n+1)→X=>∏ i,u i (x i))
        rw [←H]
        simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
          Fin.prod_univ_succ,Fin.insertNth_zero,Equiv.coe_fn_mk,Fin.cons_succ,
          Fin.zero_succAbove,cast_eq,Fin.cons_zero]
      _=(∫⁻ t,u 0 t ∂μ)*(∫⁻ x:Fin n→X,∏ i,u i.succ (x i) ∂Measure.pi (fun _=>μ)) :=
        lintegral_prod_mul (hu _).aemeasurable (measurable_pi_prod _ (fun i:Fin n=>hu i.succ)).aemeasurable
      _=_:=by rw [ih _ (fun i=>hu i.succ),Fin.prod_univ_succ]

theorem product_integral_bound {X:Type*} [MeasurableSpace X] (μ:Measure X) [SigmaFinite μ]
    {d:ℕ} (u:Fin d→X→ℝ≥0∞) (hu:∀ i,Measurable (u i)) (a:Fin d→ℝ≥0∞) (C:ℝ≥0∞)
    (hMass:∀ i,(∫⁻ x,u i x ∂μ)≤C*a i):
    (∫⁻ x:Fin d→X,∏ i,u i (x i) ∂Measure.pi (fun _=>μ))≤C^d*(∏ i,a i) := by
  rw [lintegral_fin_prod μ u hu]
  calc
    _≤∏ i,C*a i:=Finset.prod_le_prod' (fun i _=>hMass i)
    _=_:=by rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

/-- Genuine product kernel complement tail, by coordinate union and Tonelli. -/
theorem product_integral_tail {X:Type*} [MeasurableSpace X] (μ:Measure X) [SigmaFinite μ]
    {d:ℕ} (u:Fin d→X→ℝ≥0∞) (hu:∀ i,Measurable (u i)) (R:Fin d→Set X)
    (hR:∀ i,MeasurableSet (R i)) (a:Fin d→ℝ≥0∞) (C δ:ℝ≥0∞)
    (hMass:∀ i,(∫⁻ x,u i x ∂μ)≤C*a i)
    (hTail:∀ i,(∫⁻ x in (R i)ᶜ,u i x ∂μ)≤δ*a i):
    (∫⁻ x:Fin d→X in (univ.pi R)ᶜ,∏ i,u i (x i) ∂Measure.pi (fun _=>μ))≤
      (d:ℝ≥0∞)*δ*C^(d-1)*(∏ i,a i) := by
  classical
  let v:Fin d→Fin d→X→ℝ≥0∞:=fun j i=>if i=j then (R i)ᶜ.indicator (u i) else u i
  have hv:∀ j i,Measurable (v j i):=by
    intro j i
    by_cases h:i=j
    · subst i
      simp only [v,if_true]
      exact (hu j).indicator (hR j).compl
    · simp [v,h,hu]
  let muPi:=Measure.pi (fun _:Fin d=>μ)
  have hpoint:∀ x:Fin d→X,((univ.pi R)ᶜ.indicator (fun x=>∏ i,u i (x i))) x≤
      ∑ j,∏ i,v j i (x i) := by
    intro x
    by_cases hx:x∈univ.pi R
    · simp [indicator_of_notMem (not_mem_compl_iff.mpr hx)]
    · have he:∃ j,x j∉R j:=by simpa [Set.mem_pi] using hx
      obtain ⟨j,hj⟩:=he
      rw [indicator_of_mem hx]
      have H: ∏ i,v j i (x i)=∏ i,u i (x i):=by
        apply Finset.prod_congr rfl
        intro i _
        by_cases h:i=j
        · subst i
          simp [v,indicator_of_mem (show x j∈(R j)ᶜ from hj)]
        · simp [v,h]
      rw [←H]
      exact Finset.single_le_sum (f:=fun j:Fin d=>∏ i,v j i (x i)) (fun i _=>zero_le _) (Finset.mem_univ j)
  rw [←lintegral_indicator (MeasurableSet.pi (Set.to_countable univ) (fun i _=>hR i)).compl]
  calc
    _≤∫⁻ x:Fin d→X,∑ j,∏ i,v j i (x i) ∂muPi:=lintegral_mono hpoint
    _=∑ j,∫⁻ x:Fin d→X,∏ i,v j i (x i) ∂muPi:=lintegral_finset_sum _ (fun j _=>measurable_pi_prod _ (hv j))
    _≤∑ j:Fin d,δ*C^(d-1)*(∏ i,a i):=by
      apply Finset.sum_le_sum
      intro j _
      rw [lintegral_fin_prod μ _ (hv j)]
      calc
        _≤∏ i, (if i=j then δ else C)*a i:=by
          apply Finset.prod_le_prod'
          intro i _
          by_cases h:i=j
          · subst i
            simpa [v,lintegral_indicator (hR j).compl] using hTail j
          · simpa [v,h] using hMass i
        _=_:=by
          rw [Finset.prod_mul_distrib]
          congr 1
          rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ j),show (if j=j then δ else C)=δ by simp]
          rw [show (∏ i∈Finset.univ.erase j,(if i=j then δ else C))=C^(d-1) by
            calc
              _=∏ i∈Finset.univ.erase j,C:=Finset.prod_congr rfl (fun i hi=>if_neg (Finset.mem_erase.mp hi).1)
              _=_:=by simp [Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ j)]]
          ac_rfl
    _=_:=by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ac_rfl
end
end R466
