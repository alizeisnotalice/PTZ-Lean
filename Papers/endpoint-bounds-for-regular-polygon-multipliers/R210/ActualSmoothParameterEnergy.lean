import R210.ActualSmoothParameter
namespace R210.Actual
open MeasureTheory Set Filter Complex
open scoped ENNReal Classical SchwartzMap
noncomputable section
set_option maxHeartbeats 1800000

lemma uniform_derivative_energy {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F:E×Plane→ℂ) (hF:ContDiff ℝ (↑(⊤:ℕ∞)) F)
    (P:Set E) (hP:IsCompact P) (K:Set Plane) (hK:IsCompact K)
    (hs:∀ p∈P,∀ x,x∉K→F (p,x)=0) (i:Fin 2) (k l:ℕ) (hl:l≠0):
    ∃ B:ℝ,0≤B ∧ ∀ p (hp:p∈P),(∫ x,‖partialIter i k (parameterSlice F hF p K hK (hs p hp)) x‖^l)≤B:=by
  obtain ⟨C,hC,H⟩:=parameter_derivative_bound F hF P hP K hK hs i k
  let V:ℝ:=(volume K).toReal
  refine ⟨C^l*V,by unfold V;positivity,?_⟩
  intro p hp
  let s:=parameterSlice F hF p K hK (hs p hp)
  let g:=partialIter i k s
  have hSupp:tsupport (⇑s)⊆K:=closure_minimal (fun x hx=>by
    by_contra h;exact hx (hs p hp x h)) hK.isClosed
  have hG:tsupport (⇑g)⊆K:=(partialIter_support s i k).trans hSupp
  have hGint:Integrable (fun x=>‖g x‖^l):=by
    have hh:IntegrableOn (fun x=>‖g x‖^l) K volume:=(g.continuous.norm.pow l).continuousOn.integrableOn_compact hK
    apply (hh.integrable_indicator hK.measurableSet).congr
    filter_upwards with x
    by_cases hx:x∈K
    · simp [hx]
    · rw [indicator_of_notMem hx,Function.notMem_support.mp (fun h=>hx (hG (subset_tsupport _ h))),norm_zero,zero_pow hl]
  have hE:∀ x,‖g x‖^l≤K.indicator (fun _=>C^l) x:=by
    intro x;by_cases hx:x∈K
    · rw [indicator_of_mem hx];exact pow_le_pow_left₀ (norm_nonneg _) (H p hp x) l
    · rw [indicator_of_notMem hx,Function.notMem_support.mp (fun h=>hx (hG (subset_tsupport _ h))),norm_zero,zero_pow hl]
  have hKint:Integrable (K.indicator (fun _=>C^l)):=
    (integrableOn_const (μ:=volume) (s:=K) (C:=C^l) hK.measure_lt_top.ne).integrable_indicator hK.measurableSet
  calc
    _≤∫ x,K.indicator (fun _=>C^l) x:=integral_mono hGint hKint hE
    _=_:=by rw [integral_indicator hK.measurableSet,integral_const,Measure.real,Measure.restrict_apply_univ,smul_eq_mul];unfold V;ring

end
end R210.Actual
