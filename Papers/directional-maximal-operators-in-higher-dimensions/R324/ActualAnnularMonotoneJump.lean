import R324.ActualMonotoneJumpReindex
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 2100000

theorem actual_LlogL_annularTail_jump_L2_monotone {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(hFin:orliczModular circleProb K 1<⊤)(S:Finset ℤ)
    {N:ℕ}(l:Time N→ℤ)(hl:Monotone l)
    {f:Plane→ℂ}(hf:FourierFunctionClass f){J lam:ℝ}(hJ:0<J)(hlam:0<lam)
    (hBudget:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (J^2)):
    ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (fun i:Time N=>annularTail K S (l i) f x) lam:ℝ≥0∞))≤
      ENNReal.ofReal (48*(angularTotalJumpBudget K J)^2):=by
  let M:ℕ:=(l (Fin.last N)-l 0).toNat
  have hM:(M:ℤ)=l (Fin.last N)-l 0:=Int.toNat_of_nonneg (sub_nonneg.mpr (hl (Fin.zero_le _)))
  let L:Time M→ℤ:=fun i=>l 0+(i.1:ℤ)
  have hL:StrictMono L:=by intro i j hij;change l 0+(i.1:ℤ)<l 0+(j.1:ℤ);exact add_lt_add_left (by exact_mod_cast hij) _
  have h1:∀i:Time N,0≤l i-l 0:=fun i=>sub_nonneg.mpr (hl (Fin.zero_le _))
  have h2:∀i:Time N,l i-l 0≤M:=fun i=>by rw [hM];exact sub_le_sub_right (hl (Fin.le_last _)) _
  let e:Time N→Time M:=fun i=>⟨(l i-l 0).toNat,by have h:=h2 i;omega⟩
  have he:Monotone e:=by
    intro i j hij
    exact Int.toNat_le_toNat (sub_le_sub_right (hl hij) _)
  have hEq:∀i,L (e i)=l i:=by
    intro i
    change l 0+((l i-l 0).toNat:ℤ)=l i
    rw [Int.toNat_of_nonneg (h1 i)]
    ring
  have h:=actual_LlogL_annularTail_jump_L2 hmK hK hZero hFin S L hL hf hJ hlam hBudget
  apply le_trans _ h
  apply mul_le_mul_left'
  apply lintegral_mono
  intro x
  have hh:=finiteJumpCount_monotone_subsequence (fun i=>annularTail K S (L i) f x) e he hlam
  simp_rw [hEq] at hh
  change (finiteJumpCount (fun i=>annularTail K S (l i) f x) lam:ℝ≥0∞)≤(finiteJumpCount (fun i=>annularTail K S (L i) f x) lam:ℝ≥0∞)
  exact_mod_cast hh
end
end R324
