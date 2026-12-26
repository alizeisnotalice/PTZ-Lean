import R324.ActualHeatLongJumpL2
import R324.ActualJumpOrderTransfer
namespace R324
open MeasureTheory ProbabilityTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {N:ℕ}

def reversedHalfTimes (t:Time N→ℝ≥0)(k:ℕ):ℝ≥0:=
  if h:k < N+1 then t ⟨k,h⟩/2 else 0
lemma reversedHalfTimes_antitone {t:Time N→ℝ≥0}(ht:Antitone t):Antitone (reversedHalfTimes t):=by
  intro i j hij
  unfold reversedHalfTimes
  by_cases hi:i < N+1
  · by_cases hj:j < N+1
    · rw [dif_pos hj,dif_pos hi]
      have hT:t ⟨j,hj⟩≤t ⟨i,hi⟩:=ht (show (⟨i,hi⟩:Time N)≤⟨j,hj⟩ from hij)
      exact_mod_cast (div_le_div_of_nonneg_right (show (t ⟨j,hj⟩:ℝ)≤t ⟨i,hi⟩ from hT) (by norm_num:0≤(2:ℝ)))
    · rw [dif_neg hj,dif_pos hi]
      exact bot_le
  · have hj:¬j < N+1:=by omega
    simp [hi,hj]
lemma reversedHalfTimes_end (t:Time N→ℝ≥0):reversedHalfTimes t (N+1)=0:=by
  unfold reversedHalfTimes
  rw [dif_neg (by omega)]
lemma reversedHalfTimes_twice (t:Time N→ℝ≥0)(i:Time N):
    reversedHalfTimes t i.val+reversedHalfTimes t i.val=t i:=by
  unfold reversedHalfTimes
  rw [dif_pos i.isLt]
  have he:(⟨i.val,i.isLt⟩:Time N)=i:=Fin.ext rfl
  rw [he]
  apply NNReal.coe_injective
  push_cast
  ring

/-- Uniform heat jump over any finite antitone sample list, with all
positive and arbitrary irregularly spaced variances included. -/
theorem actual_heatReal_antitone_sequence_jump_L2 (t:Time N→ℝ≥0)(ht:Antitone t)
    {f:Plane→ℝ}(hmf:Measurable f)(hf:Integrable f){M lam J:ℝ}(hM:∀x,|f x|≤M)
    (hlam:0<lam)(hJ:0<J)(hBudget:(∫⁻x,ENNReal.ofReal ((f x)^2))≤ENNReal.ofReal ((J/2)^2)):
    ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (fun i:Time N=>heatReal (t i) f x) lam:ℝ≥0∞))≤
      ENNReal.ofReal (48*J^2):=by
  let s:=reversedHalfTimes t
  have hs:=reversedHalfTimes_antitone ht
  have hh:=actual_heatReal_long_jump_L2 (n:=N) s hs (reversedHalfTimes_end t) hmf hf hM (lam:=lam/4) (by positivity) hJ hBudget
  rw [show 4*(lam/4)=lam by ring] at hh
  refine (mul_le_mul_left' (lintegral_mono fun x=>?_) (ENNReal.ofReal (lam^2))).trans hh
  have hE:∀i:Time N,heatReal (t i) f x=heatReal (s (Fin.castSucc i).val+s (Fin.castSucc i).val) f x:=by
    intro i
    unfold s
    change heatReal (t i) f x=heatReal (reversedHalfTimes t i.val+reversedHalfTimes t i.val) f x
    rw [reversedHalfTimes_twice]
  simp_rw [hE]
  exact_mod_cast finiteJumpCount_subsequence (fun i:Time (N+1)=>heatReal (s i.val+s i.val) f x)
    Fin.castSucc (fun i j hij=>hij) lam

theorem actual_heatReal_monotone_sequence_jump_L2 (t:Time N→ℝ≥0)(ht:Monotone t)
    {f:Plane→ℝ}(hmf:Measurable f)(hf:Integrable f){M lam J:ℝ}(hM:∀x,|f x|≤M)
    (hlam:0<lam)(hJ:0<J)(hBudget:(∫⁻x,ENNReal.ofReal ((f x)^2))≤ENNReal.ofReal ((J/2)^2)):
    ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (fun i:Time N=>heatReal (t i) f x) lam:ℝ≥0∞))≤
      ENNReal.ofReal (48*J^2):=by
  have hA:Antitone (fun i:Time N=>t i.rev):=fun i j hij=>ht (Fin.rev_le_rev.mpr hij)
  have hh:=actual_heatReal_antitone_sequence_jump_L2 (fun i:Time N=>t i.rev) hA hmf hf hM hlam hJ hBudget
  have he:∀x:Plane,finiteJumpCount (fun i:Time N=>heatReal (t i.rev) f x) lam=
    finiteJumpCount (fun i:Time N=>heatReal (t i) f x) lam:=fun x=>finiteJumpCount_reverse_eq (fun i:Time N=>heatReal (t i) f x) lam
  simp_rw [he] at hh
  exact hh
end
end R324
