import R411.CapacityRanks
namespace R411.Capacity
open Set Filter Metric
open scoped Classical RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 2400000

/-- Rank-cut threshold, at the midpoint between consecutive sorted labels
unless it is an exterior sentinel. -/
def cutValue {n:ℕ}(f:Fin n→ℝ)(L:ℝ)(k:ℕ):ℝ :=
  if h0:k=0 then -L
  else if hn:k<n then (f ⟨k-1,by omega⟩+f ⟨k,hn⟩)/2 else L

lemma cut_below_rank {n:ℕ}{f:Fin n→ℝ}{L:ℝ}(mono:StrictMono f)
    (bound:∀ i,-L<f i ∧ f i<L)(k:ℕ)(i:Fin n)(h:k ≤ i.val):cutValue f L k<f i:=by
  have I:=i.isLt
  unfold cutValue
  split_ifs with h0 hn
  · exact (bound i).1
  · let m:Fin n:=⟨k-1,by omega⟩;let j:Fin n:=⟨k,hn⟩
    have e₁:f m<f j:=mono (by change k-1<k;omega)
    have e₂:f j≤f i:=mono.monotone h
    change (f m+f j)/2<f i
    linarith
  · omega

lemma cut_above_rank {n:ℕ}{f:Fin n→ℝ}{L:ℝ}(mono:StrictMono f)
    (bound:∀ i,-L<f i ∧ f i<L)(k:ℕ)(i:Fin n)(h:i.val<k):f i<cutValue f L k:=by
  unfold cutValue
  split_ifs with h0 hn
  · omega
  · let m:Fin n:=⟨k-1,by omega⟩;let j:Fin n:=⟨k,hn⟩
    have e₁:f m<f j:=mono (by change k-1<k;omega)
    have e₂:f i≤f m:=mono.monotone (by change i.val≤k-1;omega)
    change f i<(f m+f j)/2
    linarith
  · exact (bound i).2

lemma cutValue_bound {n:ℕ}{f:Fin n→ℝ}{L:ℝ}(Lp:0≤L)
    (bound:∀ i,-L<f i ∧ f i<L)(k:ℕ): -L≤cutValue f L k ∧ cutValue f L k≤L :=by
  unfold cutValue
  split_ifs with h0 hn
  · constructor <;> linarith
  · have X:=bound ⟨k-1,by omega⟩;have Y:=bound ⟨k,hn⟩
    exact ⟨by linarith [X.1,Y.1],by linarith [X.2,Y.2]⟩
  · constructor <;> linarith

theorem cutValue_monotone {n:ℕ}{f:Fin n→ℝ}{L:ℝ}(Lp:0≤L)
    (mono:StrictMono f)(bound:∀ i,-L<f i ∧ f i<L):Monotone (cutValue f L) :=by
  intro k l h
  by_cases hk:k=0
  · rw [hk]
    simpa [cutValue] using (cutValue_bound Lp bound l).1
  by_cases hl:l<n
  · have hkn:k<n:=h.trans_lt hl
    have zl:l≠0:=by omega
    unfold cutValue
    rw [dif_neg hk,dif_pos hkn,dif_neg zl,dif_pos hl]
    have H:f ⟨k-1,by omega⟩≤f ⟨l-1,by omega⟩:=mono.monotone (Nat.sub_le_sub_right h 1)
    have K:f ⟨k,hkn⟩≤f ⟨l,hl⟩:=mono.monotone h
    linarith
  · have lo:l≠0:=by omega
    rw [show cutValue f L l=L by simp [cutValue,lo,hl]]
    exact (cutValue_bound Lp bound k).2

lemma group_cut_bracket {n K:ℕ}{f:Fin n→ℝ}{L:ℝ}(Kp:0<K)(mono:StrictMono f)
    (bound:∀ i,-L<f i ∧ f i<L)(i:Fin n):
    cutValue f L (K*(groupIndex Kp i).val)<f i ∧
      f i<cutValue f L (K*((groupIndex Kp i).val+1)):=
  ⟨cut_below_rank mono bound _ i (groupIndex_lower Kp i),cut_above_rank mono bound _ i (groupIndex_upper Kp i)⟩

lemma group_cut_separated {n K:ℕ}{f:Fin n→ℝ}{L:ℝ}(Lp:0≤L)(mono:StrictMono f)
    (bound:∀ i,-L<f i ∧ f i<L){i j:Fin (groupCount n K)}(lt:i<j):
    cutValue f L (K*(i.val+1))≤cutValue f L (K*j.val):=
  cutValue_monotone Lp mono bound (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt lt))

end
end R411.Capacity
