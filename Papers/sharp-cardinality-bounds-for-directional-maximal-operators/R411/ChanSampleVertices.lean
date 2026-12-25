import R411.ChanVertexWeight
namespace R411
open Set Filter Metric
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1700000

/-- Exact marginal count for the coordinates at distinct positions of an
iid finite sample. All untouched coordinates remain freely variable. -/
theorem chanSampleRestriction_sum {H : Type} [Fintype H] {d N : ℕ}
    (g : Fin d ↪ Fin N) (f : (Fin d→H)→ℝ) :
    (∑ x : Fin N→H,f (x ∘ g))=(Fintype.card H:ℝ)^(N-d)*∑ z : Fin d→H,f z := by
  let U := (range g)ᶜ
  let e : Fin d ⊕ U ≃ Fin N :=
    (Equiv.sumCongr (Equiv.ofInjective g g.injective) (Equiv.refl U)).trans
      (Equiv.Set.sumCompl (range g))
  let E : (Fin N→H) ≃ (Fin d→H)×(U→H) :=
    (Equiv.arrowCongr e.symm (Equiv.refl H)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have he (x : Fin N→H) : (E x).1=x ∘ g := by
    funext j
    rfl
  have H := E.sum_comp (fun p : (Fin d→H)×(U→H)=>f p.1)
  simp_rw [he] at H
  rw [H,Fintype.sum_prod_type]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fun]
  have hc : Fintype.card U=N-d := by
    unfold U
    rw [Fintype.card_compl_set,Fintype.card_range,Fintype.card_fin,Fintype.card_fin]
  rw [hc,Nat.cast_pow,← Finset.mul_sum]

def chanVertexIndicator {d : ℕ} {H : Type} (a : H→DVec d) (c : H→ℝ)
    (C : Set (DVec d)) (g : Fin d→H) : ℝ :=
  if ∃ x∈interior C,chanVertexPoint a c g=some x then 1 else 0

/-- Unique d-tuple vertices among the distinct positions of a finite
sample. This counts ordered labelled hyperplane tuples (and is an
upper bound on the unlabelled geometric vertex count). -/
def chanSampleVertexWeight {d N : ℕ} {H : Type} (a : H→DVec d) (c : H→ℝ)
    (C : Set (DVec d)) (x : Fin N→H) : ℝ :=
  ∑ g : Fin d ↪ Fin N,chanVertexIndicator a c C (x ∘ g)

theorem chanSampleVertexWeight_nonneg {d N : ℕ} {H : Type} (a : H→DVec d) (c : H→ℝ)
    (C : Set (DVec d)) (x : Fin N→H) : 0≤chanSampleVertexWeight a c C x :=
  Finset.sum_nonneg (fun g _=>by unfold chanVertexIndicator; split_ifs <;> norm_num)

theorem chanSampleVertexWeight_moment {d N : ℕ} {H : Type} [Fintype H]
    (a : H→DVec d) (c : H→ℝ) (C : Set (DVec d)) :
    (∑ x : Fin N→H,chanSampleVertexWeight a c C x)≤
      (N:ℝ)^d*(Fintype.card H:ℝ)^(N-d)*chanVertexWeight a c C (fun _=>1) := by
  unfold chanSampleVertexWeight
  rw [Finset.sum_comm]
  simp_rw [chanSampleRestriction_sum]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hCard : Fintype.card (Fin d ↪ Fin N)≤N^d := by
    have HH := Fintype.card_le_of_injective (fun g : Fin d ↪ Fin N=>(g : Fin d→Fin N))
      (fun a b h=>Function.Embedding.ext (fun i=>congrFun h i))
    simpa using HH
  have hV : (∑ z : Fin d→H,chanVertexIndicator a c C z)=chanVertexWeight a c C (fun _=>1) := by
    unfold chanVertexIndicator chanVertexWeight
    simp
  rw [hV]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hCard) (mul_nonneg (by positivity) (chanVertexWeight_nonneg _ _ _ _ (fun _=>by norm_num))) |>.trans_eq (by push_cast; ring)

end
end R411
