import R411.ChanNetVertex
namespace R411
open Set Filter Metric
open scoped Classical BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000

/-- Integer copies retain multiplicities exactly. A tuple of copies is
equivalent to a base tuple and an independent choice of each copy label. -/
def chanCopyTupleEquiv {d : ℕ} {H : Type} (m : H→ℕ) :
    (Fin d→Σ h : H,Fin (m h)) ≃ (Σ g : Fin d→H, ∀ j : Fin d,Fin (m (g j))) where
  toFun f := ⟨fun j=>(f j).1,fun j=>(f j).2⟩
  invFun g j := ⟨g.1 j,g.2 j⟩
  left_inv f := by funext j;change ⟨(f j).1,(f j).2⟩=f j;cases f j;rfl
  right_inv := by rintro ⟨g,h⟩;rfl

theorem chanVertexWeight_copies {d : ℕ} {H : Type} [Fintype H]
    (a:H→DVec d) (c:H→ℝ) (C:Set (DVec d)) (m:H→ℕ) :
    chanVertexWeight (a ∘ (Sigma.fst : (Σ h:H,Fin (m h))→H)) (c ∘ Sigma.fst) C (fun _=>1) =
      chanVertexWeight a c C (fun h=>m h) := by
  classical
  unfold chanVertexWeight
  simp only [Finset.prod_const_one]
  let F : (Fin d→H)→ℝ := fun g=>if ∃ x∈interior C,chanVertexPoint a c g=some x then 1 else 0
  let E := chanCopyTupleEquiv (d:=d) m
  have Hs := E.sum_comp (fun p : Σ g : Fin d→H,∀ j : Fin d,Fin (m (g j)) => F p.1)
  change (∑ f:Fin d→Σ h:H,Fin (m h),F (fun j=>(f j).1))=_ at Hs
  have hf (g:Fin d→Σ h:H,Fin (m h)) :
      chanVertexPoint (a ∘ (Sigma.fst : (Σ h:H,Fin (m h))→H)) (c ∘ Sigma.fst) g =
        chanVertexPoint a c (fun j=>(g j).1) := rfl
  simp_rw [hf]
  change (∑ f:Fin d→Σ h:H,Fin (m h),F (fun j=>(f j).1))=_
  rw [Hs,Fintype.sum_sigma]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_pi,Fintype.card_fin,Nat.cast_prod]
  apply Finset.sum_congr rfl
  intro g hg
  unfold F
  split_ifs <;> ring

lemma chanVertexWeight_mono {d : ℕ} {H : Type} [Fintype H]
    (a:H→DVec d) (c:H→ℝ) (C:Set (DVec d)) (w w':H→ℝ)
    (hw:∀ h,0≤w h) (hle:∀ h,w h≤w' h) :
    chanVertexWeight a c C w≤chanVertexWeight a c C w' := by
  unfold chanVertexWeight
  apply Finset.sum_le_sum
  intro g hg
  split_ifs
  · exact Finset.prod_le_prod (fun j _=>hw _) (fun j _=>hle _)
  · exact le_rfl

theorem chanVertexWeight_scale {d : ℕ} {H : Type} [Fintype H]
    (a:H→DVec d) (c:H→ℝ) (C:Set (DVec d)) (w:H→ℝ) (T:ℝ) :
    chanVertexWeight a c C (fun h=>T*w h)= T^d*chanVertexWeight a c C w := by
  unfold chanVertexWeight
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g hg
  split_ifs
  · rw [Finset.prod_mul_distrib]
    simp
  · ring

lemma chanCopy_crossCount {d k:ℕ} {H:Type} [Fintype H]
    (a:H→DVec d) (z:Fin k→DVec d) (m:H→ℕ) :
    (chanSimplexSignCross (a ∘ (Sigma.fst : (Σ h:H,Fin (m h))→H)) z).card =
      ∑ h∈chanSimplexSignCross a z,m h := by
  classical
  unfold chanSimplexSignCross
  rw [Finset.card_filter]
  change (∑ g:Σ h:H,Fin (m h),ite ((∃ i,0 < inner ℝ (a g.1) (z i)) ∧ (∃ j,inner ℝ (a g.1) (z j)<0)) 1 0)=_
  rw [Fintype.sum_sigma]
  dsimp only
  simp_rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro h hh
  split_ifs <;> simp_all [chanSimplexSignCross]

end
end R411
