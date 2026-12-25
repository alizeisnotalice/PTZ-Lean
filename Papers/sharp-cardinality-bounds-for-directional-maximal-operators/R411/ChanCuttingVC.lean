import R411.ActualDirectional
import Mathlib.Combinatorics.SetFamily.Shatter
namespace R411
open Set Filter Metric
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 1800000

def chanSignPattern {n : ℕ} {H : Type} [Fintype H] (a : H→DVec n) (x : DVec n) : Finset H :=
  Finset.univ.filter (fun h=>0 < inner ℝ (a h) x)

def chanSignFamily {n : ℕ} {H : Type} [Fintype H] (a : H→DVec n) : Finset (Finset H) :=
  Finset.univ.filter (fun s=>∃ x : DVec n,chanSignPattern a x=s)

lemma chanSignPattern_mem {n : ℕ} {H : Type} [Fintype H] (a : H→DVec n) (x : DVec n) :
    chanSignPattern a x∈chanSignFamily a := by
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,rfl⟩

/-- Dual halfspace sign patterns have VC dimension at most the actual
ambient linear dimension. The proof uses the linear relation with the
sign chosen by the coefficient; strict/zero signs are not conflated. -/
theorem chanSignFamily_shattered_independent {n : ℕ} {H : Type} [Fintype H]
    (a : H→DVec n) (s : Finset H) (hs : (chanSignFamily a).Shatters s) :
    LinearIndependent ℝ (fun i : s=>a i.val) := by
  rw [Fintype.linearIndependent_iff]
  intro w hw
  have hNonpos (v : s→ℝ) (hv : ∑ i,v i•a i.val=0) (i : s) : v i≤0 := by
    by_contra! h
    let t := s.filter (fun h=>∃ h' : s,h'.val=h ∧ 0<v h')
    have ht : t⊆s := Finset.filter_subset _ _
    obtain ⟨u,hu,he⟩:=hs ht
    obtain ⟨x,hx⟩ := (Finset.mem_filter.mp hu).2
    have hSign (j : s) : j.val∈chanSignPattern a x↔0<v j := by
      rw [hx,← show j.val∈s ∩ u↔j.val∈u by simp [j.property],he]
      simp only [t,Finset.mem_filter,j.property,true_and]
      constructor
      · rintro ⟨z,hz,hq⟩
        exact (Subtype.ext hz : z=j) ▸ hq
      · intro hq
        exact ⟨j,rfl,hq⟩
    have hp (j : s) : 0≤v j*inner ℝ (a j.val) x := by
      by_cases h : 0<v j
      · exact mul_nonneg h.le ((Finset.mem_filter.mp ((hSign j).mpr h)).2.le)
      · have H : ¬0 < inner ℝ (a j.val) x := fun hh=>h ((hSign j).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩))
        exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt h) (le_of_not_gt H)
    have hp' : 0<v i*inner ℝ (a i.val) x := mul_pos h
      (Finset.mem_filter.mp ((hSign i).mpr h)).2
    have hSum : ∑ j,v j*inner ℝ (a j.val) x=0 := by
      have H := congrArg (fun z : DVec n=>inner ℝ z x) hv
      simpa only [sum_inner,real_inner_smul_left,inner_zero_left] using H
    have Hpos := Finset.single_le_sum (f:=fun j : s=>v j*inner ℝ (a j.val) x)
      (fun j _=>hp j) (Finset.mem_univ i)
    rw [hSum] at Hpos
    exact (not_lt_of_ge Hpos) hp'
  have hNeg : (∑ i,(-w i)•a i.val)=0 := by simp only [neg_smul,Finset.sum_neg_distrib,hw,neg_zero]
  intro i
  linarith [hNonpos w hw i,hNonpos (fun i=>-w i) hNeg i]

theorem chanSignFamily_vcDim {n : ℕ} {H : Type} [Fintype H] (a : H→DVec n) :
    (chanSignFamily a).vcDim≤n := by
  apply Finset.sup_le
  intro s hs
  have h := chanSignFamily_shattered_independent a s (Finset.mem_shatterer.mp hs)
  have H := h.fintype_card_le_finrank
  simpa [finrank_euclideanSpace_fin] using H

theorem chanSignFamily_card {n : ℕ} {H : Type} [Fintype H] (a : H→DVec n) :
    (chanSignFamily a).card≤∑ k∈Finset.range (n+1),(Fintype.card H).choose k := by
  have h := Finset.card_le_card_shatterer (chanSignFamily a)
  have H := Finset.card_shatterer_le_sum_vcDim (𝒜:=chanSignFamily a)
  refine h.trans (H.trans (Finset.sum_le_sum_of_subset ?_))
  intro k hk
  have hk' := Finset.mem_Iic.mp hk
  have hh:=chanSignFamily_vcDim a
  exact Finset.mem_range.mpr (by omega)

/-- Strict vertex-sign crossing patterns of k-tuples: every range is
the intersection of the union of positive and the union of negative
patterns. This is the combinatorial shatter growth required for a
weighted simplex-crossing epsilon net. -/
def chanSimplexSignCross {n k : ℕ} {H : Type} [Fintype H]
    (a : H→DVec n) (x : Fin k→DVec n) : Finset H :=
  Finset.univ.filter (fun h=>(∃ j,0 < inner ℝ (a h) (x j)) ∧ (∃ j,inner ℝ (a h) (x j)<0))

def chanSimplexCrossFamily {n k : ℕ} {H : Type} [Fintype H] (a : H→DVec n) :
    Finset (Finset H) := Finset.univ.filter (fun s=>∃ x : Fin k→DVec n,chanSimplexSignCross a x=s)

theorem chanSimplexCrossFamily_card {n k : ℕ} {H : Type} [Fintype H] (a : H→DVec n) :
    (chanSimplexCrossFamily (k:=k) a).card≤
      (∑ j∈Finset.range (n+1),(Fintype.card H).choose j)^(2*k) := by
  let P := chanSignFamily a
  let N := chanSignFamily (fun h=>-a h)
  let T := (Finset.univ : Finset (Fin k→P)) ×ˢ (Finset.univ : Finset (Fin k→N))
  let f (p : (Fin k→P)×(Fin k→N)) : Finset H :=
    (Finset.univ.biUnion (fun j : Fin k=>(p.1 j).val)) ∩
      (Finset.univ.biUnion (fun j : Fin k=>(p.2 j).val))
  have hSub : chanSimplexCrossFamily (k:=k) a⊆T.image f := by
    intro s hs
    obtain ⟨x,rfl⟩ := (Finset.mem_filter.mp hs).2
    let p : Fin k→P := fun j=>⟨chanSignPattern a (x j),chanSignPattern_mem a (x j)⟩
    let m : Fin k→N := fun j=>⟨chanSignPattern (fun h=>-a h) (x j),chanSignPattern_mem _ _⟩
    apply Finset.mem_image.mpr
    refine ⟨(p,m),Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_univ _⟩,?_⟩
    ext h
    simp [f,p,m,chanSignPattern,chanSimplexSignCross,inner_neg_left]
  have hc := (Finset.card_le_card hSub).trans Finset.card_image_le
  have hCard : T.card=P.card^k*N.card^k := by simp [T,Fintype.card_coe]
  rw [hCard] at hc
  have H1 := chanSignFamily_card a
  have H2 := chanSignFamily_card (fun h=>-a h)
  refine hc.trans ?_
  rw [show 2*k=k+k by omega,pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left H1 _) (Nat.pow_le_pow_left H2 _)

end
end R411
