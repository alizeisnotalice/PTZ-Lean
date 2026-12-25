import Gilbert.JointLowerPair
import Gilbert.SparseFrame
open scoped BigOperators RealInnerProductSpace
noncomputable section
namespace GS.JointLower
open Signs
set_option maxHeartbeats 1700000

def badEdges {k q:ℕ} (A:Fin q→Fin k→Bool) : Finset (Fin k×Fin k) :=
  Finset.univ.filter (fun ij=>ij.1≠ij.2 ∧ (99/100:ℝ) ≤ |⟪column A ij.1,column A ij.2⟫|)

lemma count_badEdges {k q:ℕ} (hq:0<q) :
    (∑ A:Fin q→Fin k→Bool,((badEdges A).card:ℝ)) ≤
      (k:ℝ)^2*(2*((2:ℝ)^k)^q*Real.exp (-(3/5:ℝ)*q)) := by
  classical
  have he (A:Fin q→Fin k→Bool) : ((badEdges A).card:ℝ)=∑ ij:Fin k×Fin k,
    (if ij.1≠ij.2 ∧ (99/100:ℝ) ≤ |⟪column A ij.1,column A ij.2⟫| then (1:ℝ) else 0) := by
      rw [←Finset.sum_filter];simp [badEdges]
  simp_rw [he]
  rw [Finset.sum_comm]
  have hpt (ij:Fin k×Fin k) : (∑ A:Fin q→Fin k→Bool,
    (if ij.1≠ij.2 ∧ (99/100:ℝ) ≤ |⟪column A ij.1,column A ij.2⟫| then (1:ℝ) else 0)) ≤
    2*((2:ℝ)^k)^q*Real.exp (-(3/5:ℝ)*q) := by
      by_cases hn:ij.1≠ij.2
      · simp only [hn,true_and,←Finset.sum_filter]
        simpa [pairBad,hn] using pair_bad_count hq hn
      · simp [hn];positivity
  apply (Finset.sum_le_sum fun ij _=>hpt ij).trans_eq
  simp [nsmul_eq_mul,pow_two,mul_assoc]

/-- Markov bound for the number of close-pair ordered edges; discarding one
first endpoint for every bad edge is enough and avoids an iid-thinning claim. -/
theorem bad_matrix_count {k q l:ℕ} (hq:0<q) (hl:0<l) :
    ((Finset.univ.filter (fun A:Fin q→Fin k→Bool=>l ≤ (badEdges A).card)).card:ℝ) ≤
      (k:ℝ)^2*(2*((2:ℝ)^k)^q*Real.exp (-(3/5:ℝ)*q))/l := by
  classical
  let B := Finset.univ.filter (fun A:Fin q→Fin k→Bool=>l ≤ (badEdges A).card)
  apply (le_div_iff₀ (Nat.cast_pos.mpr hl)).mpr
  change (B.card:ℝ)*l ≤ _
  rw [←nsmul_eq_mul,←Finset.sum_const]
  apply (Finset.sum_le_sum fun A hA=>show (l:ℝ) ≤ (badEdges A).card by exact_mod_cast (Finset.mem_filter.mp hA).2).trans
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) (fun _ _ _=>Nat.cast_nonneg _)).trans (count_badEdges hq)

def kept {k q:ℕ} (A:Fin q→Fin k→Bool) : Finset (Fin k) :=
  Finset.univ \ (badEdges A).image Prod.fst

lemma kept_card {k q:ℕ} (A:Fin q→Fin k→Bool) :
    k-(badEdges A).card ≤ (kept A).card := by
  rw [kept,Finset.card_sdiff (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
  exact Nat.sub_le_sub_left Finset.card_image_le _

lemma kept_good {k q:ℕ} {A:Fin q→Fin k→Bool} {i j:Fin k} (hi:i∈kept A) (hij:i≠j) :
    |⟪column A i,column A j⟫| < (99/100:ℝ) := by
  by_contra! H
  have he : (i,j)∈badEdges A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij,H⟩
  exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_image.mpr ⟨(i,j),he,rfl⟩)

theorem expurgate {k q l:ℕ} (A:Fin q→Fin k→Bool) (hcard:l ≤ (kept A).card) :
    ∃ e:Fin l ↪ Fin k,(∀ i,e i∈kept A) ∧
      ∀ i j,i≠j→|⟪column A (e i),column A (e j)⟫| < (99/100:ℝ) := by
  classical
  let f : Fin l ↪ Fin (kept A).card := Fin.castLEEmb hcard
  let g : Fin (kept A).card ≃ (kept A) := (Finset.equivFin (kept A)).symm
  let e := (f.trans g.toEmbedding).trans (Function.Embedding.subtype _)
  refine ⟨e,fun i=>(g (f i)).2,?_⟩
  intro i j hij
  exact kept_good (g (f i)).2 (fun h=>hij (e.injective h))

end GS.JointLower
