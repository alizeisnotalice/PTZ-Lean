import Gilbert.JointLowerReceiver
open scoped BigOperators RealInnerProductSpace
noncomputable section
namespace GS.JointLower
open Signs EqualLadder
set_option maxHeartbeats 1500000

def liftWord {k l:ℕ} (e:Fin k↪Fin l) (w:Word k) : Word l :=
  ⟨w.1.map e,fun j=>w.2 ⟨Classical.choose (Finset.mem_map.mp j.2),(Classical.choose_spec (Finset.mem_map.mp j.2)).1⟩⟩

lemma lift_card {k l:ℕ} (e:Fin k↪Fin l) (w:Word k) :
    (liftWord e w).1.card=w.1.card := Finset.card_map _

lemma lift_coeff {k l:ℕ} (e:Fin k↪Fin l) (w:Word k) (i:Fin k) :
    wordCoeff (liftWord e w) (e i)=wordCoeff w i := by
  classical
  by_cases hi:i∈w.1
  · have h:e i∈(liftWord e w).1 := Finset.mem_map.mpr ⟨i,hi,rfl⟩
    rw [wordCoeff,dif_pos h,wordCoeff,dif_pos hi]
    have he : (⟨Classical.choose (Finset.mem_map.mp h),(Classical.choose_spec (Finset.mem_map.mp h)).1⟩ : w.1)=⟨i,hi⟩ := by
      apply Subtype.ext
      exact e.injective (Classical.choose_spec (Finset.mem_map.mp h)).2
    exact congrArg (fun j=>bit (w.2 j)) he
  · have h:e i∉(liftWord e w).1 := by
      intro hh
      obtain ⟨j,hj,he⟩:=Finset.mem_map.mp hh
      exact hi (e.injective he ▸ hj)
    simp [wordCoeff,h,hi]

lemma lift_sum {k l q:ℕ} (e:Fin k↪Fin l) (w:Word k) (E:Fin l→Space q) :
    (∑ i,wordCoeff (liftWord e w) i • E i)=∑ i,wordCoeff w i • E (e i) := by
  classical
  have h : Finset.univ.map e ⊆ (Finset.univ:Finset (Fin l)) := Finset.subset_univ _
  rw [←Finset.sum_subset h (f:=fun i=>wordCoeff (liftWord e w) i • E i)]
  · rw [Finset.sum_map];simp_rw [lift_coeff]
  · intro i hi hne
    have hh:i∉(liftWord e w).1 := by
      intro hh
      obtain ⟨j,hj,hij⟩ := Finset.mem_map.mp hh
      exact hne (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,hij⟩)
    simp [wordCoeff,hh]

lemma small_word_bound {k q:ℕ} (E:Fin k→Space q) (unit:∀ i,‖E i‖=1)
    {μ:ℝ} (hμ:0 ≤ μ) (coh:∀ i j,i≠j→|⟪E i,E j⟫| ≤ μ) (w:Word k) :
    ‖∑ i,wordCoeff w i • E i‖^2 ≤ (w.1.card:ℝ)+μ*(w.1.card:ℝ)*((w.1.card:ℝ)-1) := by
  classical
  let Z (i:Fin k) := wordCoeff w i • E i
  have eq : ∑ i,Z i=∑ i∈w.1,Z i := by
    symm;apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi;simp [Z,wordCoeff,hi]
  change ‖∑ i,Z i‖^2 ≤ _
  rw [eq]
  apply gram_upper w.1 Z μ
  · intro i hi;dsimp[Z];rw [norm_smul,unit,mul_one,wordCoeff,dif_pos hi]
    cases w.2 ⟨i,hi⟩ <;> norm_num [bit]
  · intro i hi j hj hij
    change inner ℝ (wordCoeff w i • E i) (wordCoeff w j • E j) ≤ μ
    rw [real_inner_smul_left,real_inner_smul_right,wordCoeff,dif_pos hi,wordCoeff,dif_pos hj]
    obtain ⟨h1,h2⟩ := abs_le.mp (coh i j hij)
    cases w.2 ⟨i,hi⟩ <;> cases w.2 ⟨j,hj⟩ <;> simp only [bit,if_pos rfl,if_true,if_neg Bool.false_ne_true,mul_one,one_mul,mul_neg,neg_mul,neg_neg] <;> linarith

end GS.JointLower
