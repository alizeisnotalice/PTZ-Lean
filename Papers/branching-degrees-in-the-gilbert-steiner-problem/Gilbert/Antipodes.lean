import Gilbert.Latitude
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS.EqualLadder
open Signs
def anti {k q:ℕ} (E:Fin k→Space q) (j:Fin k×Bool) : Space q := bit j.2 • E j.1
def mask {k : ℕ} (I:Finset (Fin k×Bool)) : Word k :=
  ⟨Finset.univ.filter (fun i => ((i,true)∈I ∧ (i,false)∉I) ∨ ((i,false)∈I ∧ (i,true)∉I)),
    fun i => decide ((i.1,true)∈I)⟩

theorem mask_mem {k : ℕ} (I:Finset (Fin k×Bool)) (i:Fin k) :
    i∈(mask I).1 ↔ ((i,true)∈I ∧ (i,false)∉I) ∨ ((i,false)∈I ∧ (i,true)∉I) := by
  simp [mask]

theorem mask_card {k:ℕ} (I:Finset (Fin k×Bool)) :
    (mask I).1.card ≤ min I.card Iᶜ.card := by
  classical
  apply le_min
  · apply Finset.card_le_card_of_injOn (fun i : Fin k => (i,decide ((i,true)∈I)))
    · intro i hi; rcases (mask_mem I i).mp hi with ⟨ht,hf⟩|⟨hf,ht⟩ <;> simpa [ht,hf]
    · intro i hi j hj e; exact congrArg Prod.fst e
  · apply Finset.card_le_card_of_injOn (fun i : Fin k => (i,!decide ((i,true)∈I)))
    · intro i hi; rcases (mask_mem I i).mp hi with ⟨ht,hf⟩|⟨hf,ht⟩ <;> simpa [ht,hf]
    · intro i hi j hj e; exact congrArg Prod.fst e

theorem mask_sum {k q:ℕ} (I:Finset (Fin k×Bool)) (E:Fin k→Space q) :
    ∑ j∈I,anti E j = ∑ i,wordCoeff (mask I) i • E i := by
  classical
  have eq : (∑ j∈I,anti E j)=(∑ j,if j∈I then anti E j else 0) := by simp
  rw [eq,Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro i _
  rw [Fintype.sum_bool]
  by_cases ht : (i,true)∈I <;> by_cases hf : (i,false)∈I <;> simp [anti,wordCoeff,mask,ht,hf,bit]

theorem anti_sum_all {k q:ℕ} (E:Fin k→Space q) : ∑ j,anti E j=0 := by
  rw [Fintype.sum_prod_type]; apply Finset.sum_eq_zero; intro i _
  simp [Fintype.sum_bool,anti,bit]

theorem anti_norm {k q:ℕ} (E:Fin k→Space q) (unit:∀ i,‖E i‖=1) (j:Fin k×Bool) : ‖anti E j‖=1 := by
  rcases j with ⟨i,b⟩; cases b <;> simp [anti,bit,unit]

theorem anti_cross {k q:ℕ} (E:Fin k→Space q) (unit:∀ i,‖E i‖=1) {μ:ℝ} (μ0:0≤μ)
    (coh:∀ i j,i≠j → |⟪E i,E j⟫|≤μ) {a b:Fin k×Bool} (ab:a≠b) :
    ⟪anti E a,anti E b⟫≤μ := by
  rcases a with ⟨i,s⟩; rcases b with ⟨j,t⟩
  change ⟪bit s • E i,bit t • E j⟫ ≤ μ
  rw [real_inner_smul_left,real_inner_smul_right]
  have bf : bit false= -1 := rfl
  have bt : bit true=1 := rfl
  by_cases eq : i=j
  · subst j
    rw [real_inner_self_eq_norm_sq,unit,one_pow]
    cases s <;> cases t <;> first | exact False.elim (ab rfl) | simp only [bf,bt]; linarith
  · obtain ⟨lb,ub⟩ := abs_le.mp (coh _ _ eq)
    cases s <;> cases t <;> simp only [bf,bt] <;> linarith

theorem anti_injective {k q:ℕ} (E:Fin k→Space q) (unit:∀ i,‖E i‖=1) {μ:ℝ} (μ0:0≤μ)
    (μ1:μ<1) (coh:∀ i j,i≠j → |⟪E i,E j⟫|≤μ) : Function.Injective (anti E) := by
  intro a b e
  by_contra different
  have h := anti_cross E unit μ0 coh different
  rw [e,real_inner_self_eq_norm_sq,anti_norm E unit,one_pow] at h
  linarith
end GS.EqualLadder
