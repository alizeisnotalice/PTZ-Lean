import R339.CSWZDifferenceTransfer
namespace R339.CSWZ
open Finset
open scoped BigOperators Classical Pointwise
noncomputable section
set_option maxHeartbeats 5000000

/-- Actual recursively selected popular difference classes. At
every step, all retained differences have uniformly many actual
representations in the preceding set and belong to the symmetry
set of A. The loss c is constrained only by explicit bin counts. -/
theorem regular_symmetry_chain {G:Type*}[AddCommGroup G](A B:Finset G)(hA:A.Nonempty)(hB:B.Nonempty)
    (n:ℕ)(τ:ℕ → ℝ){τmin M c:ℝ}(hτmin:0<τmin)(hτ:∀i,0<τ i)
    (hτlo:∀i ≤ n+1,τmin ≤ τ i)(hStep:∀i,1 ≤ i → τ (i+1) ≤ (τ i)^2/2)
    (hAcap:(A.card:ℝ) ≤ τmin*M)(hBcap:(B.card:ℝ) ≤ M)
    (hc:0<c)(hcBound:∀X:Finset G,(X.card:ℝ) ≤ M → c ≤ τmin/(2*((Nat.log 2 (X.card^2)+1:ℕ):ℝ)))
    (hE:2*τ 1*(A.card:ℝ)*(B.card:ℝ)^2 ≤ Finset.addEnergy A B):
    ∃S:ℕ → Finset G,S 0=B∧
      (∀i ≤ n+1,(S i).Nonempty∧((S i).card:ℝ) ≤ M)∧
      (∀i,1 ≤ i → i ≤ n+1 → S i ⊆ symmetrySet A (τ i))∧
      ∀i ≤ n,∀x∈S (i+1),c*((S i).card:ℝ)^2 ≤ ((S (i+1)).card:ℝ)*(diffRep (S i) x).card:=by
  have hApos:0<(A.card:ℝ):=by exact_mod_cast hA.card_pos
  have hM:0<M:=pos_of_mul_pos_right (hApos.trans_le hAcap) hτmin.le
  have hMbound:∀i ≤ n+1,∀X:Finset G,X ⊆ symmetrySet A (τ i) → (X.card:ℝ) ≤ M:=by
    intro i hi X hX
    have H:((X.card:ℝ))*τ i ≤ (A.card:ℝ):=(mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hX) (hτ i).le).trans (symmetry_card_bound A hA (hτ i))
    exact le_of_mul_le_mul_right (H.trans (hAcap.trans (mul_le_mul_of_nonneg_right (hτlo i hi) hM.le |>.trans_eq (by ring)))) (hτ i)
  have hStart:τ 1*(B.card:ℝ)^2 ≤ (((B×ˢB).filter fun p=>p.1-p.2∈symmetrySet A (τ 1)).card:ℝ):=by
    have H:=energy_popular_pairs A B hA (show 0<2*τ 1 by exact mul_pos (by norm_num) (hτ 1)) hE
    simpa [show 2*τ 1/2=τ 1 by ring] using H
  have hInd:∀j ≤ n,∃S:ℕ → Finset G,S 0=B∧
      (∀i ≤ j+1,(S i).Nonempty∧((S i).card:ℝ) ≤ M)∧
      (∀i,1 ≤ i → i ≤ j+1 → S i ⊆ symmetrySet A (τ i))∧
      ∀i ≤ j,∀x∈S (i+1),c*((S i).card:ℝ)^2 ≤ ((S (i+1)).card:ℝ)*(diffRep (S i) x).card:=by
    intro j
    induction j with
    |zero=>
      intro hj
      obtain ⟨X,hXD,hXN,hXlow,hXRep⟩:=regular_difference_class B (symmetrySet A (τ 1)) hB (hτ 1) hStart
      let S:=fun i:ℕ=>if i=0 then B else X
      have hXcap:(X.card:ℝ) ≤ M:=hMbound 1 (by omega) X hXD
      have hc':c ≤ τ 1/(2*((Nat.log 2 (B.card^2)+1:ℕ):ℝ)):=(hcBound B hBcap).trans (div_le_div_of_nonneg_right (hτlo 1 (by omega)) (by positivity))
      refine ⟨S,by simp [S],?_,?_,?_⟩
      · intro i hi
        by_cases h:i=0
        · simpa [h,S] using And.intro hB hBcap
        · simpa [S,h] using And.intro hXN hXcap
      · intro i hi hj'
        have he:i=1:=by omega
        simpa [he,S] using hXD
      · intro i hi x hx
        have he:i=0:=by omega
        have hx':x∈X:=by simpa [S,he] using hx
        simpa [S,he] using (mul_le_mul_of_nonneg_right hc' (sq_nonneg (B.card:ℝ))).trans (hXRep x hx')
    |succ j ih=>
      intro hj
      obtain ⟨S,hS0,hSN,hSS,hSR⟩:=ih (by omega)
      let Q:=S (j+1)
      have hQ:Q.Nonempty:=(hSN (j+1) le_rfl).1
      have hQcap:(Q.card:ℝ) ≤ M:=(hSN (j+1) le_rfl).2
      have hQS:Q ⊆ symmetrySet A (τ (j+1)):=hSS (j+1) (by omega) le_rfl
      have hP:τ (j+2)*(Q.card:ℝ)^2 ≤ (((Q×ˢQ).filter fun p=>p.1-p.2∈symmetrySet A (τ (j+2))).card:ℝ):=by
        have H:=symmetry_popular_differences A Q hA (hτ (j+1)) hQS
        have hB:τ (j+2) ≤ (τ (j+1))^2/2:=hStep (j+1) (by omega)
        have hSub:((Q×ˢQ).filter fun p=>p.1-p.2∈symmetrySet A ((τ (j+1))^2/2)) ⊆ ((Q×ˢQ).filter fun p=>p.1-p.2∈symmetrySet A (τ (j+2))):=by
          intro p hp
          obtain ⟨hpQ,hpS⟩:=Finset.mem_filter.mp hp
          have hP':p.1-p.2∈symmetrySet A (τ (j+2)):=(symm_iff hA (hτ _)).mpr ((mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg _)).trans ((symm_iff hA (by exact div_pos (sq_pos_of_pos (hτ (j+1))) (by norm_num):0<(τ (j+1))^2/2)).mp hpS))
          exact Finset.mem_filter.mpr ⟨hpQ,hP'⟩
        exact ((mul_le_mul_of_nonneg_right hB (sq_nonneg _)).trans H).trans (by exact_mod_cast Finset.card_le_card hSub)
      obtain ⟨X,hXD,hXN,hXlow,hXRep⟩:=regular_difference_class Q (symmetrySet A (τ (j+2))) hQ (hτ _) hP
      have hXcap:(X.card:ℝ) ≤ M:=hMbound (j+2) (by omega) X hXD
      let S':=fun i:ℕ=>if i=j+2 then X else S i
      have hOld:∀i ≤ j+1,S' i=S i:=fun i hi=>if_neg (by omega)
      have hNew:S' (j+2)=X:=if_pos rfl
      have hc':c ≤ τ (j+2)/(2*((Nat.log 2 (Q.card^2)+1:ℕ):ℝ)):=(hcBound Q hQcap).trans (div_le_div_of_nonneg_right (hτlo (j+2) (by omega)) (by positivity))
      refine ⟨S',by rw [hOld 0 (by omega),hS0],?_,?_,?_⟩
      · intro i hi
        by_cases he:i=j+2
        · rw [he,hNew];exact ⟨hXN,hXcap⟩
        · rw [hOld i (by omega)];exact hSN i (by omega)
      · intro i hi hj'
        by_cases he:i=j+2
        · rw [he,hNew];exact hXD
        · rw [hOld i (by omega)];exact hSS i hi (by omega)
      · intro i hi x hx
        by_cases he:i=j+1
        · subst i
          rw [hNew] at hx
          rw [hNew,hOld (j+1) le_rfl]
          exact (mul_le_mul_of_nonneg_right hc' (sq_nonneg _)).trans (hXRep x hx)
        · have h1:i ≤ j:=by omega
          rw [hOld (i+1) (by omega)] at hx
          rw [hOld i (by omega),hOld (i+1) (by omega)]
          exact hSR i h1 x hx
  exact hInd n le_rfl
end
end R339.CSWZ
