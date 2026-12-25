import Gilbert.FrameScopes
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS.Signs
def pairWord {k : ℕ} (i j : Fin k) (b : Bool) : Word k :=
  ⟨{i,j}, fun t => if t.1=i then true else b⟩

theorem pair_sum {k d : ℕ} (E : Fin k→Space d) {i j:Fin k} (ij : i≠j) (b : Bool) :
    ∑ t,wordCoeff (pairWord i j b) t • E t = E i+bit b • E j := by
  classical
  have pt (t : Fin k) : wordCoeff (pairWord i j b) t • E t =
      (if t=i then E i else 0)+(if t=j then bit b • E j else 0) := by
    by_cases hi : t=i
    · subst t; simp [wordCoeff,pairWord,ij,bit]
    by_cases hj : t=j
    · subst t; simp [wordCoeff,pairWord,hi]
    · simp [wordCoeff,pairWord,hi,hj]
  simp [pt,Finset.sum_add_distrib]

theorem pair_coherent {k d : ℕ} (E : Fin k→Space d) (unit : ∀ i,‖E i‖=1) (μ : ℝ)
    (p : ∀ w:Word k,w.1.card=2 → ‖∑ i,wordCoeff w i • E i‖^2 < 2*(1+μ))
    (i j:Fin k) (ij:i≠j) : |⟪E i,E j⟫|<μ := by
  have hs (b) : (pairWord i j b).1.card=2 := by simp [pairWord,ij]
  have m := p _ (hs false)
  have a := p _ (hs true)
  rw [pair_sum _ ij,show bit false = -1 by rfl,neg_one_smul,←sub_eq_add_neg,norm_sub_sq_real,unit,unit] at m
  rw [pair_sum _ ij,show bit true = 1 by rfl,one_smul,norm_add_sq_real,unit,unit] at a
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem multi_scope_frame {k q M : ℕ} (hq : 0<q) (blocks : Fin M→Finset (Fin k)) (μ:ℝ)
    (μ0:0<μ) (μ1:μ≤1)
    (budget : (4*(k:ℝ)^2)*Real.exp (-(q:ℝ)*μ^2/18)+
      ∑ j,(blocks j).card*Real.exp (-2*(q:ℝ))<1) :
    ∃ E : Fin k→Space q,(∀ i,‖E i‖=1) ∧ (∀ i j,i≠j → |⟪E i,E j⟫|<μ) ∧
    ∀ j,∀ w : Word k,w.1⊆blocks j → w.1.Nonempty →
      ‖∑ i,wordCoeff w i • E i‖^2 < (w.1.card:ℝ)*largeCut (blocks j).card q w.1.card := by
  classical
  let B : Option (Fin M) → Finset (Fin k) := fun o => o.elim Finset.univ blocks
  let sizes : Option (Fin M) → Finset ℕ := fun o => o.elim {2} (fun j => Finset.Icc 1 (blocks j).card)
  let U : Option (Fin M) → ℕ → ℝ := fun o s => o.elim (1+μ) (fun j => largeCut (blocks j).card q s)
  have ad (o:Option (Fin M)) (_ : o∈(Finset.univ:Finset _)) (s:ℕ) (hs:s∈sizes o) : 0<s ∧ 1≤U o s := by
    cases o with
    | none =>
      change s∈({2}:Finset ℕ) at hs; simp only [Finset.mem_singleton] at hs; subst s
      exact ⟨by decide,by change 1≤1+μ; linarith⟩
    | some j =>
      change s∈Finset.Icc 1 (blocks j).card at hs
      refine ⟨(Finset.mem_Icc.mp hs).1,?_⟩
      change 1≤8*(1+sizeEntropy (blocks j).card s/q)
      linarith [div_nonneg (entropy_nonneg hs) (Nat.cast_nonneg q : (0:ℝ)≤q)]
  let rate (u : ℝ) := Real.exp (-(q:ℝ)*(u-1-Real.log u)/2)
  have pair : (((k.choose 2:ℝ)*2^2)*rate (1+μ)) ≤ (4*(k:ℝ)^2)*Real.exp (-(q:ℝ)*μ^2/18) := by
    have hK : (k.choose 2:ℝ) ≤ (k:ℝ)^2 := by exact_mod_cast Nat.choose_le_pow k 2
    apply mul_le_mul (by linarith only [hK]) _ (Real.exp_pos _).le (by positivity)
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left (small_chi μ0.le μ1) (Nat.cast_nonneg q : (0:ℝ)≤q)
    linarith
  have hb : (∑ j,∑ s∈sizes j, (((B j).card.choose s:ℝ)*2^s)*rate (U j s))<1 := by
    rw [Fintype.sum_option]
    apply lt_of_le_of_lt _ budget
    apply add_le_add
    · simpa [sizes,B,U] using pair
    · apply Finset.sum_le_sum; intro j _
      change (∑ s∈Finset.Icc 1 (blocks j).card, _ * rate (largeCut (blocks j).card q s)) ≤ _
      simpa [B,rate] using Finset.sum_le_sum (largeCut_budget (blocks j).card q hq)
  obtain ⟨E,unit,h⟩ := scope_frame k q hq Finset.univ B sizes U ad hb
  refine ⟨E,unit,pair_coherent E unit μ (fun w hw => ?_),fun j w sub ne => ?_⟩
  · have h2 : w.1.card∈sizes none := by change _∈({2}:Finset ℕ); simp [hw]
    have hp := h none (Finset.mem_univ _) w (Finset.subset_univ _) h2
    simpa [U,hw] using hp
  · exact h (some j) (Finset.mem_univ _) w sub (Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr ne,Finset.card_le_card sub⟩)
end GS.Signs
