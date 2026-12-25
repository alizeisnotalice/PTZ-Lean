import Gilbert.JointLowerExpurgation
import Gilbert.JointLowerMaskLift
import Gilbert.JointLowerDense
import Gilbert.JointLowerThreshold
open Set Filter
open scoped BigOperators RealInnerProductSpace
noncomputable section
namespace GS.JointLower
open Signs EqualLadder
set_option maxHeartbeats 2200000

def sparseBad {q m:ℕ} (S:Finset ℕ) (u:ℕ→ℝ) : Finset (Fin q→Fin m→Bool) :=
  (S.sigma (fun s=>tests m s)).biUnion (fun z=>
    Finset.univ.filter (fun A=> (z.1:ℝ)*u z.1 ≤ ‖∑ i,wordCoeff z.2 i • column A i‖^2))

def sparseBudget (q m:ℕ) (S:Finset ℕ) (u:ℕ→ℝ) :=
  ∑ s∈S,((m.choose s:ℝ)*2^s)*Real.exp (-(q:ℝ)*(u s-1-Real.log (u s))/2)

lemma sparse_bad_count {q m:ℕ} (hq:0<q) (S:Finset ℕ) (u:ℕ→ℝ)
    (hS:∀ s∈S,0<s ∧ 1 ≤ u s) :
    ((sparseBad (q:=q) (m:=m) S u).card:ℝ) ≤ ((2:ℝ)^m)^q*sparseBudget q m S u := by
  classical
  let T:=S.sigma (fun s=>tests m s)
  let B (z:Σ _ : ℕ,Word m) := Finset.univ.filter (fun A:Fin q→Fin m→Bool=>
    (z.1:ℝ)*u z.1 ≤ ‖∑ i,wordCoeff z.2 i • column A i‖^2)
  have hb (z:Σ _ : ℕ,Word m) (hz:z∈T) :
    ((B z).card:ℝ) ≤ ((2:ℝ)^m)^q*Real.exp (-(q:ℝ)*(u z.1-1-Real.log (u z.1))/2) := by
    have hs := Finset.mem_sigma.mp hz
    have hcard := mem_tests.mp hs.2
    have hq0 : 0<(q:ℝ) := Nat.cast_pos.mpr hq
    have he := coeff_energy z.2
    rw [hcard] at he
    have hpos : 0<∑ i,(wordCoeff z.2 i)^2 := by rw [he];exact_mod_cast (hS _ hs.1).1
    have hB : B z=(Finset.univ.filter (fun A:Fin q→Fin m→Bool=>
      (q:ℝ)*(∑ i,(wordCoeff z.2 i)^2)*u z.1 ≤ ∑ j,(∑ i,bit (A j i)*wordCoeff z.2 i)^2)) := by
      ext A
      simp only [B,Finset.mem_filter,Finset.mem_univ,true_and,norm_combination,he,le_div_iff₀ hq0]
      constructor <;> intro H <;> nlinarith only [H]
    rw [hB]
    exact sign_matrix_chi m q (wordCoeff z.2) (u z.1) (hS _ hs.1).2 hpos
  change ((T.biUnion B).card:ℝ) ≤ _
  have H : ((T.biUnion B).card:ℝ) ≤ ∑ z∈T,((B z).card:ℝ) := by exact_mod_cast Finset.card_biUnion_le
  apply (H.trans (Finset.sum_le_sum hb)).trans_eq
  rw [←Finset.mul_sum]
  congr 1
  unfold sparseBudget T
  rw [Finset.sum_sigma]
  simp only [Finset.sum_const,nsmul_eq_mul,count_tests,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

lemma sparse_good {q m:ℕ} {S:Finset ℕ} {u:ℕ→ℝ} {A:Fin q→Fin m→Bool}
    (hgood:A∉sparseBad S u) (w:Word m) (hw:w.1.card∈S) :
    ‖∑ i,wordCoeff w i • column A i‖^2 < (w.1.card:ℝ)*u w.1.card := by
  by_contra! H
  exact hgood (Finset.mem_biUnion.mpr ⟨⟨w.1.card,w⟩,Finset.mem_sigma.mpr ⟨hw,mem_tests.mpr rfl⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩⟩)

/-- Simultaneous actual sign-matrix existence under a scalar quantitative
budget. Sparse, dense, and expurgation events are all over the SAME finite
sample space. -/
theorem common_good {q m k M:ℕ} (hq:0<q) (hk:k ≤ m) (hM:0<M)
    (S:Finset ℕ) (u:ℕ→ℝ) (hS:∀ s∈S,0<s ∧ 1 ≤ u s)
    (b:Fin (k+1)→ℝ) (B ξ:ℝ) (hb:∀ i,|b i| ≤ B) (hR:0<(q:ℝ)+B) (hξ:0<ξ)
    (budget: sparseBudget q m S u +
       ((2*(M:ℝ)+1)^q*(k+1))*Real.exp (-(m:ℝ)*ξ^2/(2*((q:ℝ)+B)^2)) +
       2*(m:ℝ)^2*Real.exp (-(3/5:ℝ)*q)/(m-k+1:ℕ) < 1) :
    ∃ A:Fin q→Fin m→Bool, A∉sparseBad S u ∧ A∉empiricalBad (M:=M) b ξ ∧
       ∃ e:Fin k↪Fin m, ∀ i j,i≠j→|⟪column A (e i),column A (e j)⟫| < (99/100:ℝ) := by
  classical
  let N:=((2:ℝ)^m)^q
  let D := sparseBad (q:=q) (m:=m) S u
  let V := empiricalBad (q:=q) (k:=m) (M:=M) b ξ
  let E := Finset.univ.filter (fun A:Fin q→Fin m→Bool=>m-k+1 ≤ (badEdges A).card)
  have hN:0<N := by dsimp[N];positivity
  have hD : (D.card:ℝ) ≤ N*sparseBudget q m S u := sparse_bad_count hq S u hS
  have hV := empirical_bad_count (q:=q) (k:=m) hM b B ξ hb hR hξ
  have hV' : (V.card:ℝ) ≤ N*(((2*(M:ℝ)+1)^q*(k+1))*Real.exp (-(m:ℝ)*ξ^2/(2*((q:ℝ)+B)^2))) := by
    apply hV.trans_eq
    dsimp[N]
    rw [←pow_mul,show q*m=m*q by exact Nat.mul_comm _ _,pow_mul]
    push_cast;ring
  have hE := bad_matrix_count (k:=m) (q:=q) (l:=m-k+1) hq (by omega)
  have hE' : (E.card:ℝ) ≤ N*(2*(m:ℝ)^2*Real.exp (-(3/5:ℝ)*q)/(m-k+1:ℕ)) := by
    apply hE.trans_eq;dsimp[N];ring
  have hU : (((D∪V)∪E).card:ℝ) ≤ D.card+V.card+E.card := by
    exact_mod_cast (Finset.card_union_le (D∪V) E).trans (Nat.add_le_add_right (Finset.card_union_le D V) _)
  have hsum:=add_le_add (add_le_add hD hV') hE'
  have hstrict : (((D∪V)∪E).card:ℝ)<N := by
    apply (hU.trans hsum).trans_lt
    rw [←mul_add,←mul_add]
    simpa using mul_lt_mul_of_pos_left budget hN
  have ht : ((Finset.univ:Finset (Fin q→Fin m→Bool)).card:ℝ)=N := by simp [N]
  have hne : ((D∪V)∪E)≠Finset.univ := by intro he; rw [he,ht] at hstrict;exact lt_irrefl _ hstrict
  have hex : ∃ A, A∉(D∪V)∪E := by
    by_contra! H
    exact hne (Finset.eq_univ_of_forall H)
  obtain ⟨A,hA⟩ := hex
  have hDgood : A∉D := fun h=>hA (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl h))))
  have hVgood : A∉V := fun h=>hA (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr h))))
  have hEgood : A∉E := fun h=>hA (Finset.mem_union.mpr (Or.inr h))
  have hec : (badEdges A).card < m-k+1 := by by_contra! H;exact hEgood (Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩)
  have hkeep := kept_card A
  have hkk : k ≤ (kept A).card := by omega
  obtain ⟨e,he,hcoh⟩ := expurgate A hkk
  exact ⟨A,hDgood,hVgood,e,hcoh⟩

end GS.JointLower

namespace GS.JointLower
open Signs EqualLadder
/-- Purely finite receiver. Every probabilistic premise is an explicit
scalar budget, discharged by the separate asymptotic parameter theorem. -/
theorem finite_joint_lower {q k m M:ℕ} (hq:0<q) (hk:0<k) (hkm:k ≤ m) (hM:0<M)
    {p:ℝ} (hp:1/2<p) (hp':p<1)
    (S:Finset ℕ) (hS:∀ s∈S,0<s ∧ 1 ≤ lambda (2*(k:ℝ)) p s)
    (b:ℕ→ℝ) (B ξ:ℝ) (hb:∀ i ≤ k,|b i| ≤ B) (hR:0<(q:ℝ)+B) (hξ:0<ξ)
    (budget: sparseBudget q m S (fun s=>lambda (2*(k:ℝ)) p s) +
       ((2*(M:ℝ)+1)^q*(k+1))*Real.exp (-(m:ℝ)*ξ^2/(2*((q:ℝ)+B)^2)) +
       2*(m:ℝ)^2*Real.exp (-(3/5:ℝ)*q)/(m-k+1:ℕ) < 1)
    (criteria:∀ s:ℕ,2 ≤ s → s ≤ k →
      1+(99/100:ℝ)*((s:ℝ)-1) ≤ lambda (2*(k:ℝ)) p s ∨ s∈S ∨
      (∃ t:ℝ,0<t ∧ 0 ≤ b s ∧ 0 ≤ lambda (2*(k:ℝ)) p s ∧
        (s:ℝ)*b s+2*(m:ℝ)*(Real.exp (t^2/2-t*b s)/(Real.exp 1*t)+ξ+2*(q:ℝ)/M) ≤ Real.sqrt ((q:ℝ)*(s:ℝ)*lambda (2*(k:ℝ)) p s))) :
    2*k∈equalMassCounts (q+1) p := by
  classical
  let u (s:ℕ) := lambda (2*(k:ℝ)) p s
  let bf (i:Fin (k+1)) := b i
  obtain ⟨A,hD,hV,e,hcoh⟩ := common_good hq hkm hM S u hS bf B ξ (fun i=>hb i (by omega)) hR hξ budget
  let E (i:Fin k) := column A (e i)
  have unit (i:Fin k) : ‖E i‖=1 := column_unit hq A _
  have coh (i j:Fin k) (hij:i≠j) : |⟪E i,E j⟫| ≤ (99/100:ℝ) := (hcoh i j hij).le
  apply realized_lambda hk E unit hp hp' (by norm_num) (by norm_num) coh
  intro w hw
  let s:=w.1.card
  let Z:=∑ i,wordCoeff w i • E i
  change ‖Z‖^2 ≤ (s:ℝ)*u s
  have hs1 : 0<s := Finset.card_pos.mpr hw
  have hsk : s ≤ k := by dsimp[s];simpa using Finset.card_le_univ w.1
  by_cases hs:s=1
  · have hn : 1<2*(k:ℝ) := by
      have h:(1:ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have H := word_norm_le_card E unit w
    change ‖Z‖ ≤ (s:ℝ) at H
    rw [hs,Nat.cast_one] at H
    rw [hs,Nat.cast_one]
    dsimp only [u]
    rw [Nat.cast_one,lambda_one hn hp',mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) H 2 |>.trans_eq (one_pow _)
  have hs2 : 2 ≤ s := by omega
  rcases criteria s hs2 hsk with hc|hc|⟨t,ht,hbpos,hupos,hdense⟩
  · have H := small_word_bound E unit (μ:=99/100) (by norm_num) coh w
    change ‖Z‖^2 ≤ (s:ℝ)+(99/100:ℝ)*(s:ℝ)*((s:ℝ)-1) at H
    apply H.trans
    have h := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α:=ℝ) s)
    dsimp only [u];nlinarith only [h]
  · have H := sparse_good hD (liftWord e w) (by rwa [lift_card])
    rw [lift_sum,lift_card] at H
    exact H.le
  · let a:Fin (k+1) := ⟨s,by omega⟩
    have H := dense_word_bound hq hM bf hξ.le hV (liftWord e w) a hbpos ht
    rw [lift_sum,lift_card] at H
    change Real.sqrt q*‖Z‖ ≤ (s:ℝ)*b s+2*(m:ℝ)*(Real.exp (t^2/2-t*b s)/(Real.exp 1*t)+ξ+2*(q:ℝ)/M) at H
    have H' := H.trans hdense
    have h := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) H' 2
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg q),Real.sq_sqrt (by positivity : 0 ≤ (q:ℝ)*(s:ℝ)*lambda (2*(k:ℝ)) p s)] at h
    apply (mul_le_mul_left (Nat.cast_pos.mpr hq : 0<(q:ℝ))).mp
    simpa only [mul_assoc,u] using h

end GS.JointLower
