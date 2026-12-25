import Gilbert.JointLowerReceiver
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS.JointLower
open EqualLadder Signs
set_option maxHeartbeats 1800000

/-- One dimensional endpoint criterion in the paper's cross-polytope
corollary, with q=d−1. -/
def crossEndpoint (q:ℕ) (p:ℝ):Prop :=
    (q:ℝ)^(2*p-1)-1 ≥ ((q:ℝ)-1)*(2*(q:ℝ))^(2*(p-1))

lemma endpoint_square {q:ℕ}{p:ℝ}(hq:1≤q):
    ((2*(q:ℝ))^(p-1))^2=(2*(q:ℝ))^(2*(p-1)) := by
  rw [←Real.rpow_mul_natCast (by positivity)]
  push_cast;ring_nf

lemma endpoint_budget {q:ℕ}{p s:ℝ}(hq:2≤q)(hp:1/2<p)(hp':p<1)
    (hs:1≤s)(hsq:s≤(q:ℝ))(H:crossEndpoint q p):
    (1-((2*(q:ℝ))^(p-1))^2)*s ≤ fbudget (2*(q:ℝ)) p s := by
  let Q:ℝ:=q
  have Q2:2≤Q:=by dsimp only [Q];exact_mod_cast hq
  let b:=((2*Q)^(p-1))^2
  have Hb: (Q:ℝ)^(2*p-1)-1 ≥ (Q-1)*b:=by unfold crossEndpoint at H;dsimp[b,Q];rwa [endpoint_square (by omega:1≤q)]
  let w:ℝ:=(s-1)/(Q-1)
  have w0:0≤w:=div_nonneg (by linarith) (by linarith)
  have w1:w≤1:=(div_le_one (by linarith)).mpr (by linarith)
  have wQ:w*(Q-1)=s-1:=div_mul_cancel₀ _ (by linarith)
  have hw:1-w+w*Q=s:=by linarith
  have C:ConcaveOn ℝ (Set.Ici 0) (fun x:ℝ=>x^(2*p-1)) :=
    Real.concaveOn_rpow (by linarith) (by linarith)
  have ch:=C.2 (show (1:ℝ)∈Set.Ici 0 by norm_num)
      (show Q∈Set.Ici 0 by change 0≤Q;linarith) (show 0≤1-w by linarith) w0 (show 1-w+w=1 by ring)
  simp only [smul_eq_mul,Real.one_rpow,mul_one] at ch
  rw [hw] at ch
  have E:=mul_le_mul_of_nonneg_left Hb w0
  have T:1+(s-1)*b≤s^(2*p-1):=by
    nlinarith only [ch,E,show w*(Q-1)*b=(s-1)*b by rw [wQ]]
  have E2:=mul_le_mul_of_nonneg_right T (show 0≤s by linarith)
  have P:s^(2*p-1)*s=s^(2*p):=by rw [←Real.rpow_add_one (by linarith:s≠0)];congr 1;ring
  rw [P] at E2
  change (1-b)*s≤s^(2*p)-s^2*b
  nlinarith

lemma orthonormal_word_sq {q:ℕ}(E:Fin q→Space q)(o:Orthonormal ℝ E)(w:Word q):
    ‖∑ i,wordCoeff w i • E i‖^2=(w.1.card:ℝ) := by
  rw [←real_inner_self_eq_norm_sq, o.inner_sum]
  simp only [RCLike.conj_to_real]
  have Q (i:Fin q):wordCoeff w i*wordCoeff w i=(if i∈w.1 then 1 else 0):=by
    by_cases h:i∈w.1
    · simp only [wordCoeff,dif_pos h,if_pos h];cases w.2 ⟨i,h⟩ <;> norm_num [bit]
    · simp [wordCoeff,h]
  simp [Q]

theorem crosspolytope_signed_test_iff {q:ℕ}(hq:2≤q)(E:Fin q→Space q)(o:Orthonormal ℝ E)
    {p:ℝ}(hp:1/2<p)(hp':p<1):
    (∀ w:Word q,w.1.Nonempty→‖∑ i,wordCoeff w i • E i‖^2 ≤
        (w.1.card:ℝ)*lambda (2*(q:ℝ)) p w.1.card) ↔ crossEndpoint q p := by
  let N:=2*(q:ℝ)
  let b:=N^(p-1)
  have Q2: (2:ℝ)≤q:=by exact_mod_cast hq
  have N1:1<N:=by dsimp[N];linarith
  have b0:0<b:=Real.rpow_pos_of_pos (by linarith) _
  have b1:b<1:=Real.rpow_lt_one_of_one_lt_of_neg N1 (by linarith)
  have B:0<1-b^2:=by nlinarith [mul_pos (sub_pos.mpr b1) (show 0<1+b by linarith)]
  constructor
  · intro H
    let w:Word q:=⟨Finset.univ,fun _=>true⟩
    have wn:w.1.Nonempty:=Finset.card_pos.mp (by simp [w];omega)
    have F:=H w wn
    rw [orthonormal_word_sq E o] at F
    change (Finset.univ.card:ℝ)≤_ at F
    simp only [w,Finset.card_univ,Fintype.card_fin] at F
    change (q:ℝ)≤(q:ℝ)*lambda N p q at F
    have C:=mul_le_mul_of_nonneg_left F B.le
    rw [show b=N^(p-1) from rfl,lambda_identity N1 hp' (by linarith)] at C
    unfold fbudget at C
    have P:(q:ℝ)^(2*p)=(q:ℝ)^(2*p-1)*(q:ℝ) :=by
      rw [←Real.rpow_add_one (by positivity:(q:ℝ)≠0)];congr 1;ring
    rw [P] at C
    have K:(q:ℝ)*(1+((q:ℝ)-1)*b^2)≤(q:ℝ)*(q:ℝ)^(2*p-1):=by
      rw [←show b=N^(p-1) from rfl] at C;nlinarith
    have K' := le_of_mul_le_mul_left K (show 0<(q:ℝ) by linarith)
    unfold crossEndpoint
    rw [←endpoint_square (by omega:1≤q)]
    change (q:ℝ)^(2*p-1)-1≥((q:ℝ)-1)*b^2
    linarith
  · intro H w hw
    rw [orthonormal_word_sq E o]
    have hs:(1:ℝ)≤w.1.card:=by exact_mod_cast (Finset.one_le_card.mpr hw)
    have ht:(w.1.card:ℝ)≤q:=by exact_mod_cast (by simpa using Finset.card_le_univ w.1)
    have K:=endpoint_budget hq hp hp' hs ht H
    change (1-b^2)*(w.1.card:ℝ)≤fbudget N p w.1.card at K
    rw [←lambda_identity N1 hp' (by linarith:0<(w.1.card:ℝ))] at K
    exact le_of_mul_le_mul_left K B

theorem crosspolytope_optimal_star {q:ℕ}(hq:3≤q)(E:Fin q→Space q)(o:Orthonormal ℝ E)
    {p:ℝ}(hp:1/2<p)(hp':p<1)(H:crossEndpoint q p):
    2*q∈equalMassCounts (q+1) p := by
  have unit:∀ i,‖E i‖=1:=o.norm_eq_one
  apply realized_lambda (by omega) E unit hp hp' (μ:=0) le_rfl zero_lt_one
  · intro i j ne;rw [o.2 ne,abs_zero]
  · exact (crosspolytope_signed_test_iff (by omega) E o hp hp').2 H

end GS.JointLower
