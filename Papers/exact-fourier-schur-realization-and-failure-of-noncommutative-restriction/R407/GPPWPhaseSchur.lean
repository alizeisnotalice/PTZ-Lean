import R407.GPPWWordOrder
import R407.GPPWSignAllP
import R407.ActualSchattenBoundedSchur
import Mathlib.Data.Prod.Lex
namespace R407
open Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology Matrix.L2OpNorm ContinuousFunctionalCalculus CStarAlgebra ComplexOrder
noncomputable section
open Classical
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 300000
universe u v
variable {I:Type u} [Fintype I]

def gppwKeySchur {J:Type v} [LinearOrder J] (key:I→J) (A:Matrix I I ℂ):Matrix I I ℂ:=
  fun i j=>gppwOrderSign (key i) (key j)*A i j

/-- Total lex order with a finite auxiliary index separates repeated keys.
Subtracting block pinching erases the artificial within-key order. -/
theorem gppwKeySchur_bound {p C:ℝ} (hp:1≤p) (hC:0≤C)
    (h:∀ {K:Type u} [Fintype K] [LinearOrder K] (A:Matrix K K ℂ),
      @finiteSchatten K _ (Classical.decEq K) p (gppwSignSchur A)≤C*(@finiteSchatten K _ (Classical.decEq K) p A))
    {J:Type v} [LinearOrder J] (key:I→J) (A:Matrix I I ℂ):
    finiteSchatten p (gppwKeySchur key A)≤2*C*finiteSchatten p A:=by
  let e:=Fintype.equivFin I
  let f:I→J×ₗ(Fin (Fintype.card I)):=fun i=>toLex (key i,e i)
  have hf:Function.Injective f:=by
    intro i j hij
    exact e.injective (congrArg Prod.snd (toLex.injective hij))
  letI : LinearOrder I:=LinearOrder.lift' f hf
  letI : DecidableEq I:=Classical.decEq I
  have hlt (i j:I):i<j↔key i<key j∨key i=key j∧e i<e j:=by
    change f i<f j↔_
    exact Prod.Lex.toLex_lt_toLex
  have hsame (i j:I) (hij:key i≠key j):gppwOrderSign i j=gppwOrderSign (key i) (key j):=by
    rcases lt_or_gt_of_ne hij with hh|hh
    · rw [gppwOrderSign_lt ((hlt i j).mpr (Or.inl hh)),gppwOrderSign_lt hh]
    · rw [gppwOrderSign_gt ((hlt j i).mpr (Or.inl hh)),gppwOrderSign_gt hh]
  let H:=gppwSignSchur A
  have he:gppwKeySchur key A=H-gppwBlockPinch key H:=by
    ext i j
    simp only [gppwKeySchur,Matrix.sub_apply,gppwBlockPinch,H,gppwSignSchur]
    by_cases hij:key i=key j
    · simp [hij]
    · simp [hij,hsame i j hij]
  rw [he,sub_eq_add_neg]
  have hp0:0<p:=zero_lt_one.trans_le hp
  have htri:=finiteSchatten_triangle H (-gppwBlockPinch key H) hp
  rw [←neg_one_smul ℂ,finiteSchatten_smul _ _ hp0] at htri
  simp only [norm_neg,norm_one,one_mul,neg_one_smul] at htri
  have hpinch:=gppwBlockPinch_contract key H hp
  have hH:finiteSchatten p H≤C*finiteSchatten p A:=h A
  linarith

/-- Unitary diagonal phase multiplication on the left/right. -/
lemma gppwPhaseDiag_unitary (z:I→ℂ) (hz:∀i,‖z i‖=1):
    star (Matrix.diagonal z)*Matrix.diagonal z=1:=by
  rw [Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij:i=j
  · subst j
    simp only [Matrix.diagonal_apply_eq,Matrix.one_apply_eq,Pi.star_apply,Complex.star_def,
      ←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,hz,one_pow,Complex.ofReal_one]
  · simp [Matrix.diagonal_apply,hij,Matrix.one_apply_ne hij]

lemma gppwPhaseDiag_unitary' (z:I→ℂ) (hz:∀i,‖z i‖=1):
    Matrix.diagonal z*star (Matrix.diagonal z)=1:=by
  rw [Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij:i=j
  · subst j
    simp only [Matrix.diagonal_apply_eq,Matrix.one_apply_eq,Pi.star_apply,Complex.star_def]
    rw [mul_comm,←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,hz,one_pow,Complex.ofReal_one]
  · simp [Matrix.diagonal_apply,hij,Matrix.one_apply_ne hij]

def gppwFreePhaseSchur (w:I→FreeRankTwo) (A:Matrix I I ℂ):Matrix I I ℂ:=
  fun i j=>freePhaseSymbol Complex.I (w i*(w j)⁻¹)*A i j

/-- Completely bounded phase at i, uniformly for arbitrary finite label
maps including repeats. The argument uses actual inverse reduced words. -/
theorem gppwFreePhaseSchur_all (p:ℝ) (hp:1<p):
    ∃ C:ℝ,0<C∧∀ {K:Type u} [Fintype K] (w:K→FreeRankTwo) (A:Matrix K K ℂ),
      finiteSchatten p (gppwFreePhaseSchur w A)≤C*finiteSchatten p A:=by
  obtain ⟨D,hD,h⟩:=gppwSignSchur_all.{u} p hp
  refine ⟨4*D^2+1,by positivity,?_⟩
  intro K hK w A
  let word:K→List Letter:=fun i=>(w i)⁻¹.toWord
  let base:K→List ℕ:=fun i=>gppwCodeWord false false (word i)
  let alt:K→List ℕ:=fun i=>gppwCodeWord true false (word i)
  let z:K→ℂ:=fun i=>Complex.I^(FreeGroup.norm (w i))
  let z':K→ℂ:=fun i=>(-1:ℂ)^(word i).length
  let R:Matrix K K ℂ:=fun i j=>(-1:ℂ)^gppwLcp (word i) (word j)*A i j
  let B:=gppwKeySchur base (gppwKeySchur alt A)
  let E:=Matrix.diagonal z'*gppwBlockPinch word A
  have hR:R=B+E:=by
    ext i j
    change (-1:ℂ)^gppwLcp (word i) (word j)*A i j=
      gppwOrderSign (base i) (base j)*(gppwOrderSign (alt i) (alt j)*A i j)+E i j
    have hprod:=gppwCodeWord_sign_product (word i) (word j) false
    have hE:E i j=z' i*(if word i=word j then A i j else 0):=by
      simp [E,gppwBlockPinch,Matrix.diagonal_mul]
    rw [←mul_assoc,hE]
    change gppwOrderSign (base i) (base j)*gppwOrderSign (alt i) (alt j)=_ at hprod
    rw [hprod]
    by_cases hij:word i=word j
    · have hL:gppwLcp (word i) (word j)=(word i).length:=by rw [←hij,gppwLcp_self]
      rw [if_pos hij,hL,if_pos hij]
      simp [z']
    · simp [hij]
  have hB:finiteSchatten p B≤4*D^2*finiteSchatten p A:=by
    have h1:=gppwKeySchur_bound hp.le hD.le h alt A
    have h2:=gppwKeySchur_bound hp.le hD.le h base (gppwKeySchur alt A)
    exact h2.trans (by nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity:0≤2*D)])
  have hE:finiteSchatten p E≤finiteSchatten p A:=by
    have hz' (i:K):‖z' i‖=1:=by simp [z',norm_pow]
    rw [show E=Matrix.diagonal z'*gppwBlockPinch word A from rfl,
      finiteSchatten_unitary_left _ _ (gppwPhaseDiag_unitary z' hz') (by linarith)]
    exact gppwBlockPinch_contract word A hp.le
  have hphase:gppwFreePhaseSchur w A=Matrix.diagonal z*R*Matrix.diagonal z:=by
    ext i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    change freePhaseSymbol Complex.I (w i*(w j)⁻¹)*A i j=z i*((-1:ℂ)^gppwLcp (word i) (word j)*A i j)*z j
    rw [gppw_i_phase]
    dsimp[z,word]
    ring
  have hz (i:K):‖z i‖=1:=by simp [z,norm_pow,Complex.norm_I]
  rw [hphase,finiteSchatten_unitary_right _ _ (gppwPhaseDiag_unitary' z hz) (by linarith),
    finiteSchatten_unitary_left _ _ (gppwPhaseDiag_unitary z hz) (by linarith),hR]
  exact (finiteSchatten_triangle B E hp.le).trans (by nlinarith)

theorem gppw_actual_SchurCoreCbBounded (p:ℝ) (hp:1<p):
    SchurCoreCbBounded p (freePhaseSymbol Complex.I):=by
  obtain ⟨C,hC,h⟩:=gppwFreePhaseSchur_all.{0} p hp
  refine ⟨C,hC.le,?_⟩
  intro n k i A
  have hh:=h (fun x:Fin n×Fin k=>i x.1) A
  exact hh

theorem gppw_actual_finiteLabelSchurBound (p:ℝ) (hp:1<p):
    ∃ C:ℝ,0<C∧finiteLabelSchurBound (freePhaseSymbol Complex.I) p C:=by
  obtain ⟨C,hC,h⟩:=gppwFreePhaseSchur_all.{0} p hp
  refine ⟨C,hC,?_⟩
  intro F A
  exact h (fun x:F=>x.val) A

theorem gppw_actual_product_finiteLabelSchurBound {Γ:Type} [Group Γ] (p:ℝ) (hp:1<p):
    ∃ C:ℝ,0<C∧finiteLabelSchurBound (fun z:FreeRankTwo×Γ=>freePhaseSymbol Complex.I z.1) p C:=by
  obtain ⟨C,hC,h⟩:=gppwFreePhaseSchur_all.{0} p hp
  refine ⟨C,hC,?_⟩
  intro F A
  exact h (fun x:F=>x.val.1) A

#print axioms gppw_actual_product_finiteLabelSchurBound
#print axioms gppw_actual_SchurCoreCbBounded
#print axioms gppw_actual_finiteLabelSchurBound
end
end R407
