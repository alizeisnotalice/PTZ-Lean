import R407.GPPWTriangular
import R407.GPPWInterpolate
namespace R407
open Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology Matrix.L2OpNorm ContinuousFunctionalCalculus CStarAlgebra ComplexOrder
noncomputable section
open Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000

/-- Explicit dyadic constants. No dimension dependence. -/
def gppwDyadicC : ℕ→ℝ
  | 0=>1
  | n+1=>4*gppwDyadicC n+2

lemma gppwDyadicC_pos (n:ℕ):0<gppwDyadicC n:=by
  induction n with
  | zero=>norm_num [gppwDyadicC]
  | succ n ih=>simp [gppwDyadicC];linarith

theorem gppwSignSchur_dyadic {I : Type*} [Fintype I] [LinearOrder I] (n:ℕ) (A:Matrix I I ℂ):
    @finiteSchatten I _ (Classical.decEq I) ((2:ℝ)^(n+1)) (gppwSignSchur A)≤gppwDyadicC n*(@finiteSchatten I _ (Classical.decEq I) ((2:ℝ)^(n+1)) A):=by
  letI : DecidableEq I := Classical.decEq I
  induction n generalizing A with
  | zero=>simpa [gppwDyadicC] using gppwSignSchur_two A
  | succ n ih=>
    rw [show (2:ℝ)^(n+1+1)=2*2^(n+1) by rw [pow_succ,mul_comm]]
    exact gppwSignSchur_double (one_le_pow₀ (by norm_num:1≤(2:ℝ))) (gppwDyadicC_pos n).le ih A

/-- Matrix trace pairing moves a real-valued Schur multiplier to the
other factor without altering the symbol. -/
lemma gppwSignSchur_trace {I:Type*} [Fintype I] [LinearOrder I] (A B:Matrix I I ℂ):
    Matrix.trace (star B*gppwSignSchur A)=Matrix.trace (star (gppwSignSchur B)*A):=by
  unfold Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply,Matrix.star_apply,gppwSignSchur]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [StarMul.star_mul,gppwOrderSign_star]
  ring

universe u

theorem gppwSignSchur_ge_two (p:ℝ) (hp:2≤p):
    ∃ C:ℝ,0<C∧∀ {I:Type u} [Fintype I] [LinearOrder I] (A:Matrix I I ℂ),
      @finiteSchatten I _ (Classical.decEq I) p (gppwSignSchur A)≤C * (@finiteSchatten I _ (Classical.decEq I) p A):=by
  by_cases h:p=2
  · subst p
    exact ⟨1,zero_lt_one,fun A=>by simpa using gppwSignSchur_two A⟩
  have hp':2<p:=lt_of_le_of_ne hp (Ne.symm h)
  obtain ⟨n,hn⟩:=exists_nat_gt p
  have hpow (k:ℕ):(k:ℝ)+2≤(2:ℝ)^(k+1):=by
    induction k with
    | zero=>norm_num
    | succ k ih=>rw [pow_succ];push_cast;nlinarith [Nat.cast_nonneg (α:=ℝ) k]
  let p1:ℝ:=2^(n+1)
  have hp1:p<p1:=hn.trans_le (by have h:=hpow n;dsimp[p1];linarith)
  have hp12:2<p1:=hp'.trans hp1
  let q:=p.conjExponent
  let q0:ℝ:=2
  let q1:=p1.conjExponent
  have hpq:p.HolderConjugate q:=Real.HolderConjugate.conjExponent (by linarith)
  have hpq0:(2:ℝ).HolderConjugate q0:=by dsimp[q0];norm_num [Real.holderConjugate_iff_eq_conjExponent,Real.conjExponent]
  have hpq1:p1.HolderConjugate q1:=Real.HolderConjugate.conjExponent (by linarith)
  let θ:ℝ:=(1/2-1/p)/(1/2-1/p1)
  have hden:0<(1/2:ℝ)-1/p1:=sub_pos.mpr (one_div_lt_one_div_of_lt (by norm_num) hp12)
  have hθ:0≤θ∧θ≤1:=by
    constructor
    · exact div_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) hp)) hden.le
    · dsimp[θ];apply (div_le_one hden).2
      linarith [one_div_le_one_div_of_le (by linarith:0<p) hp1.le]
  have hrel:1/p=(1-θ)/2+θ/p1:=by
    have ht:=div_mul_cancel₀ ((1/2:ℝ)-1/p) hden.ne'
    change θ*(1/2-1/p1)=1/2-1/p at ht
    calc
      _=1/2-θ*(1/2-1/p1):=by rw [ht];ring
      _=_:=by ring
  let C:=gppwDyadicC n+1
  have hC:0<C:=by dsimp[C];linarith [gppwDyadicC_pos n]
  refine ⟨2*C,by positivity,?_⟩
  intro I hI hOrd A
  letI : DecidableEq I := Classical.decEq I
  let T:Matrix I I ℂ→ₗ[ℂ]Matrix I I ℂ:=
    { toFun:=gppwSignSchur
      map_add':=gppwSignSchur_add
      map_smul':=by intro c B;ext i j;simp [gppwSignSchur,Matrix.smul_apply,smul_eq_mul];ring }
  have hT0 (B:Matrix I I ℂ):finiteSchatten 2 (T B)≤C*finiteSchatten 2 B:=
    (gppwSignSchur_two B).trans (le_mul_of_one_le_left (finiteSchatten_nonneg _ _) (by dsimp[C];linarith [gppwDyadicC_pos n]))
  have hT1 (B:Matrix I I ℂ):finiteSchatten p1 (T B)≤C*finiteSchatten p1 B:=
    (gppwSignSchur_dyadic n B).trans (mul_le_mul_of_nonneg_right (by dsimp[C];linarith) (finiteSchatten_nonneg _ _))
  exact gppw_interpolate hpq hpq0 hpq1 hθ hrel hC T hT0 hT1 A

theorem gppwSignSchur_all (p:ℝ) (hp:1<p):
    ∃ C:ℝ,0<C∧∀ {I:Type u} [Fintype I] [LinearOrder I] (A:Matrix I I ℂ),
      @finiteSchatten I _ (Classical.decEq I) p (gppwSignSchur A)≤C * (@finiteSchatten I _ (Classical.decEq I) p A):=by
  by_cases hp2:2≤p
  · exact gppwSignSchur_ge_two p hp2
  · let q:=p.conjExponent
    have hpq:p.HolderConjugate q:=Real.HolderConjugate.conjExponent hp
    have hq:2≤q:=by
      change 2≤p/(p-1)
      apply (le_div_iff₀ (by linarith:0<p-1)).2
      linarith
    obtain ⟨C,hC,h⟩:=gppwSignSchur_ge_two q hq
    refine ⟨2*C,by positivity,?_⟩
    intro I hI hOrd A
    letI : DecidableEq I := Classical.decEq I
    obtain ⟨B,hB,hpair⟩:=gppw_norming_matrix (gppwSignSchur A) hpq
    rw [←hpair,gppwSignSchur_trace]
    have htrace:=gppw_trace_pair_bound (gppwSignSchur B) A hpq.symm
    have hh:finiteSchatten q (gppwSignSchur B)≤C:=(h B).trans
      (by simpa using mul_le_mul_of_nonneg_left hB hC.le)
    exact (Complex.re_le_norm _).trans (htrace.trans
      (by nlinarith [mul_le_mul_of_nonneg_right hh (finiteSchatten_nonneg p A)]))

#print axioms gppwSignSchur_all
end
end R407
