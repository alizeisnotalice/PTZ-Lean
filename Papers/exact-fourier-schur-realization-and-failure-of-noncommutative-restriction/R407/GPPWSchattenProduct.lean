import R407.ActualGeneralCompression
import R407.ActualSchattenNorm
namespace R407
open Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology Matrix.L2OpNorm ContinuousFunctionalCalculus CStarAlgebra ComplexOrder
noncomputable section
open Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000
variable {I:Type*} [Fintype I]
local instance : DecidableEq (I⊕I) := Classical.decEq _
local instance gppwMatrixCStarAll {J:Type*} [Fintype J] : CStarAlgebra (Matrix J J ℂ) where

lemma gppw_schatten_hermitian (A:Matrix I I ℂ) (hA:A.IsHermitian) {p:ℝ} (hp:0<p):
    finiteSchatten p A=hermitianPNorm p A hA:=by
  have h1:=finiteSchatten_pow_trace A hp
  rw [show star A=A from hA,←pow_two] at h1
  have hpow (t:ℝ):(t^2)^(p/2)=|t|^p:=by
    rw [←sq_abs,←Real.rpow_natCast,←Real.rpow_mul (abs_nonneg _)]
    congr 1
    norm_num
    ring
  have hC:cfc (fun t:ℝ=>|t|^p) A=cfc (fun t:ℝ=>t^(p/2)) (A^2):=by
    simp_rw [←hpow]
    exact cfc_comp_pow (fun t:ℝ=>t^(p/2)) 2 A (Real.continuous_rpow_const (by linarith)).continuousOn hA
  rw [←hC,←hermitianPNorm_pow_trace A hA hp] at h1
  exact (Real.rpow_left_inj (finiteSchatten_nonneg p A) (by unfold hermitianPNorm finiteRealPNorm;positivity) hp.ne').mp h1

lemma gppw_schatten_square (A:Matrix I I ℂ) {p:ℝ} (hp:0<p):
    finiteSchatten p (star A*A)=(finiteSchatten (2*p) A)^2:=by
  let hB: (star A*A).IsHermitian:=(Matrix.posSemidef_conjTranspose_mul_self A).1
  rw [gppw_schatten_hermitian _ hB hp]
  unfold hermitianPNorm finiteRealPNorm finiteSchatten
  have hnon (i:I):0≤hB.eigenvalues i:=(Matrix.posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg i
  simp_rw [abs_of_nonneg (hnon _),show 2*p/2=p by ring]
  let v:ℝ:=∑ i:I,(hB.eigenvalues i)^p
  have hv:0≤v:=Finset.sum_nonneg fun i _=>Real.rpow_nonneg (hnon i) _
  change v^(1/p)=(v^(1/(2*p)))^2
  rw [←Real.rpow_natCast,←Real.rpow_mul hv]
  congr 1
  push_cast
  field_simp

lemma gppw_schatten_reverse_square (A:Matrix I I ℂ) {p:ℝ} (hp:0<p):
    finiteSchatten p (A*star A)=(finiteSchatten (2*p) A)^2:=by
  have h:=gppw_schatten_square (star A) hp
  simpa only [star_star,finiteSchatten_star_eq A (by positivity:0<2*p)] using h

lemma gppw_schatten_block_pow (A B:Matrix I I ℂ) {p:ℝ} (hp:0<p):
    (finiteSchatten p (Matrix.fromBlocks A 0 0 B))^p=
      (finiteSchatten p A)^p+(finiteSchatten p B)^p:=by
  rw [finiteSchatten_pow_trace (I:=I⊕I) _ hp,finiteSchatten_pow_trace A hp,finiteSchatten_pow_trace B hp]
  have h1:star (Matrix.fromBlocks A 0 0 B)*Matrix.fromBlocks A 0 0 B=
      Matrix.fromBlocks (star A*A) 0 0 (star B*B):=by
    rw [Matrix.star_eq_conjTranspose,Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply]
    simp [←Matrix.star_eq_conjTranspose]
  rw [h1,pairBlock_cfc _ _ (IsSelfAdjoint.star_mul_self A) (IsSelfAdjoint.star_mul_self B) _ (Real.continuous_rpow_const (by positivity)),
    trace_pairBlock,Complex.add_re]

lemma gppw_schatten_block_zero (A:Matrix I I ℂ) {p:ℝ} (hp:0<p):
    finiteSchatten p (Matrix.fromBlocks A 0 0 (0:Matrix I I ℂ))=finiteSchatten p A:=by
  apply (Real.rpow_left_inj (finiteSchatten_nonneg p _) (finiteSchatten_nonneg p _) hp.ne').mp
  rw [gppw_schatten_block_pow _ _ hp,finiteSchatten_zero hp,Real.zero_rpow hp.ne',add_zero]

lemma gppw_dilation_schatten (A:Matrix I I ℂ) {p:ℝ} (hp:0<p):
    finiteSchatten p (hermitianDilation A)=(2:ℝ)^(1/p)*finiteSchatten p A:=by
  rw [gppw_schatten_hermitian (I:=I⊕I) _ (hermitianDilation_self A) hp,hermitianDilation_norm A hp]

lemma gppw_dilation_norm_ge (A:Matrix I I ℂ) {p:ℝ} (hp:0<p):
    finiteSchatten p A≤finiteSchatten p (hermitianDilation A):=by
  rw [gppw_dilation_schatten A hp]
  exact le_mul_of_one_le_left (finiteSchatten_nonneg p A) (Real.one_le_rpow (by norm_num) (by positivity))

def gppwBlockSign (I:Type*) [Fintype I]:Matrix (I⊕I) (I⊕I) ℂ:=Matrix.fromBlocks 1 0 0 (-1)

lemma gppwBlockSign_unitary : star (gppwBlockSign I)*gppwBlockSign I=1:=by
  unfold gppwBlockSign
  rw [Matrix.star_eq_conjTranspose,Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply]
  ext i j
  rcases i with i|i <;> rcases j with j|j <;> simp [Matrix.fromBlocks,Matrix.one_apply]

lemma gppwBlockSign_unitary' : gppwBlockSign I*star (gppwBlockSign I)=1:=by
  have h:star (gppwBlockSign I)=gppwBlockSign I:=by
    unfold gppwBlockSign
    rw [Matrix.star_eq_conjTranspose,Matrix.fromBlocks_conjTranspose]
    simp
  simpa only [h] using (gppwBlockSign_unitary (I:=I))

/-- Off-diagonal pinching on a positive block is contractive, using exact
diagonal unitary conjugation and the established genuine Schatten triangle. -/
lemma gppw_offdiag (A B C:Matrix I I ℂ) {p:ℝ} (hp:1≤p):
    finiteSchatten p (hermitianDilation B)≤finiteSchatten p (Matrix.fromBlocks A B (star B) C):=by
  let Z:=Matrix.fromBlocks A B (star B) C
  let U:=gppwBlockSign I
  have hZ:U*Z*star U=Matrix.fromBlocks A (-B) (-star B) C:=by
    unfold U Z gppwBlockSign
    change Matrix.fromBlocks 1 0 0 (-1)*Matrix.fromBlocks A B Bᴴ C*(Matrix.fromBlocks (1:Matrix I I ℂ) 0 0 (-1))ᴴ=_
    rw [Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply,Matrix.fromBlocks_multiply]
    simp [←Matrix.star_eq_conjTranspose]
  have hOff:hermitianDilation B=(1/2:ℂ)•(Z+(-1:ℂ)•(U*Z*star U)):=by
    rw [hZ]
    unfold Z hermitianDilation
    ext i j
    rcases i with i|i <;> rcases j with j|j <;> simp [Matrix.fromBlocks] <;> ring
  have hp0:0<p:=zero_lt_one.trans_le hp
  rw [hOff,finiteSchatten_smul (I:=I⊕I) _ _ hp0]
  have hn:‖(1/2:ℂ)‖=1/2:=by norm_num [Complex.norm_div]
  rw [hn]
  have htri:=finiteSchatten_triangle (I:=I⊕I) Z ((-1:ℂ)•(U*Z*star U)) hp
  rw [finiteSchatten_smul (I:=I⊕I) _ _ hp0,finiteSchatten_unitary_right (I:=I⊕I) _ _ (by rw [star_star];exact gppwBlockSign_unitary (I:=I)) hp0,
    finiteSchatten_unitary_left (I:=I⊕I) _ _ (gppwBlockSign_unitary (I:=I)) hp0] at htri
  simp at htri
  simp only [neg_one_smul]
  change 1/2*finiteSchatten p (Z+ -(U*Z*star U))≤finiteSchatten p Z
  linarith

lemma gppw_product_sum_sq (A B:Matrix I I ℂ) {p:ℝ} (hp:1≤p):
    finiteSchatten p (A*B)≤(finiteSchatten (2*p) A)^2+(finiteSchatten (2*p) B)^2:=by
  let Z:=Matrix.fromBlocks A 0 (star B) (0:Matrix I I ℂ)
  have hZZ:Z*star Z=Matrix.fromBlocks (A*star A) (A*B) (star (A*B)) (star B*B):=by
    unfold Z
    change Matrix.fromBlocks A 0 Bᴴ 0*(Matrix.fromBlocks A 0 Bᴴ 0)ᴴ=_
    rw [Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply]
    simp [←Matrix.star_eq_conjTranspose,StarMul.star_mul]
  have hZZ':star Z*Z=Matrix.fromBlocks (star A*A+B*star B) 0 0 (0:Matrix I I ℂ):=by
    unfold Z
    change (Matrix.fromBlocks A 0 Bᴴ 0)ᴴ*Matrix.fromBlocks A 0 Bᴴ 0=_
    rw [Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply]
    simp [←Matrix.star_eq_conjTranspose]
  have hp0:0<p:=zero_lt_one.trans_le hp
  calc
    _≤finiteSchatten p (hermitianDilation (A*B)):=gppw_dilation_norm_ge _ hp0
    _≤finiteSchatten p (Z*star Z):=by rw [hZZ];exact gppw_offdiag _ _ _ hp
    _=finiteSchatten p (star Z*Z):=by rw [gppw_schatten_reverse_square (I:=I⊕I) Z hp0,gppw_schatten_square (I:=I⊕I) Z hp0]
    _=finiteSchatten p (star A*A+B*star B):=by rw [hZZ',gppw_schatten_block_zero _ hp0]
    _≤finiteSchatten p (star A*A)+finiteSchatten p (B*star B):=finiteSchatten_triangle _ _ hp
    _=_:=by rw [gppw_schatten_square A hp0,gppw_schatten_reverse_square B hp0]

/-- Dimension-free product bound with constant 2; this is enough for the
Cotlar recursion and avoids relying on an unformalized Schatten Hölder. -/
theorem gppw_product_holder (A B:Matrix I I ℂ) {p:ℝ} (hp:1≤p):
    finiteSchatten p (A*B)≤2*finiteSchatten (2*p) A*finiteSchatten (2*p) B:=by
  let a:=finiteSchatten (2*p) A
  let b:=finiteSchatten (2*p) B
  have hp0:0<p:=zero_lt_one.trans_le hp
  have h2p:0<2*p:=by positivity
  have ha:0≤a:=finiteSchatten_nonneg _ _
  have hb:0≤b:=finiteSchatten_nonneg _ _
  by_cases ha0:a=0
  · have hA:A=0:=(finiteSchatten_definite A h2p).mp ha0
    simp [hA,finiteSchatten_zero hp0,finiteSchatten_zero h2p]
  by_cases hb0:b=0
  · have hB:B=0:=(finiteSchatten_definite B h2p).mp hb0
    simp [hB,finiteSchatten_zero hp0,finiteSchatten_zero h2p]
  have ha':0<a:=lt_of_le_of_ne ha (Ne.symm ha0)
  have hb':0<b:=lt_of_le_of_ne hb (Ne.symm hb0)
  let X:Matrix I I ℂ:=((a:ℂ)⁻¹)•A
  let Y:Matrix I I ℂ:=((b:ℂ)⁻¹)•B
  have hX:finiteSchatten (2*p) X=1:=by
    dsimp[X]
    rw [finiteSchatten_smul _ _ h2p,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha']
    exact inv_mul_cancel₀ ha0
  have hY:finiteSchatten (2*p) Y=1:=by
    dsimp[Y]
    rw [finiteSchatten_smul _ _ h2p,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb']
    exact inv_mul_cancel₀ hb0
  have hh:=gppw_product_sum_sq X Y hp
  rw [hX,hY] at hh
  have hAB:A*B=((a*b:ℝ):ℂ)•(X*Y):=by
    unfold X Y
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,smul_smul]
    congr 1
    push_cast
    have haC:(a:ℂ)≠0:=by exact_mod_cast ha0
    have hbC:(b:ℂ)≠0:=by exact_mod_cast hb0
    field_simp
  rw [hAB,finiteSchatten_smul _ _ hp0,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg ha hb)]
  nlinarith [mul_le_mul_of_nonneg_left hh (mul_nonneg ha hb)]

#print axioms gppw_product_holder
end
end R407
