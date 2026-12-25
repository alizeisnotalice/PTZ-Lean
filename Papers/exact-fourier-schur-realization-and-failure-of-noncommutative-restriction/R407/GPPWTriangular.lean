import R407.GPPWPinching
namespace R407
open Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology Matrix.L2OpNorm ContinuousFunctionalCalculus CStarAlgebra ComplexOrder
noncomputable section
open Classical
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
variable {I:Type*} [LinearOrder I]
local instance : DecidableEq I := Classical.decEq _

def gppwOrderSign (i j:I):ℂ:=if i < j then 1 else if j < i then -1 else 0

lemma gppwOrderSign_lt {i j:I} (h : i < j):gppwOrderSign i j=1:=by simp [gppwOrderSign,h]

lemma gppwOrderSign_gt {i j:I} (h : j < i):gppwOrderSign i j=(-1:ℂ):=by simp [gppwOrderSign,h,not_lt_of_ge h.le]

@[simp] lemma gppwOrderSign_self (i:I):gppwOrderSign i i=0:=by simp [gppwOrderSign]

lemma gppwOrderSign_swap (i j:I):gppwOrderSign j i= -gppwOrderSign i j:=by
  rcases lt_trichotomy i j with h|rfl|h
  · rw [gppwOrderSign_gt h,gppwOrderSign_lt h]
  · simp
  · rw [gppwOrderSign_lt h,gppwOrderSign_gt h];ring

lemma gppwOrderSign_star (i j:I):star (gppwOrderSign i j)=gppwOrderSign i j:=by
  rcases lt_trichotomy i j with h|rfl|h
  · rw [gppwOrderSign_lt h];simp
  · simp
  · rw [gppwOrderSign_gt h];simp

lemma gppwOrderSign_norm (i j:I):‖gppwOrderSign i j‖≤1:=by
  rcases lt_trichotomy i j with h|rfl|h
  · rw [gppwOrderSign_lt h];simp
  · simp
  · rw [gppwOrderSign_gt h];simp

lemma gppwOrderSign_sq (i j:I) (hne:i≠j):gppwOrderSign i j^2=1:=by
  rcases lt_trichotomy i j with h|h|h
  · simp [gppwOrderSign_lt h]
  · exact False.elim (hne h)
  · simp [gppwOrderSign_gt h]

lemma gppwOrderSign_cotlar (i k j:I):
    gppwOrderSign i k*gppwOrderSign k j=
      gppwOrderSign i j*(gppwOrderSign i k+gppwOrderSign k j)-1+
      (if i=k∧k=j then 1 else 0):=by
  rcases lt_trichotomy i k with hik|rfl|hik
  · rcases lt_trichotomy k j with hkj|rfl|hkj
    · simp [gppwOrderSign_lt hik,gppwOrderSign_lt hkj,gppwOrderSign_lt (hik.trans hkj),hik.ne]
      <;> ring
    · simp [gppwOrderSign_lt hik,hik.ne]
    · rw [gppwOrderSign_lt hik,gppwOrderSign_gt hkj]
      simp [hik.ne]
  · rcases eq_or_ne i j with rfl|h
    · simp
    · simp [h,←pow_two,gppwOrderSign_sq i j h]
  · rcases lt_trichotomy k j with hkj|rfl|hkj
    · rw [gppwOrderSign_gt hik,gppwOrderSign_lt hkj]
      simp [Ne.symm hik.ne]
    · simp [gppwOrderSign_gt hik,Ne.symm hik.ne]
    · simp [gppwOrderSign_gt hik,gppwOrderSign_gt hkj,gppwOrderSign_gt (hkj.trans hik),Ne.symm hik.ne]
      <;> ring

variable [Fintype I]

def gppwSignSchur (A:Matrix I I ℂ):Matrix I I ℂ:=fun i j=>gppwOrderSign i j*A i j

lemma gppwSignSchur_star (A:Matrix I I ℂ):gppwSignSchur (star A)=-(star (gppwSignSchur A)):=by
  ext i j
  change gppwOrderSign i j*star (A j i)= -star (gppwOrderSign j i*A j i)
  rw [gppwOrderSign_swap j i,StarMul.star_mul,gppwOrderSign_star]
  ring

lemma gppwSignSchur_add (A B:Matrix I I ℂ):gppwSignSchur (A+B)=gppwSignSchur A+gppwSignSchur B:=by
  ext i j
  simp [gppwSignSchur,mul_add,Matrix.add_apply]

theorem gppwSignSchur_cotlar (A B:Matrix I I ℂ):
    gppwSignSchur A*gppwSignSchur B=
      gppwSignSchur (gppwSignSchur A*B+A*gppwSignSchur B)-A*B+gppwDiag A*gppwDiag B:=by
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,gppwSignSchur,Matrix.mul_apply,gppwDiag,gppwBlockPinch,id_eq]
  rw [←Finset.sum_add_distrib,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have he:=gppwOrderSign_cotlar i k j
  calc
    _=(gppwOrderSign i k*gppwOrderSign k j)*(A i k*B k j):=by ring
    _=_:=by
      rw [he]
      by_cases hik:i=k <;> by_cases hkj:k=j <;> simp [hik,hkj] <;> (try split_ifs) <;> ring

lemma gppw_schatten_two_entry (A:Matrix I I ℂ):
    (finiteSchatten 2 A)^2=∑ i: I,∑ j: I,‖A i j‖^2:=by
  have h:=finiteSchatten_pow_trace A (p:=2) (by norm_num)
  rw [show (2:ℝ)/2=1 by norm_num] at h
  simp only [Real.rpow_one] at h
  rw [cfc_id' ℝ (star A*A) (IsSelfAdjoint.star_mul_self A)] at h
  rw [Real.rpow_two] at h
  rw [h]
  unfold Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply,Complex.re_sum,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.star_def,←Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem gppwSignSchur_two (A:Matrix I I ℂ):
    finiteSchatten 2 (gppwSignSchur A)≤finiteSchatten 2 A:=by
  apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (finiteSchatten_nonneg _ _)
  rw [gppw_schatten_two_entry,gppw_schatten_two_entry]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  rw [gppwSignSchur,norm_mul]
  exact pow_le_pow_left₀ (by positivity) (by simpa using mul_le_mul_of_nonneg_right (gppwOrderSign_norm i j) (norm_nonneg (A i j))) _

/-- The Schatten-p Cotlar recursion has a dimension-free constant. -/
theorem gppwSignSchur_double {p C:ℝ} (hp:1≤p) (hC:0≤C)
    (h:∀ A:Matrix I I ℂ,finiteSchatten p (gppwSignSchur A)≤C*finiteSchatten p A)
    (A:Matrix I I ℂ):
    finiteSchatten (2*p) (gppwSignSchur A)≤(4*C+2)*finiteSchatten (2*p) A:=by
  let H:=gppwSignSchur A
  let X:=finiteSchatten (2*p) H
  let Y:=finiteSchatten (2*p) A
  have hp0:0<p:=zero_lt_one.trans_le hp
  have hp2:0<2*p:=by positivity
  have hX:0≤X:=finiteSchatten_nonneg _ _
  have hY:0≤Y:=finiteSchatten_nonneg _ _
  have hh:=gppwSignSchur_cotlar A (star A)
  rw [gppwSignSchur_star] at hh
  change H*(-star H)=gppwSignSchur (H*star A+A*(-star H))-A*star A+gppwDiag A*gppwDiag (star A) at hh
  have hhh:-(H*star H)=gppwSignSchur (H*star A+A*(-star H))+ (-(A*star A))+gppwDiag A*star (gppwDiag A):=by
    rw [←mul_neg,←gppwDiag_star]
    simpa [sub_eq_add_neg] using hh
  have hneg (B:Matrix I I ℂ) (q:ℝ) (hq:0<q):finiteSchatten q (-B)=finiteSchatten q B:=by
    rw [←neg_one_smul ℂ B,finiteSchatten_smul _ _ hq]
    simp
  have hhsq:finiteSchatten p (-(H*star H))=X^2:=by
    rw [hneg _ _ hp0,gppw_schatten_reverse_square _ hp0]
  have h1:finiteSchatten p (H*star A+A*(-star H))≤4*X*Y:=by
    have h1a:=gppw_product_holder H (star A) hp
    have h1b:=gppw_product_holder A (-star H) hp
    rw [finiteSchatten_star_eq A hp2] at h1a
    rw [hneg _ _ hp2,finiteSchatten_star_eq H hp2] at h1b
    have htri:=finiteSchatten_triangle (H*star A) (A*(-star H)) hp
    change finiteSchatten p (H*star A)≤2*X*Y at h1a
    change finiteSchatten p (A*(-star H))≤2*Y*X at h1b
    linarith
  have h2:finiteSchatten p (-(A*star A))=Y^2:=by
    rw [hneg _ _ hp0,gppw_schatten_reverse_square _ hp0]
  have h3:finiteSchatten p (gppwDiag A*star (gppwDiag A))≤Y^2:=by
    rw [gppw_schatten_reverse_square _ hp0]
    exact pow_le_pow_left₀ (finiteSchatten_nonneg _ _) (gppwDiag_contract A (by linarith)) _
  have hy:finiteSchatten p (gppwSignSchur (H*star A+A*(-star H)))≤4*C*X*Y:=
    (h _).trans (by have hh:=mul_le_mul_of_nonneg_left h1 hC; nlinarith)
  have htri1:=finiteSchatten_triangle (gppwSignSchur (H*star A+A*(-star H))) (-(A*star A)) hp
  have htri2:=finiteSchatten_triangle (gppwSignSchur (H*star A+A*(-star H))+ (-(A*star A))) (gppwDiag A*star (gppwDiag A)) hp
  rw [←hhh,hhsq] at htri2
  have hmain:X^2≤4*C*X*Y+2*Y^2:=by linarith
  change X≤(4*C+2)*Y
  by_contra! hn
  have hXY:0<X:=lt_of_le_of_lt (mul_nonneg (by linarith) hY) hn
  have hplus:2*Y<X:=by nlinarith [mul_nonneg hC hY]
  nlinarith [mul_pos hXY (sub_pos.mpr hn),mul_nonneg hY (sub_nonneg.mpr hplus.le)]

#print axioms gppwSignSchur_cotlar
#print axioms gppwSignSchur_two
#print axioms gppwSignSchur_double
end
end R407
