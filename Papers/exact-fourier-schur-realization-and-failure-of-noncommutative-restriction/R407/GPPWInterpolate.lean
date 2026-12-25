import R407.GPPWPolarDual
import Mathlib.Analysis.Complex.Hadamard
namespace R407
open Filter Set Matrix Complex
open scoped ENNReal InnerProductSpace Topology Matrix.L2OpNorm ContinuousFunctionalCalculus CStarAlgebra ComplexOrder
noncomputable section
open Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000
variable {I:Type*} [Fintype I]

def gppwPolarAtom (A:Matrix I I ℂ) (i:I):Matrix I I ℂ:=
  A*gppwEigenU A*Matrix.diagonal (fun j=>if j=i then 1 else 0)*star (gppwEigenU A)

lemma gppw_diagonal_expand (f:I→ℂ):
    Matrix.diagonal f=∑ i:I,f i•Matrix.diagonal (fun j=>if j=i then 1 else 0):=by
  ext j k
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.diagonal_apply]
  by_cases h:j=k
  · subst k
    simp
  · simp [h]

lemma gppwPolarPower_expand (A:Matrix I I ℂ) (z:ℂ):
    gppwPolarPower A z=∑ i,gppwPolarFactor (gppwEigen A i) z•gppwPolarAtom A i:=by
  unfold gppwPolarPower gppwPolarAtom
  conv_lhs => rw [gppw_diagonal_expand]
  simp [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]

lemma gppwPolarStar_expand (A:Matrix I I ℂ) (z:ℂ):
    gppwPolarStar A z=∑ i,gppwPolarFactor (gppwEigen A i) z•star (gppwPolarAtom A i):=by
  rw [gppwPolarStar_eq,gppwPolarPower_expand,star_sum]
  simp only [star_smul]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun c:ℂ=>c•star (gppwPolarAtom A i)) (gppwPolarFactor_star _ _)

/-- Explicit scalar function used in the three-lines argument. -/
def gppwInterpScalar (T:Matrix I I ℂ→ₗ[ℂ] Matrix I I ℂ) (A B:Matrix I I ℂ)
    (r s:ℂ→ℂ) (z:ℂ):ℂ:=
  ∑ i:I,∑ j:I,
    gppwPolarFactor (gppwEigen A i) (r z)*gppwPolarFactor (gppwEigen B j) (s z)*
    Matrix.trace (star (gppwPolarAtom B j)*T (gppwPolarAtom A i))

lemma gppwInterpScalar_trace (T:Matrix I I ℂ→ₗ[ℂ] Matrix I I ℂ) (A B:Matrix I I ℂ)
    (r s:ℂ→ℂ) (z:ℂ):
    gppwInterpScalar T A B r s z=Matrix.trace (gppwPolarStar B (s z)*T (gppwPolarPower A (r z))) := by
  rw [gppwPolarStar_expand,gppwPolarPower_expand,map_sum]
  simp only [map_smul,Matrix.sum_mul,Matrix.mul_sum,Matrix.trace_sum,Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]
  simp_rw [Finset.mul_sum]
  unfold gppwInterpScalar
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma gppwInterpScalar_diff (T:Matrix I I ℂ→ₗ[ℂ]Matrix I I ℂ) (A B:Matrix I I ℂ)
    (r s:ℂ→ℂ) (hr:Differentiable ℂ r) (hs:Differentiable ℂ s):
    Differentiable ℂ (gppwInterpScalar T A B r s):=by
  unfold gppwInterpScalar
  apply Differentiable.sum
  intro i _
  apply Differentiable.sum
  intro j _
  exact (((gppwPolarFactor_diff (gppwEigen A i)).comp hr).mul
    ((gppwPolarFactor_diff (gppwEigen B j)).comp hs)).mul (differentiable_const _)

lemma gppwPolarFactor_strip_bound (t K:ℝ) (hK:0≤K):
    ∀ z:ℂ,|z.re|≤K→‖gppwPolarFactor t z‖≤Real.exp ((K+1)*|Real.log t|/2) := by
  intro z hz
  by_cases ht:t=0
  · simp [gppwPolarFactor,ht,Real.exp_pos]
  · rw [gppwPolarFactor,if_neg ht,Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hle:((z-1)/2*(Real.log t:ℂ)).re=(z.re-1)/2*Real.log t:=by
      simp [Complex.mul_re,Complex.div_re,Complex.normSq_apply]
    rw [hle]
    calc
      _≤|z.re-1|/2*|Real.log t|:=by
        have ha:=le_abs_self ((z.re-1)/2*Real.log t)
        rw [abs_mul,abs_div,abs_of_pos (by norm_num:0<(2:ℝ))] at ha
        exact ha
      _≤_:=by
        have hz':|z.re-1|≤K+1:=(abs_sub_le z.re 0 1).trans (by simpa using add_le_add_right hz (1:ℝ))
        nlinarith [mul_le_mul_of_nonneg_right hz' (abs_nonneg (Real.log t))]

lemma gppwInterpScalar_bdd (T:Matrix I I ℂ→ₗ[ℂ] Matrix I I ℂ) (A B:Matrix I I ℂ)
    (r s:ℂ→ℂ) (K L:ℝ) (hK:0≤K) (hL:0≤L)
    (hr:∀ z∈Complex.HadamardThreeLines.verticalClosedStrip 0 1, |(r z).re|≤K)
    (hs:∀ z∈Complex.HadamardThreeLines.verticalClosedStrip 0 1, |(s z).re|≤L):
    BddAbove ((norm ∘ gppwInterpScalar T A B r s) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1):=by
  let U (i:I):=Real.exp ((K+1)*|Real.log (gppwEigen A i)|/2)
  let V (j:I):=Real.exp ((L+1)*|Real.log (gppwEigen B j)|/2)
  refine ⟨∑ i,∑ j,U i*V j*‖Matrix.trace (star (gppwPolarAtom B j)*T (gppwPolarAtom A i))‖,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  change ‖gppwInterpScalar T A B r s z‖≤_
  unfold gppwInterpScalar
  calc
    _≤∑ i,‖∑ j,gppwPolarFactor (gppwEigen A i) (r z)*gppwPolarFactor (gppwEigen B j) (s z)*
      Matrix.trace (star (gppwPolarAtom B j)*T (gppwPolarAtom A i))‖:=norm_sum_le _ _
    _≤_:=by
      apply Finset.sum_le_sum
      intro i _
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul,norm_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (gppwPolarFactor_strip_bound _ _ hK _ (hr z hz))
        (gppwPolarFactor_strip_bound _ _ hL _ (hs z hz)) (norm_nonneg _) (Real.exp_pos _).le) (norm_nonneg _)

/-- Affine exponent maps for Schatten interpolation. -/
def gppwInterpExp (p p0 p1:ℝ) (z:ℂ):ℂ:=
    (p:ℂ)*((1-z)/(p0:ℂ)+z/(p1:ℂ))

lemma gppwInterpExp_re (p p0 p1:ℝ) (z:ℂ):
    (gppwInterpExp p p0 p1 z).re=p*((1-z.re)/p0+z.re/p1):=by
  unfold gppwInterpExp
  simp [Complex.mul_re,Complex.div_ofReal_re,Complex.sub_re]

lemma gppwInterpExp_diff (p p0 p1:ℝ):Differentiable ℂ (gppwInterpExp p p0 p1):=by
  unfold gppwInterpExp
  fun_prop

lemma gppwInterpExp_pos {p p0 p1:ℝ} (hp:0<p) (h0:0<p0) (h1:0<p1)
    {z:ℂ} (hz:0≤z.re∧z.re≤1):0<(gppwInterpExp p p0 p1 z).re:=by
  rw [gppwInterpExp_re]
  apply mul_pos hp
  by_cases h:z.re=0
  · rw [h,sub_zero,zero_div,add_zero]
    positivity
  · exact add_pos_of_nonneg_of_pos (div_nonneg (sub_nonneg.mpr hz.2) h0.le)
      (div_pos (lt_of_le_of_ne hz.1 (Ne.symm h)) h1)

lemma gppwInterpExp_abs_bound {p p0 p1:ℝ} (hp:0<p) (h0:0<p0) (h1:0<p1)
    {z:ℂ} (hz:0≤z.re∧z.re≤1):|(gppwInterpExp p p0 p1 z).re|≤p*(1/p0+1/p1):=by
  rw [abs_of_pos (gppwInterpExp_pos hp h0 h1 hz),gppwInterpExp_re]
  exact mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right (by linarith [hz.1]) h0.le)
    (div_le_div_of_nonneg_right hz.2 h1.le)) hp.le

lemma gppwPolarPower_norm_le_one (A:Matrix I I ℂ) (z:ℂ) {r p:ℝ}
    (hr:0<r) (hz:0<z.re) (hrel:r*z.re=p) (hA:finiteSchatten p A≤1):
    finiteSchatten r (gppwPolarPower A z)≤1:=by
  have he:=gppwPolarPower_norm A z hr hz
  rw [hrel] at he
  apply (Real.rpow_le_rpow_iff (finiteSchatten_nonneg _ _) zero_le_one hr).mp
  rw [he,Real.one_rpow]
  exact (Real.rpow_le_rpow (finiteSchatten_nonneg _ _) hA (by rw [←hrel];positivity)).trans_eq (Real.one_rpow _)

lemma gppwInterpScalar_boundary (T:Matrix I I ℂ→ₗ[ℂ]Matrix I I ℂ) (A B:Matrix I I ℂ)
    {p q p0 p1 q0 q1 C:ℝ} (hpq:p.HolderConjugate q)
    (hpq0:p0.HolderConjugate q0) (hpq1:p1.HolderConjugate q1)
    (hA:finiteSchatten p A≤1) (hB:finiteSchatten q B≤1) (hC:0≤C)
    (hT:∀ D:Matrix I I ℂ,finiteSchatten p0 (T D)≤C*finiteSchatten p0 D)
    {z:ℂ} (hz:z.re=0):
    ‖gppwInterpScalar T A B (gppwInterpExp p p0 p1) (gppwInterpExp q q0 q1) z‖≤2*C:=by
  let r:=gppwInterpExp p p0 p1
  let s:=gppwInterpExp q q0 q1
  have hr:(r z).re=p/p0:=by dsimp[r];rw [gppwInterpExp_re,hz];ring
  have hs:(s z).re=q/q0:=by dsimp[s];rw [gppwInterpExp_re,hz];ring
  have hA':finiteSchatten p0 (gppwPolarPower A (r z))≤1:=gppwPolarPower_norm_le_one _ _ hpq0.pos
    (hr.symm ▸ div_pos hpq.pos hpq0.pos) (by rw [hr];field_simp [ne_of_gt hpq0.pos]) hA
  have hB':finiteSchatten q0 (gppwPolarPower B (star (s z)))≤1:=gppwPolarPower_norm_le_one _ _ hpq0.symm.pos
    (by rw [Complex.star_def,Complex.conj_re,hs];exact div_pos hpq.symm.pos hpq0.symm.pos) (by rw [Complex.star_def,Complex.conj_re,hs];field_simp [ne_of_gt hpq0.symm.pos]) hB
  rw [gppwInterpScalar_trace,gppwPolarStar_eq]
  have hh:=gppw_trace_pair_bound (gppwPolarPower B (star (s z))) (T (gppwPolarPower A (r z))) hpq0.symm
  refine hh.trans ?_
  have hT':finiteSchatten p0 (T (gppwPolarPower A (r z)))≤C:=
    (hT _).trans (by simpa using mul_le_mul_of_nonneg_left hA' hC)
  nlinarith [mul_le_mul hB' hT' (finiteSchatten_nonneg _ _) zero_le_one]

lemma gppwInterpScalar_boundary_one (T:Matrix I I ℂ→ₗ[ℂ]Matrix I I ℂ) (A B:Matrix I I ℂ)
    {p q p0 p1 q0 q1 C:ℝ} (hpq:p.HolderConjugate q)
    (hpq0:p0.HolderConjugate q0) (hpq1:p1.HolderConjugate q1)
    (hA:finiteSchatten p A≤1) (hB:finiteSchatten q B≤1) (hC:0≤C)
    (hT:∀ D:Matrix I I ℂ,finiteSchatten p1 (T D)≤C*finiteSchatten p1 D)
    {z:ℂ} (hz:z.re=1):
    ‖gppwInterpScalar T A B (gppwInterpExp p p0 p1) (gppwInterpExp q q0 q1) z‖≤2*C:=by
  let r:=gppwInterpExp p p0 p1
  let s:=gppwInterpExp q q0 q1
  have hr:(r z).re=p/p1:=by dsimp[r];rw [gppwInterpExp_re,hz];ring
  have hs:(s z).re=q/q1:=by dsimp[s];rw [gppwInterpExp_re,hz];ring
  have hA':finiteSchatten p1 (gppwPolarPower A (r z))≤1:=gppwPolarPower_norm_le_one _ _ hpq1.pos
    (hr.symm ▸ div_pos hpq.pos hpq1.pos) (by rw [hr];field_simp [ne_of_gt hpq1.pos]) hA
  have hB':finiteSchatten q1 (gppwPolarPower B (star (s z)))≤1:=gppwPolarPower_norm_le_one _ _ hpq1.symm.pos
    (by rw [Complex.star_def,Complex.conj_re,hs];exact div_pos hpq.symm.pos hpq1.symm.pos) (by rw [Complex.star_def,Complex.conj_re,hs];field_simp [ne_of_gt hpq1.symm.pos]) hB
  rw [gppwInterpScalar_trace,gppwPolarStar_eq]
  have hh:=gppw_trace_pair_bound (gppwPolarPower B (star (s z))) (T (gppwPolarPower A (r z))) hpq1.symm
  refine hh.trans ?_
  have hT':finiteSchatten p1 (T (gppwPolarPower A (r z)))≤C:=
    (hT _).trans (by simpa using mul_le_mul_of_nonneg_left hA' hC)
  nlinarith [mul_le_mul hB' hT' (finiteSchatten_nonneg _ _) zero_le_one]

/-- Three-lines on actual finite Schatten matrices. Constant 2 is harmless
for dimension-independent boundedness, and follows from the earlier real
trace-pairing proof rather than an assumed interpolation theorem. -/
theorem gppw_interpolate {p q p0 p1 q0 q1 θ C:ℝ}
    (hpq:p.HolderConjugate q) (hpq0:p0.HolderConjugate q0) (hpq1:p1.HolderConjugate q1)
    (hθ:0≤θ∧θ≤1) (hrel:1/p=(1-θ)/p0+θ/p1)
    (hC:0<C) (T:Matrix I I ℂ→ₗ[ℂ]Matrix I I ℂ)
    (hT0:∀ A:Matrix I I ℂ,finiteSchatten p0 (T A)≤C*finiteSchatten p0 A)
    (hT1:∀ A:Matrix I I ℂ,finiteSchatten p1 (T A)≤C*finiteSchatten p1 A)
    (A:Matrix I I ℂ):finiteSchatten p (T A)≤2*C*finiteSchatten p A:=by
  let a:=finiteSchatten p A
  have ha:0≤a:=finiteSchatten_nonneg _ _
  by_cases ha0:a=0
  · have hA:A=0:=(finiteSchatten_definite A hpq.pos).mp ha0
    simp [hA,finiteSchatten_zero hpq.pos]
  have ha':0<a:=lt_of_le_of_ne ha (Ne.symm ha0)
  let D:Matrix I I ℂ:=((a:ℂ)⁻¹)•A
  have hD:finiteSchatten p D=1:=by
    dsimp[D];rw [finiteSchatten_smul _ _ hpq.pos,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha']
    exact inv_mul_cancel₀ ha0
  obtain ⟨B,hB,hBA⟩:=gppw_norming_matrix (T D) hpq
  let r:=gppwInterpExp p p0 p1
  let s:=gppwInterpExp q q0 q1
  let F:=gppwInterpScalar T D B r s
  have hrθ:r (θ:ℂ)=1:=by
    have hreal:p*((1-θ)/p0+θ/p1)=1:=by rw [←hrel];field_simp [hpq.pos.ne']
    unfold r gppwInterpExp
    exact_mod_cast hreal
  have hrelq:1/q=(1-θ)/q0+θ/q1:=by
    have h:=hpq.inv_add_inv_eq_one
    have h0:=hpq0.inv_add_inv_eq_one
    have h1:=hpq1.inv_add_inv_eq_one
    simp only [←one_div] at h h0 h1
    have hq0:1/q0=1-1/p0:=by linarith
    have hq1:1/q1=1-1/p1:=by linarith
    symm
    calc
      _=(1-θ)*(1/q0)+θ*(1/q1):=by ring
      _=1-((1-θ)/p0+θ/p1):=by rw [hq0,hq1];ring
      _=1/q:=by rw [←hrel];linarith
  have hsθ:s (θ:ℂ)=1:=by
    have hreal:q*((1-θ)/q0+θ/q1)=1:=by rw [←hrelq];field_simp [hpq.symm.pos.ne']
    unfold s gppwInterpExp
    exact_mod_cast hreal
  have hFθ:F (θ:ℂ)=Matrix.trace (star B*T D):=by
    unfold F
    rw [gppwInterpScalar_trace,hrθ,hsθ,gppwPolarStar_eq,star_one,gppwPolarPower_one,gppwPolarPower_one]
  have hd:Differentiable ℂ F:=gppwInterpScalar_diff T D B _ _ (gppwInterpExp_diff _ _ _) (gppwInterpExp_diff _ _ _)
  have hdc:DiffContOnCl ℂ F (HadamardThreeLines.verticalStrip 0 1):=
    ⟨hd.differentiableOn,hd.continuous.continuousOn⟩
  have hbd:=gppwInterpScalar_bdd T D B r s (p*(1/p0+1/p1)) (q*(1/q0+1/q1))
    (mul_nonneg hpq.pos.le (add_nonneg (div_nonneg zero_le_one hpq0.pos.le) (div_nonneg zero_le_one hpq1.pos.le)))
    (mul_nonneg hpq.symm.pos.le (add_nonneg (div_nonneg zero_le_one hpq0.symm.pos.le) (div_nonneg zero_le_one hpq1.symm.pos.le)))
    (fun z hz=>gppwInterpExp_abs_bound hpq.pos hpq0.pos hpq1.pos hz)
    (fun z hz=>gppwInterpExp_abs_bound hpq.symm.pos hpq0.symm.pos hpq1.symm.pos hz)
  have h0 (z:ℂ) (hz:z∈Complex.re ⁻¹' ({0}:Set ℝ)):‖F z‖≤2*C:=
    gppwInterpScalar_boundary T D B hpq hpq0 hpq1 hD.le hB hC.le hT0 hz
  have h1 (z:ℂ) (hz:z∈Complex.re ⁻¹' ({1}:Set ℝ)):‖F z‖≤2*C:=
    gppwInterpScalar_boundary_one T D B hpq hpq0 hpq1 hD.le hB hC.le hT1 hz
  have hθmem:(θ:ℂ)∈HadamardThreeLines.verticalClosedStrip 0 1:=by exact hθ
  have hbound:=HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (f:=F) (z:=(θ:ℂ)) (a:=2*C) (b:=2*C) (by norm_num: (0:ℝ)<1)
    hθmem hdc hbd h0 h1
  simp only [Complex.ofReal_re,sub_zero,div_one] at hbound
  rw [←Real.rpow_add (by positivity:0<2*C),show 1-θ+θ=1 by ring,Real.rpow_one,hFθ] at hbound
  have hTD:finiteSchatten p (T D)≤2*C:=by
    rw [←hBA]
    exact (Complex.re_le_norm _).trans hbound
  have hAD:A=(a:ℂ)•D:=by unfold D;rw [smul_smul,mul_inv_cancel₀ (by exact_mod_cast ha0),one_smul]
  rw [hAD,map_smul,finiteSchatten_smul _ _ hpq.pos,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha',finiteSchatten_smul _ _ hpq.pos,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha',hD,mul_one]
  nlinarith [mul_le_mul_of_nonneg_left hTD ha]

#print axioms gppw_interpolate
end
end R407
