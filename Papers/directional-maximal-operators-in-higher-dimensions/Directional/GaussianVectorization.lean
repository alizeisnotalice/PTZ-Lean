import Directional.GaussianMatrixMoment
namespace Directional
open MeasureTheory ProbabilityTheory Set Filter Complex Real Finset R324
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1500000
variable {I J X Y:Type*}[Fintype I][Fintype J]

def randomComplex (a:I → ℂ)(z:I → ℝ):ℂ:=∑i,(z i:ℂ)*a i
lemma randomComplex_measurable (a:I → ℂ):Measurable (randomComplex a):=
  Finset.univ.measurable_sum (fun i _=> (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply i)).mul_const (a i))
lemma randomComplex_re (a:I → ℂ)(z:I → ℝ):(randomComplex a z).re=realRandomSum (fun i=> (a i).re) z:=by
  unfold randomComplex realRandomSum
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_comm]
lemma randomComplex_im (a:I → ℂ)(z:I → ℝ):(randomComplex a z).im=realRandomSum (fun i=> (a i).im) z:=by
  unfold randomComplex realRandomSum
  rw [Complex.im_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,mul_comm]

def gaussianLower (p:ℝ):ℝ≥0∞:=min (gaussianRealMoment p) ((gaussianRealMoment 2)^(p/2))
def gaussianUpper (p:ℝ):ℝ≥0∞:=max (gaussianRealMoment p) ((gaussianRealMoment 2)^(p/2))
lemma gaussianLower_pos {p:ℝ}(hp:0 < p):0 < gaussianLower p:=by
  unfold gaussianLower
  exact lt_min (gaussianRealMoment_pos hp) (ENNReal.rpow_pos (gaussianRealMoment_pos (p:=2) (by norm_num))
    (gaussianRealMoment_finite (by norm_num)))
lemma gaussianLower_finite {p:ℝ}(hp:0 < p):gaussianLower p≠⊤:=
  ne_top_of_le_ne_top (gaussianRealMoment_finite hp) (min_le_left _ _)
lemma gaussianUpper_finite {p:ℝ}(hp:0 < p):gaussianUpper p≠⊤:=by
  unfold gaussianUpper
  exact max_lt (lt_top_iff_ne_top.mpr (gaussianRealMoment_finite hp)) (lt_top_iff_ne_top.mpr
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) (gaussianRealMoment_finite (by norm_num)))) |>.ne

theorem complexGaussian_matrix_moment {p:ℝ}(hp:0 < p)(a:J → I → ℂ):
    gaussianLower p*(∑j,∑i,ENNReal.ofReal (‖a j i‖^2))^(p/2) ≤ 
      (∫⁻z,squareMoment (fun j=> randomComplex (a j) z) p ∂realGaussianProduct I) ∧
    (∫⁻z,squareMoment (fun j=> randomComplex (a j) z) p ∂realGaussianProduct I) ≤ 
      gaussianUpper p*(∑j,∑i,ENNReal.ofReal (‖a j i‖^2))^(p/2):=by
  let b:J×Bool → I → ℝ:=fun j i=> if j.2 then (a j.1 i).re else (a j.1 i).im
  have hPt:∀z,gaussianMatrixPoint b z=∑j,‖randomComplex (a j) z‖^2:=by
    intro z
    unfold gaussianMatrixPoint
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Fintype.sum_bool]
    simp only [b,Bool.false_eq_true,if_false,if_true,←randomComplex_im,←randomComplex_re,
      ←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    ring
  have hVar:gaussianMatrixVariance b=∑j,∑i,‖a j i‖^2:=by
    unfold gaussianMatrixVariance
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Fintype.sum_bool]
    simp only [b,Bool.false_eq_true,if_false,if_true,←Finset.sum_add_distrib,
      ←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hePt:∀z,ENNReal.ofReal ((gaussianMatrixPoint b z)^(p/2))=
      squareMoment (fun j=> randomComplex (a j) z) p:=by
    intro z
    unfold squareMoment
    rw [hPt,←ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _=> sq_nonneg _) (by linarith),
      ENNReal.ofReal_sum_of_nonneg (fun _ _=> sq_nonneg _)]
  have heVar:ENNReal.ofReal ((gaussianMatrixVariance b)^(p/2))=
      (∑j,∑i,ENNReal.ofReal (‖a j i‖^2))^(p/2):=by
    rw [hVar,←ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun j _=> Finset.sum_nonneg fun _ _=> sq_nonneg _) (by linarith),
      ENNReal.ofReal_sum_of_nonneg (fun j _=> Finset.sum_nonneg fun _ _=> sq_nonneg _)]
    simp_rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=> sq_nonneg _)]
  have h:=gaussianMatrix_moment_bounds hp b
  unfold gaussianMatrixMoment at h
  simp_rw [hePt,heVar] at h
  exact h

lemma complexGaussian_scalar_moment {p:ℝ}(hp:0 < p)(a:I → ℂ):
    gaussianLower p*(∑i,ENNReal.ofReal (‖a i‖^2))^(p/2) ≤ 
      (∫⁻z,ENNReal.ofReal (‖randomComplex a z‖^p) ∂realGaussianProduct I) ∧
    (∫⁻z,ENNReal.ofReal (‖randomComplex a z‖^p) ∂realGaussianProduct I) ≤ 
      gaussianUpper p*(∑i,ENNReal.ofReal (‖a i‖^2))^(p/2):=by
  have h:=complexGaussian_matrix_moment hp (J:=Unit) (fun _=> a)
  unfold squareMoment at h
  simp only [Finset.univ_unique,Finset.sum_singleton] at h
  have he:∀z:I→ℝ,(ENNReal.ofReal (‖randomComplex a z‖^2))^(p/2)=ENNReal.ofReal (‖randomComplex a z‖^p):=by
    intro z
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity:0≤p/2)]
    congr 1
    rw [←Real.rpow_natCast,←Real.rpow_mul (norm_nonneg _)]
    congr 1
    norm_num
    ring
  simp_rw [he] at h
  exact h

lemma randomComplex_joint_measurable {Z:Type*}[MeasurableSpace Z](b:I→Z→ℂ)(hb:∀i,Measurable (b i)):
    Measurable (fun z:(I→ℝ)×Z=>randomComplex (fun i=>b i z.2) z.1):=
  Finset.univ.measurable_sum fun i _=>(Complex.continuous_ofReal.measurable.comp
    ((measurable_pi_apply i).comp measurable_fst)).mul ((hb i).comp measurable_snd)

/-- Genuine Hilbert-sequence extension of a scalar-to-square estimate.
Only actual scalar bounds and literal finite linearity on the given
inputs are used; independent Gaussian laws, both moment estimates,
and every Fubini exchange have been proved above. -/
theorem actual_gaussian_vectorize [MeasurableSpace X][MeasurableSpace Y]
    (μ:Measure X)[SigmaFinite μ](ν:Measure Y)[SigmaFinite ν]
    {p:ℝ}(hp:1 < p)(C:ℝ≥0∞)(f:I → X → ℂ)(g:I → J → Y → ℂ)
    (hf:∀i,Measurable (f i))(hg:∀i j,Measurable (g i j))
    (hScalar:∀z:I → ℝ,
      (∫⁻y,squareMoment (fun j=> randomComplex (fun i=> g i j y) z) p ∂ν) ≤ 
        C*(∫⁻x,ENNReal.ofReal (‖randomComplex (fun i=> f i x) z‖^p) ∂μ)):
    (∫⁻y,(∑j,∑i,ENNReal.ofReal (‖g i j y‖^2))^(p/2) ∂ν) ≤ 
      (gaussianLower p)⁻¹*C*gaussianUpper p*
      (∫⁻x,(∑i,ENNReal.ofReal (‖f i x‖^2))^(p/2) ∂μ):=by
  let ρ:=realGaussianProduct I
  let F: (I → ℝ)×X → ℝ≥0∞:=fun z=> ENNReal.ofReal (‖randomComplex (fun i=> f i z.2) z.1‖^p)
  let G: (I → ℝ)×Y → ℝ≥0∞:=fun z=> squareMoment (fun j=> randomComplex (fun i=> g i j z.2) z.1) p
  let H:=fun y=> (∑j,∑i,ENNReal.ofReal (‖g i j y‖^2))^(p/2)
  let E:=fun x=> (∑i,ENNReal.ofReal (‖f i x‖^2))^(p/2)
  have hmF:Measurable F:=by
    unfold F
    exact ((randomComplex_joint_measurable (Z:=X) f hf).norm.pow_const p).ennreal_ofReal
  have hmG:Measurable G:=by
    unfold G
    exact squareMoment_measurable _ (fun j=>randomComplex_joint_measurable (Z:=Y) (fun i=>g i j) (fun i=>hg i j)) _
  have hmH:Measurable H:=(Finset.univ.measurable_sum (fun j _=> Finset.univ.measurable_sum
    (fun i _=> ((hg i j).norm.pow_const 2).ennreal_ofReal))).pow_const _
  have hmE:Measurable E:=(Finset.univ.measurable_sum (fun i _=> ((hf i).norm.pow_const 2).ennreal_ofReal)).pow_const _
  have hLo:∀y,gaussianLower p*H y ≤ ∫⁻z,G (z,y) ∂ρ:=fun y=> 
    (complexGaussian_matrix_moment (by linarith:0 < p) (fun j i=> g i j y)).1
  have hHi:∀x,(∫⁻z,F (z,x) ∂ρ) ≤ gaussianUpper p*E x:=fun x=> 
    (complexGaussian_scalar_moment (by linarith:0 < p) (fun i=> f i x)).2
  have h1:gaussianLower p*(∫⁻y,H y ∂ν) ≤ ∫⁻z,∫⁻y,G (z,y) ∂ν ∂ρ:=by
    rw [←lintegral_const_mul _ hmH,←lintegral_prod _ hmG.aemeasurable,lintegral_prod_symm _ hmG.aemeasurable]
    exact lintegral_mono hLo
  have h2:(∫⁻z,∫⁻x,F (z,x) ∂μ ∂ρ) ≤ gaussianUpper p*(∫⁻x,E x ∂μ):=by
    rw [←lintegral_prod _ hmF.aemeasurable,lintegral_prod_symm _ hmF.aemeasurable,←lintegral_const_mul _ hmE]
    exact lintegral_mono hHi
  have h3:(∫⁻z,∫⁻y,G (z,y) ∂ν ∂ρ) ≤ C*(∫⁻z,∫⁻x,F (z,x) ∂μ ∂ρ):=by
    rw [←lintegral_const_mul _ hmF.lintegral_prod_right']
    exact lintegral_mono hScalar
  have h:=h1.trans (h3.trans (mul_le_mul_left' h2 C))
  have hlo0:gaussianLower p≠0:=(gaussianLower_pos (by linarith:0 < p)).ne'
  have hlot:gaussianLower p≠⊤:=gaussianLower_finite (by linarith)
  have h' :=mul_le_mul_left' h (gaussianLower p)⁻¹
  rw [←mul_assoc,ENNReal.inv_mul_cancel hlo0 hlot,one_mul] at h'
  exact h'.trans_eq (by ring)

end
end Directional
