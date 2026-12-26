import R356.ActualPVLimit
import R248.ActualConvolution
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace FourierTransform
noncomputable section
set_option maxHeartbeats 2700000

lemma harmonicMultiplier_measurable {d:ℕ} (k:ℕ) {P:Space d→ℝ} (hP:Continuous P):
    Measurable (harmonicMultiplier k P):=by
  unfold harmonicMultiplier
  exact measurable_const.mul (Complex.continuous_ofReal.measurable.comp (hP.measurable.div (continuous_norm.pow _).measurable))

lemma harmonicMultiplier_norm_polar {d k:ℕ} {P:Space d→ℝ} (hP:SphereHom k P) {r:ℝ} (hr:0<r) (u:UnitSphere d):
    ‖harmonicMultiplier k P (r • u.1)‖=|P u.1|:=by
  unfold harmonicMultiplier
  rw [norm_mul,norm_pow,norm_neg,Complex.norm_I,one_pow,one_mul,Complex.norm_real,Real.norm_eq_abs,hP.scale r hr,
    norm_smul,sphere_unit_norm,Real.norm_eq_abs,abs_of_pos hr,mul_one]
  rw [mul_div_cancel_left₀ _ (pow_pos hr _).ne']

lemma basis_multiplier_norm_le {d k:ℕ} [Fact (0<d)] (hd:2≤d) (hk:0<k)
    {ι:Type*} [Fintype ι] (b:OrthonormalBasis ι ℝ (sphereHarmonicImage d k)) (i:ι) (x:Space d):
    ‖harmonicMultiplier k (harmY b i) x‖≤1:=by
  by_cases hx:x=0
  · subst x
    simp [harmonicMultiplier,harmonic_zero_at_origin hk (harmY_harmonic b i).1]
  · let u:UnitSphere d:=⟨‖x‖⁻¹ • x,mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)])⟩
    have he:‖x‖ • u.1=x:=by dsimp [u];rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),one_smul]
    rw [←he,harmonicMultiplier_norm_polar (harmY_harmonic b i).1 (norm_pos_iff.mpr hx)]
    calc
      _≤‖polyVector (harmY b) u.1‖:=PiLp.norm_apply_le _ i
      _=1:=actual_normalized_vector_norm hd b u

lemma basis_multiplier_energy {d k:ℕ} [Fact (0<d)] (hd:2≤d)
    {ι:Type*} [Fintype ι] (b:OrthonormalBasis ι ℝ (sphereHarmonicImage d k)) {x:Space d} (hx:x≠0):
    ∑ i,‖harmonicMultiplier k (harmY b i) x‖^2=1:=by
  let u:UnitSphere d:=⟨‖x‖⁻¹ • x,mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)])⟩
  have he:‖x‖ • u.1=x:=by dsimp [u];rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),one_smul]
  rw [←he]
  simp_rw [harmonicMultiplier_norm_polar (harmY_harmonic b _).1 (norm_pos_iff.mpr hx),sq_abs]
  exact harmY_addition hd b u

def higherScalarCLM {d:ℕ} (k:ℕ) (P:Space d→ℝ) (hP:Continuous P)
    (hbd:∀ x,‖harmonicMultiplier k P x‖≤1):L2Space d→L[ℂ] L2Space d:=
  (R493.actualFourierL2 d).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((frequencyMultiplyCLM (harmonicMultiplier k P) (harmonicMultiplier_measurable k hP) hbd).comp
      (R493.actualFourierL2 d).toContinuousLinearEquiv.toContinuousLinearMap)

def higherBasisOperator {d k:ℕ} [Fact (0<d)] (hd:2≤d) (hk:0<k)
    {ι:Type*} [Fintype ι] (b:OrthonormalBasis ι ℝ (sphereHarmonicImage d k)) (i:ι):L2Space d→L[ℂ] L2Space d:=
  higherScalarCLM k (harmY b i) (harmY_harmonic b i).1.smooth.continuous (basis_multiplier_norm_le hd hk b i)

theorem higherScalarCLM_fourier {d:ℕ} (k:ℕ) (P:Space d→ℝ) (hP:Continuous P)
    (hbd:∀ x,‖harmonicMultiplier k P x‖≤1) (f:L2Space d):
    R493.actualFourierL2 d (higherScalarCLM k P hP hbd f)=
      frequencyMultiply (harmonicMultiplier k P) (harmonicMultiplier_measurable k hP) hbd
        (R493.actualFourierL2 d f):=by
  unfold higherScalarCLM
  change R493.actualFourierL2 d ((R493.actualFourierL2 d).symm
    (frequencyMultiplyCLM (harmonicMultiplier k P) (harmonicMultiplier_measurable k hP) hbd ((R493.actualFourierL2 d) f)))=_
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- The original normalized full harmonic vector is an actual L² isometry. -/
theorem paper_l2_isometry {d k:ℕ} [Fact (0<d)] (hd:2≤d) (hk:0<k)
    {ι:Type*} [Fintype ι] (b:OrthonormalBasis ι ℝ (sphereHarmonicImage d k)) (f:L2Space d):
    ∑ i,‖higherBasisOperator hd hk b i f‖^2=‖f‖^2:=by
  classical
  let F:=R493.actualFourierL2 d f
  let u:ι→L2Space d:=fun i=>frequencyMultiply (harmonicMultiplier k (harmY b i))
    (harmonicMultiplier_measurable k (harmY_harmonic b i).1.smooth.continuous) (basis_multiplier_norm_le hd hk b i) F
  have he:∀ i,‖higherBasisOperator hd hk b i f‖=‖u i‖:=by
    intro i
    rw [←(R493.actualFourierL2 d).norm_map (higherBasisOperator hd hk b i f)]
    unfold higherBasisOperator
    rw [higherScalarCLM_fourier]
  have hF:‖f‖=‖F‖:=(R493.actualFourierL2 d).norm_map f |>.symm
  simp only [he,hF]
  rw [finite_l2_vector_energy,l2_norm_sq_integral]
  apply integral_congr_ae
  have hAE:∀ᵐ x ∂(volume:Measure (Space d)),∀ i,u i x=harmonicMultiplier k (harmY b i) x*F x:=by
    rw [ae_all_iff]
    exact fun i=>frequencyMultiply_ae _ _ _ _
  letI:Nonempty (Fin d):=Fin.pos_iff_nonempty.mp (by omega)
  have hNZ:∀ᵐ x:Space d ∂volume,x≠0:=by
    apply ae_iff.mpr
    simp
  filter_upwards [hAE,hNZ] with x hx hx0
  simp only [hx,norm_mul,mul_pow,←Finset.sum_mul,basis_multiplier_energy hd b hx0,one_mul]

#print axioms paper_l2_isometry
end
end R356.Actual
