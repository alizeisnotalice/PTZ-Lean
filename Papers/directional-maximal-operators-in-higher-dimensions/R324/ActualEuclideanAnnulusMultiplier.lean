import R324.ActualAngularMultiplierHigh
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate RealInnerProductSpace FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 2000000

abbrev Plane:=EuclideanSpace ℝ (Fin 2)
def euclideanCircle (z:Circle):Plane:=(WithLp.equiv 2 (Fin 2→ℝ)).symm ![(z:ℂ).re,(z:ℂ).im]
def planeComplex (ξ:Plane):ℂ:=⟨ξ 0,ξ 1⟩
lemma planeComplex_norm (ξ:Plane):‖planeComplex ξ‖=‖ξ‖:=by
  apply sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,PiLp.norm_sq_eq_of_L2 (fun _:Fin 2=>ℝ),Fin.sum_univ_two]
  simp [planeComplex,Real.norm_eq_abs,sq_abs,pow_two]
lemma circle_inner_planeComplex (z:Circle)(ξ:Plane):⟪euclideanCircle z,ξ⟫=((z:ℂ)*conj (planeComplex ξ)).re:=by
  rw [PiLp.inner_apply,Fin.sum_univ_two]
  simp [euclideanCircle,planeComplex,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

def annulusParamMeasure:Measure (Circle×ℝ):=circleProb.prod (volume.restrict (Ioc (1:ℝ) 2))
def annulusWeight (K:Circle→ℂ)(p:Circle×ℝ):ℂ:=K p.1*(p.2:ℂ)⁻¹
def annulusShift (R:ℝ)(p:Circle×ℝ):Plane:=(R*p.2)•euclideanCircle p.1

lemma annulusWeight_measurable {K:Circle→ℂ}(hK:Measurable K):Measurable (annulusWeight K):=
  (hK.comp measurable_fst).mul ((Complex.continuous_ofReal.measurable.comp measurable_snd).inv)
lemma annulusWeight_integrable {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb):
    Integrable (annulusWeight K) annulusParamMeasure:=by
  have hi:Integrable (fun r:ℝ=>(r:ℂ)⁻¹) (volume.restrict (Ioc (1:ℝ) 2)):=by
    apply (integrable_const (1:ℝ)).mono' (Complex.continuous_ofReal.measurable.inv.aestronglyMeasurable) -- bounded radial domain
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith [hr.1])]
    exact inv_le_one_of_one_le₀ hr.1.le
  exact hK.mul_prod hi
lemma annulusShift_measurable (R:ℝ):Measurable (annulusShift R):=by
  unfold annulusShift euclideanCircle
  apply (measurable_const.mul measurable_snd).smul
  apply ((PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin 2=>ℝ)).symm.continuous.measurable.comp _)
  exact measurable_pi_lambda _ (fun i=>by
    fin_cases i
    · exact (Complex.continuous_re.comp (show Continuous (fun z:Circle=>(z:ℂ)) from continuous_subtype_val)).measurable.comp measurable_fst
    · exact (Complex.continuous_im.comp (show Continuous (fun z:Circle=>(z:ℂ)) from continuous_subtype_val)).measurable.comp measurable_fst)

def actualAnnularSymbol (K:Circle→ℂ)(R:ℝ)(ξ:Plane):ℂ:=
  shiftMultiplier annulusParamMeasure (annulusWeight K) (annulusShift R) ξ

/-- Actual Fourier annular symbol equals the previous angular oscillatory
integral, including the Fourier 2π phase, radial weight dr/r, and unit
frequency direction. -/
theorem annularSymbol_angular_eq {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (R:ℝ)(ξ:Plane)(hξ:0<‖ξ‖):
    actualAnnularSymbol K R ξ=
      angularAnnulusMultiplier K (2*π*R*‖ξ‖) (-conj (planeComplex ξ)/(‖ξ‖:ℂ)):=by
  let w:ℂ:=-conj (planeComplex ξ)/(‖ξ‖:ℂ)
  have hw:∀z:Circle,(2*π*R*‖ξ‖)*((z:ℂ)*w).re= -2*π*R*⟪euclideanCircle z,ξ⟫:=by
    intro z
    rw [circle_inner_planeComplex]
    unfold w
    -- division by a positive real is real scalar multiplication
    have he:(z:ℂ)*(-conj (planeComplex ξ)/(‖ξ‖:ℂ))=-(z*conj (planeComplex ξ))*(↑‖ξ‖:ℂ)⁻¹:=by
      rw [div_eq_mul_inv]
      ring
    rw [he,←Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.neg_re]
    field_simp [hξ.ne']
    <;> ring
  unfold actualAnnularSymbol shiftMultiplier angularAnnulusMultiplier
  have hm:Measurable (fun p:Circle×ℝ=>cexp (↑(-2*π*⟪annulusShift R p,ξ⟫)*I)):=by
    have he:Measurable (fun p:Circle×ℝ=>⟪annulusShift R p,ξ⟫):=
      continuous_inner.measurable.comp ((annulusShift_measurable R).prodMk measurable_const)
    exact continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp (measurable_const.mul he)).mul_const I)
  have hi:Integrable (fun p:Circle×ℝ=>annulusWeight K p*cexp (↑(-2*π*⟪annulusShift R p,ξ⟫)*I)) annulusParamMeasure:=by
    simpa only [mul_comm] using (annulusWeight_integrable hmK hK).bdd_mul hm.aestronglyMeasurable ⟨1,fun p=>by rw [Complex.norm_exp];simp⟩
  rw [annulusParamMeasure,integral_prod _ hi]
  apply integral_congr_ae (Eventually.of_forall _)
  intro z
  change (∫r in Ioc (1:ℝ) 2,annulusWeight K (z,r)*cexp (↑(-2*π*⟪annulusShift R (z,r),ξ⟫)*I))=
      K z*radialOscillation ((2*π*R*‖ξ‖)*((z:ℂ)*w).re)
  unfold radialOscillation
  rw [intervalIntegral.integral_of_le (by norm_num:(1:ℝ)≤2),←integral_const_mul]
  apply integral_congr_ae (Eventually.of_forall _)
  intro r
  unfold annulusWeight annulusShift oscPhase
  simp only [inner_smul_left,starRingEnd_apply,star_trivial]
  rw [hw]
  push_cast
  ring_nf
end
end R324
