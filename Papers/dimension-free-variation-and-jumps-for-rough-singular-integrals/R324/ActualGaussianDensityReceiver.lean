import R324.ActualGaussianVarianceDifference
namespace R324
open MeasureTheory ProbabilityTheory Set Filter Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3200000
def gaussianProductPDF (t:ℝ≥0)(p:ℝ×ℝ):ℝ:=gaussianRadialPDF (t:ℝ) (p.1^2+p.2^2)
lemma gaussianProductPDF_nonneg (t:ℝ≥0)(p:ℝ×ℝ):0≤gaussianProductPDF t p:=gaussianRadialPDF_nonneg t.coe_nonneg _
lemma gaussianProductPDF_measurable (t:ℝ≥0):Measurable (gaussianProductPDF t):=by unfold gaussianProductPDF gaussianRadialPDF;fun_prop
lemma gaussianProductPDF_eq {t:ℝ≥0}(ht:t≠0)(p:ℝ×ℝ):
    gaussianPDFReal 0 t p.1*gaussianPDFReal 0 t p.2=gaussianProductPDF t p:=by
  unfold gaussianPDFReal gaussianProductPDF gaussianRadialPDF
  simp only [sub_zero]
  rw [show ((√(2*π*(t:ℝ)))⁻¹*Real.exp (-p.1^2/(2*(t:ℝ))))*
     ((√(2*π*(t:ℝ)))⁻¹*Real.exp (-p.2^2/(2*(t:ℝ))))=
      ((√(2*π*(t:ℝ)))⁻¹)^2*(Real.exp (-p.1^2/(2*(t:ℝ)))*Real.exp (-p.2^2/(2*(t:ℝ)))) by ring,
    inv_pow,Real.sq_sqrt (by positivity),←Real.exp_add]
  congr 2
  ring
lemma gaussianProduct_measure_eq {t:ℝ≥0}(ht:t≠0):
    (gaussianReal 0 t).prod (gaussianReal 0 t)=(volume:Measure (ℝ×ℝ)).withDensity (fun p=>ENNReal.ofReal (gaussianProductPDF t p)):=by
  rw [gaussianReal_of_var_ne_zero 0 ht,prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _)]
  congr 1
  funext p
  unfold gaussianPDF
  rw [←ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),gaussianProductPDF_eq ht p]
lemma gaussianProductPDF_integrable {t:ℝ≥0}(ht:t≠0):Integrable (gaussianProductPDF t):=by
  have hI:Integrable (fun p:ℝ×ℝ=>gaussianPDFReal 0 t p.1*gaussianPDFReal 0 t p.2):=
    (integrable_gaussianPDFReal _ _).mul_prod (integrable_gaussianPDFReal _ _)
  simpa only [gaussianProductPDF_eq ht] using hI
lemma heatConvolution_density {t:ℝ≥0}(ht:t≠0){f:Plane→ℂ}(hmf:Measurable f)(x:Plane):
    heatConvolution t f x=∫p:ℝ×ℝ,(gaussianProductPDF t p:ℂ)*f (x-gaussianCoords p):=by
  unfold heatConvolution planeGaussian
  have hm:Measurable (fun z:Plane=>f (x-z)):=hmf.comp (measurable_const.sub measurable_id)
  rw [integral_map gaussianCoords_measurable.aemeasurable hm.aestronglyMeasurable,
    gaussianProduct_measure_eq ht,integral_withDensity_eq_integral_toReal_smul (gaussianProductPDF_measurable t).ennreal_ofReal (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)]
  apply integral_congr_ae (Eventually.of_forall _)
  intro p
  rw [ENNReal.toReal_ofReal (gaussianProductPDF_nonneg _ _),Complex.real_smul]
def positiveHeat (t:ℝ≥0)(F:Plane→ℝ≥0∞)(x:Plane):ℝ≥0∞:=∫⁻z,F (x-z) ∂planeGaussian t
lemma positiveHeat_measurable (t:ℝ≥0){F:Plane→ℝ≥0∞}(hmF:Measurable F):Measurable (positiveHeat t F):=
  (hmF.comp (measurable_fst.sub measurable_snd)).lintegral_prod_right'
lemma positiveHeat_density {t:ℝ≥0}(ht:t≠0){F:Plane→ℝ≥0∞}(hmF:Measurable F)(x:Plane):
    positiveHeat t F x=∫⁻p:ℝ×ℝ,ENNReal.ofReal (gaussianProductPDF t p)*F (x-gaussianCoords p):=by
  unfold positiveHeat planeGaussian
  have hm:Measurable (fun z:Plane=>F (x-z)):=hmF.comp (measurable_const.sub measurable_id)
  rw [lintegral_map hm gaussianCoords_measurable,gaussianProduct_measure_eq ht]
  have hm':Measurable (fun p:ℝ×ℝ=>F (x-gaussianCoords p)):=hmF.comp (measurable_const.sub gaussianCoords_measurable)
  exact lintegral_withDensity_eq_lintegral_mul _ (gaussianProductPDF_measurable t).ennreal_ofReal hm' 
theorem actual_heat_variance_difference_majorant {u v:ℝ≥0}(hu:0<u)(hv:u≤v){f:Plane→ℂ}(hf:BoundedData volume f)(x:Plane):
    ENNReal.ofReal ‖heatConvolution u f x-heatConvolution v f x‖≤
      ENNReal.ofReal (6*(((v:ℝ)-(u:ℝ))/(u:ℝ)))*positiveHeat (2*v) (fun y=>ENNReal.ofReal ‖f y‖) x:=by
  have hv0:0<v:=hu.trans_le hv
  obtain ⟨hmf,hif,M,hM,hB⟩:=hf
  have hmF:Measurable (fun y:Plane=>ENNReal.ofReal ‖f y‖):=hmf.norm.ennreal_ofReal
  have hI:∀t:ℝ≥0,t≠0→Integrable (fun p:ℝ×ℝ=>(gaussianProductPDF t p:ℂ)*f (x-gaussianCoords p)):=by
    intro t ht
    have hD:Integrable (fun p:ℝ×ℝ=>(gaussianProductPDF t p:ℂ)):= (gaussianProductPDF_integrable ht).ofReal
    simpa only [mul_comm] using hD.bdd_mul (hmf.comp (measurable_const.sub gaussianCoords_measurable)).aestronglyMeasurable ⟨M,fun p=>hB _⟩
  rw [heatConvolution_density hu.ne' hmf,heatConvolution_density hv0.ne' hmf,←integral_sub (hI u hu.ne') (hI v hv0.ne'),
    positiveHeat_density (mul_ne_zero (by norm_num) hv0.ne') hmF,ofReal_norm_eq_enorm]
  have hm:Measurable (fun p:ℝ×ℝ=>ENNReal.ofReal (gaussianProductPDF (2*v) p)*ENNReal.ofReal ‖f (x-gaussianCoords p)‖):=
    (gaussianProductPDF_measurable _).ennreal_ofReal.mul (hmF.comp (measurable_const.sub gaussianCoords_measurable))
  rw [←lintegral_const_mul _ hm]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  apply lintegral_mono
  intro p
  dsimp only
  rw [←ofReal_norm_eq_enorm,show (gaussianProductPDF u p:ℂ)*f (x-gaussianCoords p)-(gaussianProductPDF v p:ℂ)*f (x-gaussianCoords p)=
    ((gaussianProductPDF u p-gaussianProductPDF v p:ℝ):ℂ)*f (x-gaussianCoords p) by push_cast;ring,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,ENNReal.ofReal_mul (abs_nonneg _),←mul_assoc]
  apply mul_le_mul_right'
  rw [←ENNReal.ofReal_mul (mul_nonneg (by norm_num:0≤(6:ℝ)) (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hv)) (by exact_mod_cast hu.le)))]
  apply ENNReal.ofReal_le_ofReal
  unfold gaussianProductPDF
  exact actual_gaussianRadialPDF_difference (by exact_mod_cast hu) (by exact_mod_cast hv) (by positivity)
end
end R324
