import R248.ActualIntervalHardyFull

/-! True derivatives of the interval heat numerator and weight, and the
posterior ratio. Used to instantiate weighted integration by parts. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Complex
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1600000

theorem oneInput_heat_eq {t:ℝ} (ht:0<t) (x:ℝ) (q:ℝ→ℂ):
    R245.heatP t (oneInput q) (oneCoord.symm x)=intervalHeat t q x:=by
  rw [R245.heatP,if_neg ht.ne']
  have he:(fun y:R245.HeatSpace 1=>(R245.heatKernel 1 t (oneCoord.symm x) y:ℂ)*oneInput q y)=
      fun y=>(R245.heat1 t x (oneCoord y):ℂ)*(intervalI.indicator q) (oneCoord y):=by
    funext y
    simp only [R245.heatKernel,Fin.prod_univ_one,oneCoord_apply,oneCoord_symm_apply,oneInput]
  rw [he,oneCoord_measurePreserving.integral_comp oneCoord.measurableEmbedding
    (fun y:ℝ=>(R245.heat1 t x y:ℂ)*(intervalI.indicator q) y)]
  unfold intervalHeat
  rw [←integral_indicator (show MeasurableSet intervalI from measurableSet_Icc),←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [oneHeat1_eq]
  by_cases hy:y∈intervalI
  · simp only [indicator_of_mem hy,Complex.ofReal_mul];ring
  · simp [indicator_of_notMem hy]

theorem oneCoord_coordLine (x h:ℝ):
    R245.coordLine (oneCoord.symm x) 0 h=oneCoord.symm (x+h):=by
  funext j
  rw [show j=(0:Fin 1) from Subsingleton.elim _ _,R245.coordLine_same,oneCoord_symm_apply,oneCoord_symm_apply]

theorem intervalHeat_hasDerivAt {t:ℝ} (ht:0<t) {q:ℝ→ℂ} (hq:Measurable q) {M:ℝ}
    (hM:0≤M) (hbd:∀ y,‖q y‖≤M) (x:ℝ):
    HasDerivAt (intervalHeat t q) (intervalHeatGrad t q x) x:=by
  have H:=R245.heatP_actual_coord_deriv t ht (oneInput_integrable hq hM hbd) (oneCoord.symm x) 0
  have he:(fun h=>R245.heatP t (oneInput q) (R245.coordLine (oneCoord.symm x) 0 h))=fun h=>intervalHeat t q (x+h):=by
    funext h;rw [oneCoord_coordLine,oneInput_heat_eq ht]
  rw [he,oneInput_gradient_eq] at H
  have H':=H.scomp_of_eq x ((hasDerivAt_id x).sub_const x) (by simp)
  simpa [Function.comp_def] using H'

def intervalHeatReal (t:ℝ) (q:ℝ→ℝ) (x:ℝ):ℝ:=
  intervalPref t*∫ y in intervalI,rawGaussian t x y*q y
def intervalHeatGradReal (t:ℝ) (q:ℝ→ℝ) (x:ℝ):ℝ:=
  intervalPref t*∫ y in intervalI,((y-x)/(2*t)*rawGaussian t x y)*q y

theorem intervalHeatReal_eq (t x:ℝ) (q:ℝ→ℝ):
    intervalHeat t (fun y=>(q y:ℂ)) x=(intervalHeatReal t q x:ℂ):=by
  unfold intervalHeat intervalHeatReal
  simp only [←Complex.ofReal_mul,integral_complex_ofReal]

theorem intervalHeatGradReal_eq (t x:ℝ) (q:ℝ→ℝ):
    intervalHeatGrad t (fun y=>(q y:ℂ)) x=(intervalHeatGradReal t q x:ℂ):=by
  unfold intervalHeatGrad intervalHeatGradReal
  simp only [←Complex.ofReal_mul,integral_complex_ofReal]

theorem intervalHeatReal_hasDerivAt {t:ℝ} (ht:0<t) {q:ℝ→ℝ} (hq:Measurable q) {M:ℝ}
    (hM:0≤M) (hbd:∀ y,|q y|≤M) (x:ℝ):
    HasDerivAt (intervalHeatReal t q) (intervalHeatGradReal t q x) x:=by
  have H:=intervalHeat_hasDerivAt ht (Complex.measurable_ofReal.comp hq) hM
    (fun y=>by simpa [Complex.norm_real,Real.norm_eq_abs] using hbd y) x
  have Hre:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt x H
  have he:(fun y=>Complex.reCLM (intervalHeat t (fun z=>(q z:ℂ)) y))=intervalHeatReal t q:=by
    funext y;rw [intervalHeatReal_eq];simp
  change HasDerivAt (fun y=>Complex.reCLM (intervalHeat t (fun z=>(q z:ℂ)) y)) (Complex.reCLM (intervalHeatGrad t (fun z=>(q z:ℂ)) x)) x at Hre
  rw [he,intervalHeatGradReal_eq] at Hre
  simpa using Hre

def intervalScore (t x:ℝ):ℝ:=(postMean t x-x)/(2*t)
def intervalW1 (t x:ℝ):ℝ:=intervalW t x*intervalScore t x
def intervalW2 (t x:ℝ):ℝ:=intervalW t x*((intervalScore t x)^2-posteriorCurvature t x)

theorem intervalW_hasDerivAt {t:ℝ} (ht:0<t) (x:ℝ):
    HasDerivAt (intervalW t) (intervalW1 t x) x:=by
  have H:=(postMoment_hasDerivAt ht 0 x).const_mul (intervalPref t)
  convert H using 1
  unfold intervalW1 intervalScore intervalW postMean
  field_simp [(postMoment_zero_pos t x).ne',ht.ne']
  ring

theorem intervalScore_hasDerivAt {t:ℝ} (ht:0<t) (x:ℝ):
    HasDerivAt (intervalScore t) (-posteriorCurvature t x) x:=by
  have H:=((postMean_hasDerivAt ht x).sub (hasDerivAt_id x)).div_const (2*t)
  convert H using 1 <;> try rfl
  unfold posteriorCurvature
  field_simp [ht.ne']
  ring

theorem intervalW1_hasDerivAt {t:ℝ} (ht:0<t) (x:ℝ):
    HasDerivAt (intervalW1 t) (intervalW2 t x) x:=by
  have H:=(intervalW_hasDerivAt ht x).mul (intervalScore_hasDerivAt ht x)
  convert H using 1
  unfold intervalW1 intervalW2
  ring

def intervalPosterior (t:ℝ) (q:ℝ→ℝ) (x:ℝ):ℝ:=intervalHeatReal t q x/intervalW t x
def intervalPosteriorDeriv (t:ℝ) (q:ℝ→ℝ) (x:ℝ):ℝ:=
  intervalHeatGradReal t q x/intervalW t x-intervalScore t x*intervalPosterior t q x

theorem intervalPosterior_hasDerivAt {t:ℝ} (ht:0<t) {q:ℝ→ℝ} (hq:Measurable q) {M:ℝ}
    (hM:0≤M) (hbd:∀ y,|q y|≤M) (x:ℝ):
    HasDerivAt (intervalPosterior t q) (intervalPosteriorDeriv t q x) x:=by
  have H:=(intervalHeatReal_hasDerivAt ht hq hM hbd x).div (intervalW_hasDerivAt ht x) (intervalW_pos ht x).ne'
  convert H using 1
  unfold intervalPosteriorDeriv intervalPosterior intervalW1
  field_simp [(intervalW_pos ht x).ne']
  ring

theorem intervalW1_div (t x:ℝ) (ht:0<t):intervalW1 t x/intervalW t x=intervalScore t x:=by
  unfold intervalW1;field_simp [(intervalW_pos ht x).ne']

theorem intervalW2_ident (t x:ℝ) (ht:0<t):
    (intervalW1 t x)^2/intervalW t x-intervalW2 t x=intervalW t x*posteriorCurvature t x:=by
  unfold intervalW1 intervalW2
  field_simp [(intervalW_pos ht x).ne']
  ring

theorem intervalPosterior_grad_product (t x:ℝ) (ht:0<t) (q:ℝ→ℝ):
    intervalW1 t x*intervalPosterior t q x+intervalW t x*intervalPosteriorDeriv t q x=
      intervalHeatGradReal t q x:=by
  unfold intervalPosteriorDeriv intervalW1
  field_simp [(intervalW_pos ht x).ne']
  ring

end
end R248.Actual
