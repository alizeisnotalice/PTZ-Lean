import R248.ActualCoordinateIBP
import R245.ActualBoundedCore

/-! Actual cube posterior coordinate derivatives from conditional
covariance. Clipping the coordinate outside the cube does not change
the source law, making all derivative inputs globally bounded. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1400000

def clippedCoord {d:ℕ} (i:Fin d) (y:R245.HeatSpace d):ℝ:=max (-1) (min 1 (y i))

theorem clippedCoord_measurable {d:ℕ} (i:Fin d):Measurable (clippedCoord i):=by
  unfold clippedCoord
  exact measurable_const.max (measurable_const.min (measurable_pi_apply i))

theorem clippedCoord_abs_le_one {d:ℕ} (i:Fin d) (y:R245.HeatSpace d):|clippedCoord i y|≤1:=by
  unfold clippedCoord
  exact abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem clippedCoord_eq_on_cube {d:ℕ} (i:Fin d) {y:R245.HeatSpace d} (hy:y∈unitCube d):
    clippedCoord i y=y i:=by
  have H:=hy i
  unfold clippedCoord
  rw [min_eq_right H.2,max_eq_right H.1]

def cubeInput {d:ℕ} (q:R245.HeatSpace d→ℝ) (y:R245.HeatSpace d):ℝ:=cubeUniform y*q y

theorem cubeInput_measurable {d:ℕ} {q:R245.HeatSpace d→ℝ} (hq:Measurable q):Measurable (cubeInput q):=
  (cubeUniform_measurable d).mul hq

theorem cubeInput_abs_le {d:ℕ} {q:R245.HeatSpace d→ℝ} {M:ℝ} (hM:0≤M) (hb:∀ y,|q y|≤M):
    ∀ y,|cubeInput q y|≤M:=by
  intro y
  unfold cubeInput
  rw [abs_mul,abs_of_nonneg (cubeUniform_nonneg _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (cubeUniform_le_one _)).trans (hb y)

theorem cubeInput_clip {d:ℕ} (i:Fin d) (q:R245.HeatSpace d→ℝ) (y:R245.HeatSpace d):
    cubeInput (fun y=>clippedCoord i y*q y) y=y i*cubeInput q y:=by
  unfold cubeInput
  dsimp only
  by_cases hy:y∈unitCube d
  · rw [clippedCoord_eq_on_cube i hy];ring
  · rw [cubeUniform_indicator,indicator_of_notMem hy];ring

theorem cubeInput_coord_heat_deriv {d:ℕ} {t:ℝ} (ht:0<t) (i:Fin d)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤M) (hb:∀ y,|q y|≤M)
    (x:R245.HeatSpace d):
    R245.heatR_DK t (cubeInput q) i x=
      (R245.heatR t (cubeInput (fun y=>clippedCoord i y*q y)) x-x i*R245.heatR t (cubeInput q) x)/(2*t):=by
  unfold R245.heatR_DK R245.heatDK
  simp only [R245.heatR,if_neg ht.ne']
  have hqB:=cubeInput_abs_le hM hb
  have hqiB:∀ y,|clippedCoord i y*q y|≤M:=fun y=>by rw [abs_mul];exact (mul_le_of_le_one_left (abs_nonneg _) (clippedCoord_abs_le_one _ _)).trans (hb y)
  have hI:=R245.heatR_bounded_integrable t ht (cubeInput_measurable hq) M hM hqB x
  have hI2:=R245.heatR_bounded_integrable t ht (cubeInput_measurable ((clippedCoord_measurable i).mul hq)) M hM
    (cubeInput_abs_le hM hqiB) x
  rw [←integral_const_mul (x i),←integral_sub hI2 (hI.const_mul _),←integral_div]
  apply integral_congr_ae
  exact Eventually.of_forall fun y=>by dsimp only;rw [cubeInput_clip];ring

theorem cubeInput_heat_measurable {d:ℕ} {q:R245.HeatSpace d→ℝ} (hq:Measurable q) (t:ℝ):
    Measurable (R245.heatR t (cubeInput q)):=by
  by_cases h:t=0
  · subst t
    have he:(R245.heatR 0 (cubeInput q))=cubeInput q:=funext fun x=>by simp [R245.heatR]
    rw [he];exact cubeInput_measurable hq
  · have hK:Measurable (fun z:R245.HeatSpace d×R245.HeatSpace d=>R245.heatKernel d t z.1 z.2*cubeInput q z.2):=
      ((R245.heatKernel_measurable.comp (measurable_const.prodMk measurable_id)).mul ((cubeInput_measurable hq).comp measurable_snd))
    have he:(R245.heatR t (cubeInput q))=fun x=>∫ y,R245.heatKernel d t x y*cubeInput q y:=funext fun x=>by simp [R245.heatR,h]
    rw [he]
    exact (hK.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable

theorem cubeDensity_coord_deriv {d:ℕ} {t:ℝ} (ht:0<t) (i:Fin d):
    CoordDeriv i (cubeDensity t) (fun x=>cubeDensity t x*cubeScore t i x):=by
  intro x
  have H:=(cubeDensity_log_coord_deriv ht x i).exp
  have he:∀ h:ℝ,Real.exp (Real.log (cubeDensity t (R245.coordLine x i h)))=cubeDensity t (R245.coordLine x i h):=
    fun h=>Real.exp_log (cubeDensity_pos ht _)
  simp_rw [he] at H
  simpa [R245.coordLine_zero] using H

theorem cubePosterior_coordinate_mean {d:ℕ} {t:ℝ} (ht:0<t) (i:Fin d) (x:R245.HeatSpace d):
    cubePosterior t (clippedCoord i) x=postMean t (x i):=by
  let g:R245.HeatSpace d→ℝ:=cubeInput (fun _=>1)
  have hg:g=(cubeUniform (d:=d)):=by funext y;unfold g cubeInput;ring
  have hG:CoordDeriv i (R245.heatR t g) (R245.heatR_DK t g i):=
    fun x=>R245.heatR_coord_kernel_deriv t ht (cubeInput_measurable measurable_const) 1 zero_le_one
      (cubeInput_abs_le (by norm_num) (fun _=>by norm_num)) x i
  have hG1:(R245.heatR t g)=cubeDensity t:=funext fun y=>by rw [hg,cubeDensity_heatR t ht]
  rw [hG1] at hG
  have he:=congrFun (coordDeriv_unique hG (cubeDensity_coord_deriv ht i)) x
  have H:=cubeInput_coord_heat_deriv ht i (q:=fun _=>1) (M:=1) measurable_const zero_le_one (fun _=>by norm_num) x
  change R245.heatR_DK t g i x=(R245.heatR t (cubeInput (fun y=>clippedCoord i y*1)) x-x i*R245.heatR t g x)/(2*t) at H
  rw [he,hG1] at H
  simp_rw [mul_one] at H
  rw [cubePosterior_eq_heat_div ht]
  unfold cubeInput at H
  have hp:=cubeDensity_pos ht x
  unfold cubeScore intervalScore at H
  field_simp [ht.ne'] at H
  apply (div_eq_iff hp.ne').mpr
  ring_nf at H ⊢
  linarith

def cubePostD {d:ℕ} (t:ℝ) (q:R245.HeatSpace d→ℝ) (i:Fin d) (x:R245.HeatSpace d):ℝ:=
    (cubePosterior t (fun y=>clippedCoord i y*q y) x-
      cubePosterior t (clippedCoord i) x*cubePosterior t q x)/(2*t)

theorem cubePosterior_coord_deriv {d:ℕ} {t:ℝ} (ht:0<t) (i:Fin d)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤M) (hb:∀ y,|q y|≤M):
    CoordDeriv i (cubePosterior t q) (cubePostD t q i):=by
  have hG:CoordDeriv i (R245.heatR t (cubeInput q)) (R245.heatR_DK t (cubeInput q) i):=
    fun x=>R245.heatR_coord_kernel_deriv t ht (cubeInput_measurable hq) M hM (cubeInput_abs_le hM hb) x i
  have hd:=coordDeriv_div hG (cubeDensity_coord_deriv ht i) (fun x=>(cubeDensity_pos ht x).ne')
  have he:(fun x=>R245.heatR t (cubeInput q) x/cubeDensity t x)=cubePosterior t q:=funext fun x=>(cubePosterior_eq_heat_div ht q x).symm
  rw [he] at hd
  intro x
  have H:=hd x
  convert H using 1
  dsimp only
  rw [cubeInput_coord_heat_deriv ht i hq hM hb,cubePostD,cubePosterior_eq_heat_div ht,
    cubePosterior_coordinate_mean ht]
  rw [cubePosterior_eq_heat_div ht q]
  unfold cubeScore intervalScore cubeInput
  field_simp [ht.ne',(cubeDensity_pos ht x).ne']
  ring

def cubePostD2 {d:ℕ} (t:ℝ) (q:R245.HeatSpace d→ℝ) (i j:Fin d) (x:R245.HeatSpace d):ℝ:=
    (cubePostD t (fun y=>clippedCoord i y*q y) j x -
      cubePostD t (clippedCoord i) j x*cubePosterior t q x -
      cubePosterior t (clippedCoord i) x*cubePostD t q j x)/(2*t)

theorem cubePostD_coord_deriv {d:ℕ} {t:ℝ} (ht:0<t) (i j:Fin d)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤M) (hb:∀ y,|q y|≤M):
    CoordDeriv j (cubePostD t q i) (cubePostD2 t q i j):=by
  have hqiB:∀ y,|clippedCoord i y*q y|≤M:=fun y=>by rw [abs_mul];exact (mul_le_of_le_one_left (abs_nonneg _) (clippedCoord_abs_le_one _ _)).trans (hb y)
  have H1:=cubePosterior_coord_deriv ht j ((clippedCoord_measurable i).mul hq) hM hqiB
  have H2:=cubePosterior_coord_deriv ht j (clippedCoord_measurable i) zero_le_one (clippedCoord_abs_le_one i)
  have H3:=cubePosterior_coord_deriv ht j hq hM hb
  intro x
  have H:=((coordDeriv_sub H1 (coordDeriv_mul H2 H3)) x).div_const (2*t)
  convert H using 1
  dsimp [cubePostD2]
  ring

theorem cubePostD2_symmetric {d:ℕ} (t:ℝ) (i j:Fin d) (q:R245.HeatSpace d→ℝ) (x:R245.HeatSpace d):
    cubePostD2 t q i j x=cubePostD2 t q j i x:=by
  unfold cubePostD2 cubePostD
  rw [show (fun y:R245.HeatSpace d=>clippedCoord j y*(clippedCoord i y*q y))=
    (fun y=>clippedCoord i y*(clippedCoord j y*q y)) by funext y;ring,
    show (fun y:R245.HeatSpace d=>clippedCoord j y*clippedCoord i y)=
    (fun y=>clippedCoord i y*clippedCoord j y) by funext y;ring]
  ring

theorem cubePostD_abs_le {d:ℕ} {t:ℝ} (ht:0<t) (i:Fin d)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤M) (hb:∀ y,|q y|≤M) (x:R245.HeatSpace d):
    |cubePostD t q i x|≤M/t:=by
  have hqiB:∀ y,|clippedCoord i y*q y|≤M:=fun y=>by rw [abs_mul];exact (mul_le_of_le_one_left (abs_nonneg _) (clippedCoord_abs_le_one _ _)).trans (hb y)
  have h1:=cubePosterior_abs_le ht x ((clippedCoord_measurable i).mul hq) hM hqiB
  have h2:=cubePosterior_abs_le ht x (clippedCoord_measurable i) zero_le_one (clippedCoord_abs_le_one i)
  have h3:=cubePosterior_abs_le ht x hq hM hb
  unfold cubePostD
  rw [abs_div,abs_of_pos (show 0<2*t by positivity)]
  have H:=abs_sub (cubePosterior t (fun y=>clippedCoord i y*q y) x)
    (cubePosterior t (clippedCoord i) x*cubePosterior t q x)
  rw [abs_mul] at H
  apply (div_le_div_of_nonneg_right (H.trans (add_le_add h1 (mul_le_mul h2 h3 (abs_nonneg _) zero_le_one))) (by positivity)).trans_eq
  ring

theorem cubePostD2_abs_le {d:ℕ} {t:ℝ} (ht:0<t) (i j:Fin d)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤M) (hb:∀ y,|q y|≤M) (x:R245.HeatSpace d):
    |cubePostD2 t q i j x|≤3*M/(2*t^2):=by
  have hqiB:∀ y,|clippedCoord i y*q y|≤M:=fun y=>by rw [abs_mul];exact (mul_le_of_le_one_left (abs_nonneg _) (clippedCoord_abs_le_one _ _)).trans (hb y)
  have H1:=cubePostD_abs_le ht j ((clippedCoord_measurable i).mul hq) hM hqiB x
  have H2:=cubePostD_abs_le ht j (clippedCoord_measurable i) zero_le_one (clippedCoord_abs_le_one i) x
  have H3:=cubePostD_abs_le ht j hq hM hb x
  have H4:=cubePosterior_abs_le ht x hq hM hb
  have H5:=cubePosterior_abs_le ht x (clippedCoord_measurable i) zero_le_one (clippedCoord_abs_le_one i)
  unfold cubePostD2
  rw [abs_div,abs_of_pos (show 0<2*t by positivity)]
  have H:=abs_sub (cubePostD t (fun y=>clippedCoord i y*q y) j x -
      cubePostD t (clippedCoord i) j x*cubePosterior t q x)
    (cubePosterior t (clippedCoord i) x*cubePostD t q j x)
  have H':|cubePostD t (fun y=>clippedCoord i y*q y) j x -cubePostD t (clippedCoord i) j x*cubePosterior t q x|≤
      M/t+(1/t)*M:=by
    apply (abs_sub _ _).trans
    rw [abs_mul]
    exact add_le_add H1 (mul_le_mul H2 H4 (abs_nonneg _) (by positivity))
  have H'':|cubePosterior t (clippedCoord i) x*cubePostD t q j x|≤1*(M/t):=by rw [abs_mul];exact mul_le_mul H5 H3 (abs_nonneg _) zero_le_one
  apply (div_le_div_of_nonneg_right (H.trans (add_le_add H' H'')) (by positivity)).trans_eq
  ring

end
end R248.Actual
