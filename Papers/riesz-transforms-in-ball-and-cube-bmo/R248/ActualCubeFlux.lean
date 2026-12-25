import R248.ActualWeightedDivergence

/-! Real physical flux and derivatives. The normalized density and numerator
are exactly the actual heat semigroup applied to the uniform cube and its
bounded datum. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1600000

def cubeFlux {d:ℕ} (t:ℝ) (q:R245.HeatSpace d→ℝ) (i:Fin d) (x:R245.HeatSpace d):ℝ:=
    cubeScore t i x*cubePosterior t q x+cubePostD t q i x

def cubeFluxD {d:ℕ} (t:ℝ) (q:R245.HeatSpace d→ℝ) (i:Fin d) (x:R245.HeatSpace d):ℝ:=
    -posteriorCurvature t (x i)*cubePosterior t q x+
      cubeScore t i x*cubePostD t q i x+cubePostD2 t q i i x

theorem cubeFlux_growth {d:ℕ} {t:ℝ} (ht:0<t) (i:Fin d)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤M) (hb:∀ x,|q x|≤M):
    CubeGrowth 1 (cubeFlux t q i):=
    ((cubeScore_growth ht i).mul (cubePosterior_growth ht hq hM hb)).add
      ((cubePostD_growth ht i hq hM hb).mono (by decide))

theorem cubeFluxD_growth {d:ℕ} {t:ℝ} (ht:0<t) (i:Fin d)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤M) (hb:∀ x,|q x|≤M):
    CubeGrowth 1 (cubeFluxD t q i):=by
  have H:=((cubeCurvature_growth ht i).neg.mul (cubePosterior_growth ht hq hM hb)).mono (b:=1) (by decide)
  exact (H.add ((cubeScore_growth ht i).mul (cubePostD_growth ht i hq hM hb))).add
    ((cubePostD2_growth ht i i hq hM hb).mono (by decide))

theorem cubeFlux_coord_deriv {d:ℕ} {t:ℝ} (ht:0<t) (i:Fin d)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤M) (hb:∀ x,|q x|≤M):
    CoordDeriv i (cubeFlux t q i) (cubeFluxD t q i):=by
  intro x
  have hS:=cubeScore_coord_deriv ht x i i
  have hP:=(cubePosterior_coord_deriv ht i hq hM hb) x
  have hD:=(cubePostD_coord_deriv ht i i hq hM hb) x
  have H:=(hS.mul hP).add hD
  simpa only [if_pos rfl,R245.coordLine_zero,cubeFlux,cubeFluxD] using H

theorem cubeNumerator_heat {d:ℕ} {t:ℝ} (ht:0<t) (q:R245.HeatSpace d→ℝ) :
    R245.heatR t (cubeInput q)=(fun x=>cubeDensity t x*cubePosterior t q x):=by
  funext x
  rw [cubePosterior_eq_heat_div ht]
  field_simp [(cubeDensity_pos ht x).ne']; rfl

theorem cubeNumerator_DK {d:ℕ} {t:ℝ} (ht:0<t) (i:Fin d)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤M) (hb:∀ x,|q x|≤M):
    R245.heatR_DK t (cubeInput q) i=(fun x=>cubeDensity t x*cubeFlux t q i x):=by
  have hG:CoordDeriv i (R245.heatR t (cubeInput q)) (R245.heatR_DK t (cubeInput q) i):=
    fun x=>R245.heatR_coord_kernel_deriv t ht (cubeInput_measurable hq) M hM (cubeInput_abs_le hM hb) x i
  rw [cubeNumerator_heat ht] at hG
  have he:=coordDeriv_unique hG (coordDeriv_mul (cubeDensity_coord_deriv ht i) (cubePosterior_coord_deriv ht i hq hM hb))
  rw [he]
  funext x
  unfold cubeFlux
  ring

theorem cubeNumerator_D2 {d:ℕ} {t:ℝ} (ht:0<t) (i:Fin d)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤M) (hb:∀ x,|q x|≤M):
    R245.heatR_D2 t (cubeInput q) i=(fun x=>cubeDensity t x*(cubeScore t i x*cubeFlux t q i x+cubeFluxD t q i x)):=by
  have hG:CoordDeriv i (R245.heatR_DK t (cubeInput q) i) (R245.heatR_D2 t (cubeInput q) i):=
    fun x=>R245.heatR_second_kernel_deriv t ht (cubeInput_measurable hq) M hM (cubeInput_abs_le hM hb) x i
  rw [cubeNumerator_DK ht i hq hM hb] at hG
  have he:=coordDeriv_unique hG (coordDeriv_mul (cubeDensity_coord_deriv ht i) (cubeFlux_coord_deriv ht i hq hM hb))
  rw [he];funext x;ring

theorem cubeUniform_DK {d:ℕ} {t:ℝ} (ht:0<t) (i:Fin d):
    R245.heatR_DK t (cubeUniform (d:=d)) i=(fun x=>cubeDensity t x*cubeScore t i x):=by
  have hb:∀ y:R245.HeatSpace d,|cubeUniform y|≤1:=fun y=>by rw [abs_of_nonneg (cubeUniform_nonneg y)];exact cubeUniform_le_one y
  have hG:CoordDeriv i (R245.heatR t (cubeUniform (d:=d))) (R245.heatR_DK t cubeUniform i):=
    fun x=>R245.heatR_coord_kernel_deriv t ht (cubeUniform_measurable d) 1 zero_le_one hb x i
  have he:(R245.heatR t (cubeUniform (d:=d)))=cubeDensity t:=funext fun x=>cubeDensity_heatR t ht x
  rw [he] at hG
  exact coordDeriv_unique hG (cubeDensity_coord_deriv ht i)

theorem cubeUniform_D2 {d:ℕ} {t:ℝ} (ht:0<t) (i:Fin d):
    R245.heatR_D2 t (cubeUniform (d:=d)) i=(fun x=>cubeDensity t x*(cubeScore t i x^2-posteriorCurvature t (x i))):=by
  have hb:∀ y:R245.HeatSpace d,|cubeUniform y|≤1:=fun y=>by rw [abs_of_nonneg (cubeUniform_nonneg y)];exact cubeUniform_le_one y
  have hG:CoordDeriv i (R245.heatR_DK t (cubeUniform (d:=d)) i) (R245.heatR_D2 t cubeUniform i):=
    fun x=>R245.heatR_second_kernel_deriv t ht (cubeUniform_measurable d) 1 zero_le_one hb x i
  rw [cubeUniform_DK ht i] at hG
  have hS:CoordDeriv i (cubeScore (d:=d) t i) (fun x=> -posteriorCurvature t (x i)):=fun x=>by
    simpa only [if_pos rfl] using cubeScore_coord_deriv ht x i i
  rw [coordDeriv_unique hG (coordDeriv_mul (cubeDensity_coord_deriv ht i) hS)]
  funext x;ring

theorem cubeNumerator_D2_growth {d:ℕ} {t:ℝ} (ht:0<t) (i:Fin d)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤M) (hb:∀ x,|q x|≤M):
    CubeGrowth 2 (fun x=>cubeScore t i x*cubeFlux t q i x+cubeFluxD t q i x):=
    ((cubeScore_growth ht i).mul (cubeFlux_growth ht i hq hM hb)).add
      ((cubeFluxD_growth ht i hq hM hb).mono (by decide))

theorem cubeUniform_D2_growth {d:ℕ} {t:ℝ} (ht:0<t) (i:Fin d):
    CubeGrowth 2 (fun x:R245.HeatSpace d=>cubeScore t i x^2-posteriorCurvature t (x i)):=by
  simpa only [pow_two] using (((cubeScore_growth ht i).mul (cubeScore_growth ht i)).sub
    ((cubeCurvature_growth ht i).mono (by decide)))

theorem cubeNumerator_DK_neg_adjoint {n:ℕ} {t:ℝ} (ht:0<t) (i:Fin (n+1))
    {q:R245.HeatSpace (n+1)→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤M) (hb:∀ x,|q x|≤M) (x:R245.HeatSpace (n+1)):
    R245.heatR_DK t (cubeInput q) i x= -cubeDensity t x*cubeAdjoint t q i x:=by
  rw [cubeNumerator_DK ht i hq hM hb]
  unfold cubeAdjoint cubeFlux
  ring

end
end R248.Actual
