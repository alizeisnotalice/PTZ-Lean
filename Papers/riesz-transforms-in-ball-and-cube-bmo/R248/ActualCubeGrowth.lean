import R248.ActualCubePosteriorDerivatives
import R248.ActualCubeCurvature

/-! A reusable fixed-time polynomial envelope. All weighted products in the
cube integration by parts are controlled by the true product heat density,
not by an integrability hypothesis on the claimed energy. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1000000

def cubePoly {d:ℕ} (x:R245.HeatSpace d):ℝ:=∏ i:Fin d,(1+|x i|)

theorem cubePoly_ge_one {d:ℕ} (x:R245.HeatSpace d):1≤cubePoly x:=by
  unfold cubePoly
  simpa using (Finset.prod_le_prod (s:=Finset.univ) (f:=fun i:Fin d=>(1:ℝ)) (g:=fun i=>1+|x i|) (fun _ _=>zero_le_one) (fun i _=>le_add_of_nonneg_right (abs_nonneg _)))

theorem cubePoly_coordinate {d:ℕ} (x:R245.HeatSpace d) (i:Fin d):1+|x i|≤cubePoly x:=by
  unfold cubePoly
  rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  exact le_mul_of_one_le_left (by positivity) (by simpa using (Finset.prod_le_prod (s:=Finset.univ.erase i) (f:=fun j:Fin d=>(1:ℝ)) (g:=fun j=>1+|x j|) (fun _ _=>zero_le_one) (fun j _=>le_add_of_nonneg_right (abs_nonneg _))))

theorem cubePoly_measurable {d:ℕ}:Measurable (cubePoly (d:=d)):=by
  unfold cubePoly
  exact Finset.measurable_prod _ (fun i _=>measurable_const.add (continuous_abs.measurable.comp (measurable_pi_apply i)))

theorem cubeDensity_fixed_measurable {d:ℕ} (t:ℝ):Measurable (cubeDensity (d:=d) t):=by
  let E:R245.HeatSpace d→ℝ×R245.HeatSpace d:=fun x=>(t,x)
  have hE:Measurable E:=measurable_const.prodMk measurable_id
  simpa only [E,Function.comp_def] using (cubeDensity_joint_measurable d).comp hE

theorem cubePosterior_fixed_measurable {d:ℕ} (t:ℝ) {q:R245.HeatSpace d→ℝ} (hq:Measurable q):Measurable (cubePosterior t q):=by
  let E:R245.HeatSpace d→ℝ×R245.HeatSpace d:=fun x=>(t,x)
  have hE:Measurable E:=measurable_const.prodMk measurable_id
  simpa [E,Function.comp_def] using (cubePosterior_joint_measurable hq).comp hE

theorem cubeCurvature_measurable {d:ℕ} {t:ℝ} (ht:0<t) (i:Fin d):Measurable (fun x:R245.HeatSpace d=>posteriorCurvature t (x i)):=by
  let E:R245.HeatSpace d→ℝ×ℝ:=fun x=>(t,x i)
  have hE:Measurable E:=measurable_const.prodMk (measurable_pi_apply i)
  simpa [E,Function.comp_def,ht] using intervalCurvature_positive_time_measurable.comp hE

theorem cubeScore_measurable {d:ℕ} {t:ℝ} (ht:0<t) (i:Fin d):Measurable (cubeScore (d:=d) t i):=by
  have H:Continuous (intervalScore t):=continuous_iff_continuousAt.mpr fun x=>(intervalScore_hasDerivAt ht x).continuousAt
  exact H.measurable.comp (measurable_pi_apply i)

theorem cubeDensity_poly_integrable {d:ℕ} {t:ℝ} (ht:0<t):
    Integrable (fun x:R245.HeatSpace d=>cubeDensity t x*cubePoly x^2):=by
  have hI:Integrable (fun x:ℝ=>intervalDensity t x*(1+|x|)^2):=by
    have H:=(intervalW_poly_integrable ht).const_mul (1/2:ℝ)
    apply H.congr
    exact Eventually.of_forall fun x=>by dsimp only;rw [intervalW_eq_density];ring
  have hP:Integrable (fun x:R245.HeatSpace d=>∏ i:Fin d,intervalDensity t (x i)*(1+|x i|)^2):=by
    simpa [volume_pi] using (Integrable.fin_nat_prod (fun i:Fin d=>hI))
  apply hP.congr
  exact Eventually.of_forall fun x=>by dsimp only;unfold cubeDensity cubePoly;rw [Finset.prod_mul_distrib,Finset.prod_pow]

def CubeGrowth {d:ℕ} (k:ℕ) (f:R245.HeatSpace d→ℝ):Prop:=
    Measurable f ∧ ∃ C:ℝ,0≤C ∧ ∀ x,|f x|≤C*cubePoly x^k

theorem cubeGrowth_bounded {d:ℕ} {f:R245.HeatSpace d→ℝ} (hf:Measurable f) {M:ℝ} (hM:0≤M) (hb:∀ x,|f x|≤M):CubeGrowth 0 f:=by
  exact ⟨hf,M,hM,fun x=>by simpa using hb x⟩

theorem CubeGrowth.mono {d:ℕ} {a b:ℕ} {f:R245.HeatSpace d→ℝ} (hf:CubeGrowth a f) (hab:a≤b):CubeGrowth b f:=by
  rcases hf with ⟨hM,C,hC,hb⟩
  exact ⟨hM,C,hC,fun x=>(hb x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (cubePoly_ge_one x) hab) hC)⟩

theorem CubeGrowth.add {d:ℕ} {a:ℕ} {f g:R245.HeatSpace d→ℝ} (hf:CubeGrowth a f) (hg:CubeGrowth a g):CubeGrowth a (fun x=>f x+g x):=by
  rcases hf with ⟨hf,C,hC,hfB⟩
  rcases hg with ⟨hg,D,hD,hgB⟩
  refine ⟨hf.add hg,C+D,add_nonneg hC hD,fun x=>?_⟩
  exact (abs_add_le _ _).trans ((add_le_add (hfB x) (hgB x)).trans_eq (by ring))

theorem CubeGrowth.neg {d:ℕ} {a:ℕ} {f:R245.HeatSpace d→ℝ} (hf:CubeGrowth a f):CubeGrowth a (fun x=> -f x):=by
  rcases hf with ⟨hf,C,hC,hfB⟩
  exact ⟨hf.neg,C,hC,fun x=>by simpa using hfB x⟩

theorem CubeGrowth.sub {d:ℕ} {a:ℕ} {f g:R245.HeatSpace d→ℝ} (hf:CubeGrowth a f) (hg:CubeGrowth a g):CubeGrowth a (fun x=>f x-g x):=by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem CubeGrowth.mul {d:ℕ} {a b:ℕ} {f g:R245.HeatSpace d→ℝ} (hf:CubeGrowth a f) (hg:CubeGrowth b g):CubeGrowth (a+b) (fun x=>f x*g x):=by
  rcases hf with ⟨hf,C,hC,hfB⟩
  rcases hg with ⟨hg,D,hD,hgB⟩
  refine ⟨hf.mul hg,C*D,mul_nonneg hC hD,fun x=>?_⟩
  rw [abs_mul]
  refine (mul_le_mul (hfB x) (hgB x) (abs_nonneg _) (mul_nonneg hC (pow_nonneg (le_trans zero_le_one (cubePoly_ge_one x)) _))).trans_eq ?_
  rw [pow_add];ring

theorem CubeGrowth.integrable {d:ℕ} {a:ℕ} {f:R245.HeatSpace d→ℝ} (hf:CubeGrowth a f) (ha:a≤2) {t:ℝ} (ht:0<t):
    Integrable (fun x=>cubeDensity t x*f x):=by
  rcases hf.mono ha with ⟨hf,C,hC,hfB⟩
  apply ((cubeDensity_poly_integrable (d:=d) ht).const_mul C).mono'
  · exact ((cubeDensity_fixed_measurable t).mul hf).aestronglyMeasurable
  · exact Eventually.of_forall fun x=>by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (cubeDensity_pos ht x).le]
      exact (mul_le_mul_of_nonneg_left (hfB x) (cubeDensity_pos ht x).le).trans_eq (by ring)

theorem cubeScore_growth {d:ℕ} {t:ℝ} (ht:0<t) (i:Fin d):CubeGrowth 1 (cubeScore (d:=d) t i):=by
  refine ⟨cubeScore_measurable ht i,1/(2*t),by positivity,fun x=>?_⟩
  have H:=intervalScore_abs_le ht (x i)
  unfold cubeScore
  rw [pow_one]
  exact H.trans (by rw [div_eq_mul_inv,one_div,mul_comm (1+|x i|)];exact mul_le_mul_of_nonneg_left (cubePoly_coordinate x i) (by positivity))

theorem cubeCurvature_growth {d:ℕ} {t:ℝ} (ht:0<t) (i:Fin d):
    CubeGrowth 0 (fun x:R245.HeatSpace d=>posteriorCurvature t (x i)):=by
  apply cubeGrowth_bounded (cubeCurvature_measurable ht i) (M:=1/(2*t)) (by positivity)
  intro x
  rw [abs_of_nonneg (posteriorCurvature_nonneg ht _)]
  exact posteriorCurvature_le ht _

theorem cubePostD_measurable {d:ℕ} (t:ℝ) (i:Fin d)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q):Measurable (cubePostD t q i):=by
  exact ((cubePosterior_fixed_measurable t ((clippedCoord_measurable i).mul hq)).sub
    ((cubePosterior_fixed_measurable t (clippedCoord_measurable i)).mul (cubePosterior_fixed_measurable t hq))).div_const _

theorem cubePostD2_measurable {d:ℕ} (t:ℝ) (i j:Fin d)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q):Measurable (cubePostD2 t q i j):=by
  exact (((cubePostD_measurable t j ((clippedCoord_measurable i).mul hq)).sub
    ((cubePostD_measurable t j (clippedCoord_measurable i)).mul (cubePosterior_fixed_measurable t hq))).sub
    ((cubePosterior_fixed_measurable t (clippedCoord_measurable i)).mul (cubePostD_measurable t j hq))).div_const _

theorem cubePosterior_growth {d:ℕ} {t:ℝ} (ht:0<t)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤M) (hb:∀ x,|q x|≤M):CubeGrowth 0 (cubePosterior t q):=
  cubeGrowth_bounded (cubePosterior_fixed_measurable t hq) hM (fun x=>cubePosterior_abs_le ht x hq hM hb)

theorem cubePostD_growth {d:ℕ} {t:ℝ} (ht:0<t) (i:Fin d)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤M) (hb:∀ x,|q x|≤M):CubeGrowth 0 (cubePostD t q i):=
  cubeGrowth_bounded (cubePostD_measurable t i hq) (by positivity) (cubePostD_abs_le ht i hq hM hb)

theorem cubePostD2_growth {d:ℕ} {t:ℝ} (ht:0<t) (i j:Fin d)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤M) (hb:∀ x,|q x|≤M):CubeGrowth 0 (cubePostD2 t q i j):=
  cubeGrowth_bounded (cubePostD2_measurable t i j hq) (by positivity) (cubePostD2_abs_le ht i j hq hM hb)

end
end R248.Actual
