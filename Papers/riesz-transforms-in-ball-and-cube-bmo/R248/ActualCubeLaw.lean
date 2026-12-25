import R248.ActualCubeDensity
import R248.ActualIntervalCurvatureEnergy

/-! Genuine conditional law of a uniform cube source under normalized
Gaussian heat propagation, factorization at a coordinate, actual
conditional averaging and a scalar Jensen receiver. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 450000

def intervalLaw (t x y:ℝ):ℝ:=R245.heat1 t x y*uniformInterval y/intervalDensity t x

def cubeLaw {d:ℕ} (t:ℝ) (x y:R245.HeatSpace d):ℝ:=
  R245.heatKernel d t x y*cubeUniform y/cubeDensity t x

def cubePosterior {d:ℕ} (t:ℝ) (q:R245.HeatSpace d→ℝ) (x:R245.HeatSpace d):ℝ:=
  ∫ y,cubeLaw t x y*q y

theorem intervalLaw_nonneg {t:ℝ} (ht:0<t) (x y:ℝ):0≤ intervalLaw t x y:=by
  unfold intervalLaw
  exact div_nonneg (mul_nonneg (R245.heat1_nonneg _ _ _) (uniformInterval_nonneg _)) (intervalDensity_pos ht x).le

theorem cubeLaw_nonneg {d:ℕ} {t:ℝ} (ht:0<t) (x y:R245.HeatSpace d):0≤cubeLaw t x y:=by
  unfold cubeLaw
  exact div_nonneg (mul_nonneg (R245.heatKernel_nonneg _ _ _) (cubeUniform_nonneg _)) (cubeDensity_pos ht x).le

theorem intervalLaw_integrable {t:ℝ} (ht:0<t) (x:ℝ):Integrable (intervalLaw t x):=by
  have hM:Measurable (fun y=>R245.heat1 t x y*uniformInterval y):=by
    apply Measurable.mul _ uniformInterval_measurable
    unfold R245.heat1;fun_prop
  have H:Integrable (fun y=>R245.heat1 t x y*uniformInterval y):=by
    apply ((R245.heat1_integrable t x ht).div_const 2).mono' hM.aestronglyMeasurable
    filter_upwards with y
    change ‖R245.heat1 t x y*uniformInterval y‖≤R245.heat1 t x y/2
    rw [Real.norm_of_nonneg (mul_nonneg (R245.heat1_nonneg _ _ _) (uniformInterval_nonneg _)),←mul_one_div]
    exact mul_le_mul_of_nonneg_left (uniformInterval_le _) (R245.heat1_nonneg _ _ _)
  exact H.div_const _

theorem intervalLaw_mass {t:ℝ} (ht:0<t) (x:ℝ):∫ y,intervalLaw t x y=1:=by
  unfold intervalLaw
  rw [integral_div,←intervalDensity_heat_integral,div_self (intervalDensity_pos ht x).ne']

theorem cubeLaw_integrable {d:ℕ} {t:ℝ} (ht:0<t) (x:R245.HeatSpace d):Integrable (cubeLaw t x):=by
  have hM:Measurable (fun y=>R245.heatKernel d t x y*cubeUniform y):=
    (R245.heatKernel_measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).mul (cubeUniform_measurable d)
  have H:Integrable (fun y=>R245.heatKernel d t x y*cubeUniform y):=by
    apply (R245.heatKernel_integrable t x ht).mono' hM.aestronglyMeasurable
    filter_upwards with y
    rw [Real.norm_of_nonneg (mul_nonneg (R245.heatKernel_nonneg _ _ _) (cubeUniform_nonneg _))]
    exact mul_le_of_le_one_right (R245.heatKernel_nonneg _ _ _) (cubeUniform_le_one _)
  exact H.div_const _

theorem cubeLaw_mass {d:ℕ} {t:ℝ} (ht:0<t) (x:R245.HeatSpace d):∫ y,cubeLaw t x y=1:=by
  unfold cubeLaw
  rw [integral_div]
  have H:∫ y,R245.heatKernel d t x y*cubeUniform y=cubeDensity t x:=by
    rw [←cubeDensity_heatR t ht,R245.heatR,if_neg ht.ne']
  rw [H,div_self (cubeDensity_pos ht x).ne']

theorem cubeDensity_joint_measurable (d:ℕ):
    Measurable (fun z:ℝ×R245.HeatSpace d=>cubeDensity z.1 z.2):=by
  have hI:Measurable (fun p:ℝ×ℝ=>intervalDensity p.1 p.2):=by
    have H:(fun p:ℝ×ℝ=>intervalDensity p.1 p.2)=fun p=>intervalW p.1 p.2/2:=funext fun p=>by rw [intervalW_eq_density];ring
    rw [H];exact (intervalW_joint_measurable).div_const _
  let F:Fin d→ℝ×R245.HeatSpace d→ℝ:=fun i z=>intervalDensity z.1 (z.2 i)
  have hF:∀ i,Measurable (F i):=by
    intro i
    let G:ℝ×R245.HeatSpace d→ℝ×ℝ:=fun z=>(z.1,z.2 i)
    have hG:Measurable G:=measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
    simpa only [Function.comp_def,G,F] using hI.comp hG
  change Measurable (fun z=>∏ i:Fin d,F i z)
  exact Finset.measurable_prod _ (fun i _=>hF i)

theorem cubeLaw_joint_measurable (d:ℕ):
    Measurable (fun z:ℝ×R245.HeatSpace d×R245.HeatSpace d=>cubeLaw z.1 z.2.1 z.2.2):=by
  let E:ℝ×R245.HeatSpace d×R245.HeatSpace d→ℝ×R245.HeatSpace d:=fun z=>(z.1,z.2.1)
  have hE:Measurable E:=measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  let Y:ℝ×R245.HeatSpace d×R245.HeatSpace d→R245.HeatSpace d:=fun z=>z.2.2
  have hY:Measurable Y:=measurable_snd.comp measurable_snd
  have hK:Measurable (fun z:ℝ×R245.HeatSpace d×R245.HeatSpace d=>R245.heatKernel d z.1 z.2.1 z.2.2):=R245.heatKernel_measurable
  have H:Measurable (fun z=>R245.heatKernel d z.1 z.2.1 z.2.2*cubeUniform (Y z)/cubeDensity (E z).1 (E z).2):=
    (hK.mul ((cubeUniform_measurable d).comp hY)).div ((cubeDensity_joint_measurable d).comp hE)
  simpa only [cubeLaw,E,Y] using H

theorem cubePosterior_joint_measurable {d:ℕ} {q:R245.HeatSpace d→ℝ} (hq:Measurable q):
    Measurable (fun z:ℝ×R245.HeatSpace d=>cubePosterior z.1 q z.2):=by
  let E:(ℝ×R245.HeatSpace d)×R245.HeatSpace d→ℝ×R245.HeatSpace d×R245.HeatSpace d:=fun z=>(z.1.1,(z.1.2,z.2))
  have hE:Measurable E:=(measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have H0:=((cubeLaw_joint_measurable d).comp hE).mul (hq.comp measurable_snd)
  have H:Measurable (fun z:(ℝ×R245.HeatSpace d)×R245.HeatSpace d=>cubeLaw z.1.1 z.1.2 z.2*q z.2):=by
    simpa only [Function.comp_def,E] using H0
  exact H.stronglyMeasurable.integral_prod_right'.measurable

theorem cubePosterior_integrable_source {d:ℕ} {t:ℝ} (ht:0<t) (x:R245.HeatSpace d)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤M) (hbd:∀ y,|q y|≤M):
    Integrable (fun y=>cubeLaw t x y*q y):=by
  let E:R245.HeatSpace d→ℝ×R245.HeatSpace d×R245.HeatSpace d:=fun y=>(t,(x,y))
  have hE:Measurable E:=measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have hm:Measurable (cubeLaw t x):=by simpa only [E,Function.comp_def] using (cubeLaw_joint_measurable d).comp hE
  apply ((cubeLaw_integrable ht x).const_mul M).mono' (hm.mul hq).aestronglyMeasurable
  filter_upwards with y
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (cubeLaw_nonneg ht x y),mul_comm]
  exact mul_le_mul_of_nonneg_right (hbd _) (cubeLaw_nonneg ht x y)

theorem cubePosterior_abs_le {d:ℕ} {t:ℝ} (ht:0<t) (x:R245.HeatSpace d)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤M) (hbd:∀ y,|q y|≤M):
    |cubePosterior t q x|≤M:=by
  unfold cubePosterior
  rw [←Real.norm_eq_abs]
  calc
    _≤∫ y,M*cubeLaw t x y:=by
      apply norm_integral_le_of_norm_le ((cubeLaw_integrable ht x).const_mul M)
      exact Eventually.of_forall fun y=>by rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (cubeLaw_nonneg ht x y),mul_comm];exact mul_le_mul_of_nonneg_right (hbd _) (cubeLaw_nonneg ht x y)
    _=_:=by rw [integral_const_mul,cubeLaw_mass ht, mul_one]

theorem cubePosterior_eq_heat_div {d:ℕ} {t:ℝ} (ht:0<t) (q:R245.HeatSpace d→ℝ) (x:R245.HeatSpace d):
    cubePosterior t q x=R245.heatR t (fun y=>cubeUniform y*q y) x/cubeDensity t x:=by
  unfold cubePosterior cubeLaw
  rw [R245.heatR,if_neg ht.ne',←integral_div]
  apply integral_congr_ae
  exact Eventually.of_forall fun y=>by ring

def splitCoord {n:ℕ} (i:Fin (n+1)) :
    R245.HeatSpace (n+1) ≃ᵐ ℝ×R245.HeatSpace n:=MeasurableEquiv.piFinSuccAbove (fun _=>ℝ) i

theorem splitCoord_preserving {n:ℕ} (i:Fin (n+1)):MeasurePreserving (splitCoord i) volume
    ((volume:Measure ℝ).prod (volume:Measure (R245.HeatSpace n))):=
  volume_preserving_piFinSuccAbove (fun _=>ℝ) i

theorem splitCoord_symm_same {n:ℕ} (i:Fin (n+1)) (s:ℝ) (v:R245.HeatSpace n):
    (splitCoord i).symm (s,v) i=s:=by
  simp [splitCoord,MeasurableEquiv.piFinSuccAbove_symm_apply]

theorem splitCoord_symm_other {n:ℕ} (i:Fin (n+1)) (s:ℝ) (v:R245.HeatSpace n) (j:Fin n):
    (splitCoord i).symm (s,v) (i.succAbove j)=v j:=by
  simp [splitCoord,MeasurableEquiv.piFinSuccAbove_symm_apply]

theorem cubeUniform_split {n:ℕ} (i:Fin (n+1)) (s:ℝ) (y:R245.HeatSpace n):
    cubeUniform ((splitCoord i).symm (s,y))=uniformInterval s*cubeUniform y:=by
  unfold cubeUniform
  rw [i.prod_univ_succAbove]
  simp only [splitCoord_symm_same,splitCoord_symm_other]

theorem cubeDensity_split {n:ℕ} (i:Fin (n+1)) (t s:ℝ) (x:R245.HeatSpace n):
    cubeDensity t ((splitCoord i).symm (s,x))=intervalDensity t s*cubeDensity t x:=by
  unfold cubeDensity
  rw [i.prod_univ_succAbove]
  simp only [splitCoord_symm_same,splitCoord_symm_other]

theorem cubeKernel_split {n:ℕ} (i:Fin (n+1)) (t s u:ℝ) (x y:R245.HeatSpace n):
    R245.heatKernel (n+1) t ((splitCoord i).symm (s,x)) ((splitCoord i).symm (u,y))=
      R245.heat1 t s u*R245.heatKernel n t x y:=by
  unfold R245.heatKernel
  rw [i.prod_univ_succAbove]
  simp only [splitCoord_symm_same,splitCoord_symm_other]

theorem cubeLaw_split {n:ℕ} (i:Fin (n+1)) (t s u:ℝ) (x y:R245.HeatSpace n):
    cubeLaw t ((splitCoord i).symm (s,x)) ((splitCoord i).symm (u,y))=
      intervalLaw t s u*cubeLaw t x y:=by
  unfold cubeLaw intervalLaw
  rw [cubeKernel_split,cubeDensity_split,cubeUniform_split]
  ring

theorem intervalPosterior_law_eq {t:ℝ} (ht:0<t) (x:ℝ) (q:ℝ→ℝ):
    intervalPosterior t q x=∫ y,intervalLaw t x y*q y:=by
  unfold intervalPosterior intervalHeatReal intervalLaw uniformInterval
  have he:(fun y=>R245.heat1 t x y*intervalI.indicator (fun _=>(1/2:ℝ)) y/intervalDensity t x*q y)=
      intervalI.indicator (fun y=>R245.heat1 t x y*(1/2)/intervalDensity t x*q y):=by
    funext y;by_cases hy:y∈intervalI <;> simp [hy]
  rw [he,integral_indicator (show MeasurableSet intervalI from measurableSet_Icc)]
  simp_rw [oneHeat1_eq,show intervalDensity t x=intervalW t x/2 by rw [intervalW_eq_density];ring]
  have H:(fun y=>intervalPref t*rawGaussian t x y*(1/2)/(intervalW t x/2)*q y)=
      fun y=>(intervalPref t/intervalW t x)*(rawGaussian t x y*q y):=by
    funext y
    field_simp [(intervalW_pos ht x).ne'];ring
  rw [H,integral_const_mul]
  ring

theorem weightedJensen_square {α:Type*} [MeasurableSpace α] {μ:Measure α}
    {p f:α→ℝ} (hp:∀ x,0≤p x) (hpm:∫ x,p x ∂μ=1)
    (hI:Integrable p μ) (h1:Integrable (fun x=>p x*f x) μ)
    (h2:Integrable (fun x=>p x*f x^2) μ):
    (∫ x,p x*f x ∂μ)^2≤∫ x,p x*f x^2 ∂μ:=by
  let m:=∫ x,p x*f x ∂μ
  have he:(∫ x,p x*(f x-m)^2 ∂μ)=
    (∫ x,p x*f x^2 ∂μ)-2*m*m+m^2:=by
    let H:α→ℝ:=fun x=>p x*f x^2-2*m*(p x*f x)
    have hH:Integrable H μ:=h2.sub (h1.const_mul (2*m))
    have he:(fun x=>p x*(f x-m)^2)=(fun x=>H x+m^2*p x):=funext fun x=>by dsimp [H];ring
    rw [he,integral_add hH (hI.const_mul (m^2))]
    unfold H
    rw [integral_sub h2 (h1.const_mul (2*m)),integral_const_mul,integral_const_mul,hpm,mul_one]
  have nonneg:0≤∫ x,p x*(f x-m)^2 ∂μ:=integral_nonneg fun x=>mul_nonneg (hp x) (sq_nonneg _)
  rw [he] at nonneg
  change m^2≤_
  nlinarith

end
end R248.Actual
