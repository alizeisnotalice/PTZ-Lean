import R136.StepTraceFinite
import R136.ActualWeakAperture
namespace R136
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1200000

def upperTraceBound {d:ℕ} (U b:ℝ≥0∞) (x e y:X d):ℝ≥0∞:=
  if y∈highHalf x e then max U b else U

lemma upperTraceBound_ge {d:ℕ} (U b:ℝ≥0∞) (x e y:X d):
    U≤upperTraceBound U b x e y := by unfold upperTraceBound;split_ifs <;> simp

lemma step_average_le_traceBound {d:ℕ} [Nonempty (Fin d)] {α:ℝ} {a b U:ℝ≥0∞} (hab:a≤b)
    (x y z e:X d) (he:‖e‖=1) {s:ℝ} (hs:0<s) (hzy:dist z y≤α*s)
    (hU:a+(b-a)*capRate α e≤U):
    posBallAvg (stepData a b x e) z s≤upperTraceBound U b x e y := by
  unfold upperTraceBound
  split_ifs with hh
  · exact (step_average_global_bound hab x z e hs).trans (le_max_right _ _)
  · have hh':@inner ℝ _ _ (y-x) e≤0:=le_of_not_gt hh
    exact (step_average_low_bound a b x y z e he hs hh' hzy).trans hU

lemma posAvg_intermediate_error {d:ℕ} [Nonempty (Fin d)] {α:ℝ} (hα:0≤α) (E:X d→ℝ≥0∞)
    (x y z:X d) {r s:ℝ} (hr:0<r) (hrs:r≤s) (hxy:dist y x<r) (hzy:dist z y≤α*s):
    posBallAvg E z s≤ENNReal.ofReal ((2+α)^d)*posBallAvg E x ((2+α)*s) := by
  have hs:0<s:=hr.trans_le hrs
  have hc:0<(2+α)*s:=by positivity
  have hB:ball z s⊆ball x ((2+α)*s):=by
    intro q hq
    change dist q x<(2+α)*s
    have H:=dist_triangle q z x
    have J:=dist_triangle z y x
    nlinarith only [H,J,hxy,hzy,hrs,show dist q z<s from hq]
  have H:=posBallAvg_dilate_compare E hs hc hB
  rwa [show (2+α)*s/s=2+α by field_simp] at H

def localError {d:ℕ} (E:X d→ℝ≥0∞) (x:X d) (α r:ℝ):X d→ℝ≥0∞:=
  (ball x ((2+α)*r)).indicator E

lemma posAvg_small_error {d:ℕ} [Nonempty (Fin d)] {α:ℝ} (hα:0≤α) (E:X d→ℝ≥0∞)
    (x y z:X d) {r s:ℝ} (hs:0<s) (hsr:s<r) (hxy:dist y x<r) (hzy:dist z y≤α*s):
    posBallAvg E z s≤ENNReal.ofReal ((1+α)^d)*posMax 0 (localError E x α r) y := by
  have hB:ball z s⊆ball x ((2+α)*r):=by
    intro q hq
    have H:=dist_triangle q z x
    have J:=dist_triangle z y x
    change dist q x<(2+α)*r
    nlinarith only [H,J,hxy,hzy,hsr,show dist q z<s from hq,mul_le_mul_of_nonneg_left hsr.le hα]
  have hE:posBallAvg E z s=posBallAvg (localError E x α r) z s:=by
    unfold posBallAvg
    congr 1
    apply setLIntegral_congr_fun measurableSet_ball
    exact Eventually.of_forall fun q hq=>(indicator_of_mem (hB hq) E).symm
  rw [hE]
  exact posApertureAvg_le_centered hα _ hs y z hzy

lemma stepError_lintegral_local_finite {d:ℕ} {g:X d→ℝ} (hi:Integrable g volume) (hn:∀ y,0≤g y)
    {a b:ℝ} (ha:0≤a) (hab:a≤b) (x e:X d) (α r:ℝ):
    (∫⁻ y,localError (stepError g a b x e) x α r y)≠⊤ := by
  unfold localError
  rw [lintegral_indicator measurableSet_ball]
  have hG:(∫⁻ y,ENNReal.ofReal (g y))≠⊤:=by
    rw [←ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn)]
    exact ENNReal.ofReal_ne_top
  have hpt(y:X d):stepError g a b x e y≤ENNReal.ofReal b+ENNReal.ofReal (g y):=by
    unfold stepError
    rw [←ENNReal.ofReal_add (ha.trans hab) (hn y)]
    apply ENNReal.ofReal_le_ofReal
    rw [abs_le]
    split_ifs <;> constructor <;> linarith only [hn y,ha,hab]
  have hI:∫⁻ y in ball x ((2+α)*r),ENNReal.ofReal b+ENNReal.ofReal (g y) =
      ENNReal.ofReal b*volume (ball x ((2+α)*r))+(∫⁻ y in ball x ((2+α)*r),ENNReal.ofReal (g y)) := by
    rw [lintegral_add_left measurable_const,setLIntegral_const]
  refine ne_top_of_le_ne_top (b:=ENNReal.ofReal b*volume (ball x ((2+α)*r))+(∫⁻ y,ENNReal.ofReal (g y))) ?_ ?_
  · exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne,hG⟩
  · exact (lintegral_mono hpt).trans (hI.trans_le (add_le_add_left (lintegral_mono' Measure.restrict_le_self le_rfl) _))

theorem step_upper_bad_subset {d:ℕ} [Nonempty (Fin d)] {α a b:ℝ} (hα:0<α) (ha:0≤a) (hab:a≤b)
    {g:X d→ℝ} (hg:Measurable g) (hi:Integrable g volume) (hn:∀ y,0≤g y)
    (x e:X d) (he:‖e‖=1)
    (hE:Tendsto (fun r:ℝ=>posBallAvg (stepError g a b x e) x r) (𝓝[>] 0) (𝓝 0))
    {η:ℝ≥0∞} (hη:0<η) :
    ∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),
      {y:X d|y∈ball x r ∧
        upperTraceBound (posMax α (fun z=>ENNReal.ofReal (g z)) x) (ENNReal.ofReal b) x e y+η
        <posMax α (fun z=>ENNReal.ofReal (g z)) y} ⊆
      {y:X d|η<ENNReal.ofReal ((1+α)^d)*posMax 0 (localError (stepError g a b x e) x α r) y} := by
  let G:=fun z:X d=>ENNReal.ofReal (g z)
  let U:=posMax α G x
  let B:=fun y:X d=>upperTraceBound U (ENNReal.ofReal b) x e y
  let E:=stepError g a b x e
  let P:=stepData (ENNReal.ofReal a) (ENNReal.ofReal b) x e
  let K:=ENNReal.ofReal ((2+α)^d)
  have hKt:K≠⊤:=ENNReal.ofReal_ne_top
  have hL:=step_model_contact_lower hα.le ha hab hg hn x e he hE
  have hUt:U≠⊤:=step_model_finite_value hα.le ha hab hg hi hn x e hE
  have hE':Tendsto (fun s:ℝ=>K*posBallAvg E x ((2+α)*s)) (𝓝[>] 0) (𝓝 0) := by
    have H:=(ENNReal.continuous_const_mul hKt).continuousAt.tendsto.comp (stepError_scaling_tends hE (by positivity:0<2+α))
    simpa using H
  obtain ⟨t,ht0,ht⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hE'.eventually (Iio_mem_nhds hη))
  have hGU:U<U+η:=ENNReal.lt_add_right hUt hη.ne'
  have hS:ContinuousAt (fun r:ℝ=>ENNReal.ofReal ((1+r/(α*t))^d)*U) 0:=
    (ENNReal.continuous_mul_const hUt).continuousAt.comp
      (ENNReal.continuous_ofReal.continuousAt.comp
        ((continuousAt_const.add (continuousAt_id.div_const _)).pow d))
  have hS':∀ᶠ r:ℝ in 𝓝 (0:ℝ),ENNReal.ofReal ((1+r/(α*t))^d)*U<U+η:=
    hS.eventually (Iio_mem_nhds (by simpa using hGU))
  have hR:∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),0<r ∧ r<t:=
    Ioo_mem_nhdsGT ht0
  filter_upwards [hS'.filter_mono nhdsWithin_le_nhds,hR] with r hsR hrR
  intro y hy
  change y∈ball x r ∧ B y+η<posMax α G y at hy
  have hxy:dist y x<r:=hy.1
  change η<ENNReal.ofReal ((1+α)^d)*posMax 0 (localError E x α r) y
  by_contra! hη'
  have hAll:posMax α G y≤B y+η:=by
    unfold posMax posApertureAvg
    apply iSup_le;intro s;apply iSup_le;intro z
    split_ifs with hz
    · by_cases hs:t≤s
      · have H:=large_radius_control hα ht0 hs G x y z hz.2
        have hmono:ENNReal.ofReal ((1+dist y x/(α*t))^d)≤ENNReal.ofReal ((1+r/(α*t))^d) :=by
          apply ENNReal.ofReal_le_ofReal
          have hden:0<α*t:=mul_pos hα ht0
          have hN:0≤1+dist y x/(α*t):=add_nonneg zero_le_one (div_nonneg dist_nonneg hden.le)
          apply pow_le_pow_left₀ hN _ _
          exact add_le_add_left (div_le_div_of_nonneg_right hxy.le hden.le) _
        exact H.trans ((mul_le_mul_right' hmono U).trans (hsR.le.trans (add_le_add_right (upperTraceBound_ge _ _ _ _ _) _)))
      · have hP:posBallAvg P z s≤B y:=step_average_le_traceBound
          (ENNReal.ofReal_le_ofReal hab) x y z e he hz.1 hz.2 hL
        have hG:posBallAvg G z s≤posBallAvg P z s+posBallAvg E z s:=by
          apply (posBallAvg_mono z s (data_le_step_add_error ha hab x e)).trans_eq
          exact posBallAvg_add P E (stepData_measurable _ _ x e) z s
        by_cases hr:r≤s
        · have H:=posAvg_intermediate_error hα.le E x y z hrR.1 hr hxy hz.2
          exact hG.trans (add_le_add hP (H.trans (ht ⟨hz.1,lt_of_not_ge hs⟩).le))
        · exact hG.trans (add_le_add hP ((posAvg_small_error hα.le E x y z hz.1 (lt_of_not_ge hr) hxy hz.2).trans hη'))
    · exact bot_le
  exact (not_lt_of_ge hAll hy.2)

end
end R136
