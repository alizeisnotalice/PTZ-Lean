import R136.PerimeterDensityBounds
import R136.AxialIndicatorLimit
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2000000

def perimeterRescale {d:ℕ} (E:Set (BVSpace d)) (x:BVSpace d) (r:ℝ) (hr:0<r):BVSpace d→ℝ:=
  rescaleDatum (setIndicator E) x r 1 0 hr.ne'

def perimeterRescalePolar {d:ℕ} {E:Set (BVSpace d)} (hE:MeasurableSet E)
    (G:PolarGradient univ (setIndicator E)) (x:BVSpace d) {r:ℝ} (hr:0<r):
    PolarGradient univ (perimeterRescale E x r hr):=
  rescalePolarGradient (setIndicator_localIntegrable hE) G x hr zero_lt_one 0

lemma perimeterRescale_apply {d:ℕ} (E:Set (BVSpace d)) (x:BVSpace d) {r:ℝ} (hr:0<r)
    (y:BVSpace d):perimeterRescale E x r hr y=setIndicator E (rescaleHomeo x r hr.ne' y):=by
  simp [perimeterRescale,rescaleDatum]

lemma perimeterRescale_values {d:ℕ} (E:Set (BVSpace d)) (x:BVSpace d) {r:ℝ} (hr:0<r) (y:BVSpace d):
    perimeterRescale E x r hr y=0∨perimeterRescale E x r hr y=1:=by
  rw [perimeterRescale_apply]
  unfold setIndicator
  by_cases hy:(rescaleHomeo x r hr.ne' y)∈E <;> simp [hy]

lemma perimeterRescale_locallyIntegrable {d:ℕ} {E:Set (BVSpace d)} (hE:MeasurableSet E)
    (x:BVSpace d) {r:ℝ} (hr:0<r):LocallyIntegrable (perimeterRescale E x r hr) volume:=
  rescaleDatum_locallyIntegrable (setIndicator_localIntegrable hE) x hr 1 0

lemma integral_indicator_ball {d:ℕ} {E:Set (BVSpace d)} (hE:MeasurableSet E)
    (x:BVSpace d) (r:ℝ):(∫ y in ball x r,setIndicator E y)=perimeterVolume E x r:=by
  unfold setIndicator perimeterVolume
  rw [integral_indicator hE,integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ,Measure.restrict_apply hE,mul_one]

lemma perimeterRescale_integral_ball {d:ℕ} {E:Set (BVSpace d)} (hE:MeasurableSet E)
    (x:BVSpace d) {r:ℝ} (hr:0<r) (s:ℝ):
    (∫ y in ball (0:BVSpace d) s,perimeterRescale E x r hr y)=(r^d)⁻¹*perimeterVolume E x (r*s):=by
  simp_rw [perimeterRescale_apply]
  rw [affine_ball_integral x 0 hr s (setIndicator E),rescaleHomeo_apply,smul_zero,add_zero,integral_indicator_ball hE]

lemma perimeterRescale_complement_integral_ball {d:ℕ} {E:Set (BVSpace d)} (hE:MeasurableSet E)
    (x:BVSpace d) {r:ℝ} (hr:0<r) (s:ℝ):
    (∫ y in ball (0:BVSpace d) s,1-perimeterRescale E x r hr y)=(r^d)⁻¹*perimeterVolume Eᶜ x (r*s):=by
  simp_rw [perimeterRescale_apply,←setIndicator_complement,←perimeterRescale_apply Eᶜ x hr]
  exact perimeterRescale_integral_ball hE.compl x hr s

lemma perimeterRescale_mass_ball {d:ℕ} {E:Set (BVSpace d)} (hE:MeasurableSet E)
    (G:PolarGradient univ (setIndicator E)) (x:BVSpace d) {r:ℝ} (hr:0<r) (s:ℝ):
    (perimeterRescalePolar hE G x hr).mass (ball 0 s)=
      ENNReal.ofReal (r/r^d)*G.mass (ball x (r*s)):=by
  unfold perimeterRescalePolar
  rw [rescalePolarGradient_mass _ _ _ hr zero_lt_one 0 measurableSet_ball,
    rescaleHomeo_ball_image x 0 hr s,rescaleHomeo_apply,smul_zero,add_zero,mul_one]

lemma perimeterRescale_mass_uniform {d:ℕ} (hd:2≤d) {E:Set (BVSpace d)} (hE:MeasurableSet E)
    (G:PolarGradient univ (setIndicator E)) (x:BVSpace d) {r s:ℝ} (hr:0<r) (hs:0<s)
    (hM:(G.mass (closedBall x (r*s))).toReal≤perimeterUpperMassC d*(r*s)^(d-1)):
    (perimeterRescalePolar hE G x hr).mass (ball 0 s)≤ENNReal.ofReal (perimeterUpperMassC d*s^(d-1)):=by
  have hFin:G.mass (closedBall x (r*s))≠⊤:=((measure_mono (subset_univ _)).trans_lt G.finite).ne
  have hN:0≤perimeterUpperMassC d:= (perimeterUpperMassC_pos hd).le
  rw [perimeterRescale_mass_ball hE G x hr s]
  refine (mul_le_mul_left' (measure_mono ball_subset_closedBall) _).trans ?_
  rw [←ENNReal.ofReal_toReal hFin,←ENNReal.ofReal_mul (by positivity:r/r^d≥0)]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_left hM (by positivity:r/r^d≥0)).trans_eq ?_
  have hd0:d≠0:=by omega
  obtain ⟨n,hn⟩:=Nat.exists_eq_succ_of_ne_zero hd0
  rw [hn,Nat.succ_sub_one,mul_pow,pow_succ]
  field_simp [hr.ne']
  ring

lemma perimeterRescale_polar_error {d:ℕ} {E:Set (BVSpace d)} (hE:MeasurableSet E)
    (G:PolarGradient univ (setIndicator E)) (x e:BVSpace d) {r:ℝ} (hr:0<r) (s:ℝ):
    (∫ y in ball (0:BVSpace d) s,‖(perimeterRescalePolar hE G x hr).polar y-e‖ ∂(perimeterRescalePolar hE G x hr).mass)=
      (r/r^d)*(∫ y in ball x (r*s),‖G.polar y-e‖ ∂G.mass):=by
  let T:=rescaleHomeo x r hr.ne'
  let H:=perimeterRescalePolar hE G x hr
  let F:=fun y:BVSpace d=>‖G.polar y-e‖
  rw [←integral_indicator measurableSet_ball]
  change (∫ y,(ball (0:BVSpace d) s).indicator (fun y=>F (T y)) y ∂
    ((ENNReal.ofReal (r/(r^d*1))) • Measure.map T.symm G.mass))=_
  rw [mul_one,integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal (by positivity:r/r^d≥0)]
  congr 1
  have hMap:=integral_map_equiv (μ:=G.mass) T.symm.toMeasurableEquiv
    ((ball (0:BVSpace d) s).indicator (fun y=>F (T y)))
  change (∫ y,(ball (0:BVSpace d) s).indicator (fun y=>F (T y)) y ∂Measure.map T.symm.toMeasurableEquiv G.mass)=_
  rw [hMap,←integral_indicator measurableSet_ball]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  change (ball (0:BVSpace d) s).indicator (fun y=>F (T y)) (T.symm y)=(ball x (r*s)).indicator F y
  have hEq:T.symm y∈ball (0:BVSpace d) s↔y∈ball x (r*s):=by
    have Himg:T '' ball (0:BVSpace d) s=ball x (r*s):=by
      unfold T
      rw [rescaleHomeo_ball_image x 0 hr s,rescaleHomeo_apply,smul_zero,add_zero]
    rw [←Himg]
    exact ⟨fun h=>⟨T.symm y,h,T.apply_symm_apply y⟩,fun ⟨z,hz,hEq⟩=>by rwa [←hEq,T.symm_apply_apply]⟩
  by_cases hy:y∈ball x (r*s)
  · rw [indicator_of_mem hy,indicator_of_mem (hEq.mpr hy),T.apply_symm_apply]
  · rw [indicator_of_notMem hy,indicator_of_notMem (fun h=>hy (hEq.mp h))]

theorem actual_polar_ratio_ae {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ}
    (G:PolarGradient univ u):
    ∀ᵐ x ∂G.mass,
      Tendsto (fun r:ℝ=>(∫⁻ y in closedBall x r,ENNReal.ofReal ‖G.polar y-G.polar x‖ ∂G.mass)/
        G.mass (closedBall x r)) (𝓝[>] 0) (𝓝 0):=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have H:=VitaliFamily.ae_tendsto_lintegral_enorm_sub_div_of_integrable
    (Besicovitch.vitaliFamily G.mass) (polarGradient_integrable G)
  filter_upwards [H] with x hx
  simpa only [ofReal_norm_eq_enorm] using hx.comp (Besicovitch.tendsto_filterAt G.mass x)

end
end R136
