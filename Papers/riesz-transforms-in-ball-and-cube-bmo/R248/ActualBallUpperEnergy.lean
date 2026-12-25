import R248.ActualBallUpperSlice
import Mathlib.Analysis.SpecialFunctions.Integrals

/-! Source energy normalization for true arbitrary measurable
ball data and its spherical slice. -/
namespace R248.Actual
open Real MeasureTheory Filter Set Metric
open scoped ENNReal Topology Classical RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 10000

def ballSliceEnergy {d:ℕ} (Q:Space d→Space d) (s:ℝ):ℝ≥0∞:=
  ∫⁻ v:UnitSphere d,ENNReal.ofReal (‖Q (s • v.1)‖^2) ∂sphereProb d

theorem ballSliceEnergy_measurable {d:ℕ} (hd:0<d) {Q:Space d→Space d} (hQ:Measurable Q):
    Measurable (ballSliceEnergy Q):=by
  letI:IsProbabilityMeasure (sphereProb d):=sphereProb_probability hd
  letI:IsFiniteMeasure (sphereProb d):=⟨(sphereProb_univ hd).trans_lt ENNReal.one_lt_top⟩
  letI:SFinite (sphereProb d):=inferInstance
  exact (((hQ.comp (measurable_fst.smul (measurable_subtype_coe.comp measurable_snd))).norm.pow_const (2:ℕ)).ennreal_ofReal).lintegral_prod_right' (ν:=sphereProb d)

theorem ballSlice_actual_L2_ae {d:ℕ} (hd:0<d) {Q:Space d→Space d} (hQ:Measurable Q)
    (hE:Integrable (fun x=>‖Q x‖^2)):
    ∀ᵐ s∂volume.restrict (Ioc (0:ℝ) 1),∃ q:SphereVectorL2 d,
      (∀ᵐ v∂sphereProb d,q v=Q (s • v.1)) ∧ ENNReal.ofReal (‖q‖^2)=ballSliceEnergy Q s:=by
  letI:IsProbabilityMeasure (sphereProb d):=sphereProb_probability hd
  have H:=spherePolar_slice_integrable hd hE
  have H':∀ᵐ s∂volume.restrict (Ioc (0:ℝ) 1),Integrable (fun v:UnitSphere d=>‖Q (s • v.1)‖^2) (sphereProb d):=
    ae_mono (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl) H
  filter_upwards [H'] with s hs
  have hM:MemLp (fun v:UnitSphere d=>Q (s • v.1)) 2 (sphereProb d):=
    (memLp_two_iff_integrable_sq_norm ((hQ.comp (measurable_const.smul measurable_subtype_coe)).aestronglyMeasurable)).mpr hs
  let q:=hM.toLp _
  have hq:∀ᵐ v∂sphereProb d,q v=Q (s • v.1):=hM.coeFn_toLp
  refine ⟨q,hq,?_⟩
  rw [sphereLp_norm_sq,integral_congr_ae (hq.mono fun v hv=>congrArg (fun z:Space d=>‖z‖^2) hv)]
  exact ofReal_integral_eq_lintegral_ofReal hs (Eventually.of_forall fun _=>sq_nonneg _)

theorem unit_ball_radial_weight {d:ℕ} (hd:0<d):
    (∫⁻ s in Ioc (0:ℝ) 1,ENNReal.ofReal (s^(d-1)))=ENNReal.ofReal (1/(d:ℝ)):=by
  have hI:IntegrableOn (fun s:ℝ=>s^(d-1)) (Ioc (0:ℝ) 1):=
    ((continuous_id.pow _).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  rw [←ofReal_integral_eq_lintegral_ofReal hI (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact pow_nonneg hs.1.le _),←intervalIntegral.integral_of_le (by norm_num: (0:ℝ)≤1),integral_pow]
  have H:(d-1)+1=d:=by omega
  rw [H]
  have hdR:0<(d:ℝ):=by positivity
  simp [Nat.ne_of_gt hd]
  exact congrArg (fun x:ℝ=>ENNReal.ofReal x⁻¹) (by exact_mod_cast H)

theorem ballSliceEnergy_integral {d:ℕ} (hd:0<d) {Q:Space d→Space d} (hQ:Measurable Q)
    (hE:Integrable (fun x=>‖Q x‖^2)) (hB:(∫ x,‖Q x‖^2)≤ballVolume d):
    (∫⁻ s in Ioc (0:ℝ) 1,ENNReal.ofReal (s^(d-1))*ballSliceEnergy Q s)≤ENNReal.ofReal (1/(d:ℝ)):=by
  let A:=ENNReal.ofReal (sphereArea d)
  have hA:A≠0:=ENNReal.ofReal_ne_zero_iff.mpr (sphereArea_pos hd)
  have hAt:A≠∞:=ENNReal.ofReal_ne_top
  have H:∫⁻ x,ENNReal.ofReal (‖Q x‖^2)≤ENNReal.ofReal (ballVolume d):=by
    rw [←ofReal_integral_eq_lintegral_ofReal hE (Eventually.of_forall fun _=>sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hB
  have hPolar:=sphere_polar_lintegral_radial_first hd ((hQ.norm.pow_const (2:ℕ)).ennreal_ofReal)
  simp_rw [sphereSurface_lintegral_eq hd,mul_left_comm (ENNReal.ofReal (_^_))] at hPolar
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hPolar
  change (∫⁻ x,ENNReal.ofReal (‖Q x‖^2))=A*(∫⁻ s in Ioi 0,ENNReal.ofReal (s^(d-1))*ballSliceEnergy Q s) at hPolar
  rw [hPolar] at H
  have hId:A*ENNReal.ofReal (1/(d:ℝ))=ENNReal.ofReal (ballVolume d):=by
    unfold A
    rw [←ENNReal.ofReal_mul (sphereArea_pos hd).le,sphereArea_eq_ballVolume hd]
    congr 1
    field_simp [show (d:ℝ)≠0 by positivity]
  rw [←hId] at H
  exact (lintegral_mono_set Ioc_subset_Ioi_self).trans ((ENNReal.mul_le_mul_left hA hAt).mp H)

theorem ballSliceNorm_budget {d:ℕ} (hd:0<d) {Q:Space d→Space d} (hQ:Measurable Q)
    (hE:Integrable (fun x=>‖Q x‖^2)) (hB:(∫ x,‖Q x‖^2)≤ballVolume d):
    (∫⁻ s in Ioc (0:ℝ) 1,ENNReal.ofReal (s^(d-1))*((1+ballSliceEnergy Q s)*(1/2)))≤
      ENNReal.ofReal (1/(d:ℝ)):=by
  let w:=fun s:ℝ=>ENNReal.ofReal (s^(d-1))
  have hw:Measurable w:=(continuous_id.pow _).measurable.ennreal_ofReal
  have hE':Measurable (ballSliceEnergy Q):=ballSliceEnergy_measurable hd hQ
  change (∫⁻ s in Ioc (0:ℝ) 1,w s*((1+ballSliceEnergy Q s)*(1/2)))≤_
  simp_rw [show ∀ s:ℝ,w s*((1+ballSliceEnergy Q s)*(1/2))=(1/2:ℝ≥0∞)*(w s+w s*ballSliceEnergy Q s) from fun s=>by ring]
  rw [lintegral_const_mul' _ _ (by norm_num : (1/2:ℝ≥0∞)≠∞),lintegral_add_right _ (hw.mul hE')]
  change (1/2:ℝ≥0∞)*((∫⁻ s in Ioc (0:ℝ) 1,ENNReal.ofReal (s^(d-1)))+∫⁻ s in Ioc (0:ℝ) 1,w s*ballSliceEnergy Q s)≤_
  rw [unit_ball_radial_weight hd]
  have H:=ballSliceEnergy_integral hd hQ hE hB
  change (∫⁻ s in Ioc (0:ℝ) 1,w s*ballSliceEnergy Q s)≤_ at H
  refine (mul_le_mul_left' (add_le_add_left H _) _).trans_eq ?_
  rw [←two_mul,←mul_assoc]
  rw [show (1/2:ℝ≥0∞)*2=1 from by rw [one_div,ENNReal.inv_mul_cancel (by norm_num) (by norm_num)],one_mul]

end
end R248.Actual
