import R136.BVLayerEnergy
import R136.BVGradientFromSup
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

def superlevelIndicator {d:ℕ} (u:BVSpace d→ℝ) (t:ℝ) (x:BVSpace d):ℝ:=if t<u x then 1 else 0

lemma layerApprox_tends {d:ℕ} {u:BVSpace d→ℝ} {x:BVSpace d} {t:ℝ}
    (h:Tendsto (fun n=>mollification u n x) atTop (𝓝 (u x))) (hne:u x≠t):
    Tendsto (fun n=>layerApprox u n t x) atTop (𝓝 (superlevelIndicator u t x)):=by
  rcases lt_or_gt_of_ne hne with hl|hl
  · rw [superlevelIndicator,if_neg (not_lt_of_ge hl.le)]
    apply tendsto_const_nhds.congr'
    filter_upwards [h.eventually (Iio_mem_nhds hl)] with n hn
    exact (layerRamp_zero_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn.le) (layerScale_pos n).le)).symm
  · rw [superlevelIndicator,if_pos hl]
    apply tendsto_const_nhds.congr'
    have H:Tendsto (fun n=>t+2*layerScale n) atTop (𝓝 t):=by
      simpa using (tendsto_const_nhds (x:=t)).add ((tendsto_const_nhds (x:=(2:ℝ))).mul layerScale_tends)
    filter_upwards [H.eventually_lt h hl] with n hn
    exact (layerRamp_one_right ((le_div_iff₀ (layerScale_pos n)).mpr (by linarith))).symm

lemma ae_superlevel_nonatom {d:ℕ} {u:BVSpace d→ℝ} (hm:AEMeasurable u volume):
    ∀ᵐ t:ℝ ∂volume,∀ᵐ x:BVSpace d ∂volume,u x≠t:=by
  let U:=hm.mk u
  have hU:Measurable U:=hm.measurable_mk
  have H:∀ᵐ x:BVSpace d ∂volume,∀ᵐ t:ℝ ∂volume,U x≠t:=by
    apply Eventually.of_forall
    intro x
    rw [ae_iff]
    simp
  have H':∀ᵐ t:ℝ ∂volume,∀ᵐ x:BVSpace d ∂volume,U x≠t:=
    (ae_ae_comm (μ:=(volume:Measure (BVSpace d))) (ν:=(volume:Measure ℝ))
      ((measurableSet_eq_fun (hU.comp measurable_fst) measurable_snd).compl)).mp H
  filter_upwards [H'] with t ht
  filter_upwards [ht,hm.ae_eq_mk] with x hx he
  rw [he]
  exact hx

lemma superlevelIndicator_locallyIntegrable {d:ℕ} {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (t:ℝ):LocallyIntegrable (superlevelIndicator u t) volume:=by
  have hm:AEMeasurable (superlevelIndicator u t) volume:=by
    have H:AEMeasurable (({x|t<u x}:Set (BVSpace d)).indicator (fun _=>(1:ℝ))) volume:=
      aemeasurable_const.indicator₀ (nullMeasurableSet_lt aemeasurable_const hu.aestronglyMeasurable.aemeasurable)
    exact H
  apply (locallyIntegrable_const (1:ℝ)).mono hm.aestronglyMeasurable
  exact Eventually.of_forall (fun x=>by unfold superlevelIndicator;split_ifs <;> simp)

lemma layerApprox_test_tends {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    {t:ℝ} (ht:∀ᵐ x ∂volume,u x≠t) (φ:BVSpace d→ℝ)
    (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ) (hK:HasCompactSupport φ) (v:BVSpace d):
    Tendsto (fun n=>∫ x,layerApprox u n t x*fderiv ℝ φ x v) atTop
      (𝓝 (∫ x,superlevelIndicator u t x*fderiv ℝ φ x v)):=by
  have hDerivI:Integrable (fun x=>fderiv ℝ φ x v) volume:=
    ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const).integrable_of_hasCompactSupport (hK.fderiv_apply ℝ v)
  apply tendsto_integral_filter_of_dominated_convergence (fun x=>‖fderiv ℝ φ x v‖)
  · exact Eventually.of_forall fun n=>(layerApprox_smooth hu n t).continuous.aestronglyMeasurable.mul hDerivI.aestronglyMeasurable
  · apply Eventually.of_forall
    intro n
    apply Eventually.of_forall
    intro x
    change ‖layerApprox u n t x*fderiv ℝ φ x v‖≤‖fderiv ℝ φ x v‖
    rw [norm_mul]
    unfold layerApprox
    rw [Real.norm_of_nonneg (layerRamp_bounds _).1]
    exact (mul_le_mul_of_nonneg_right (layerRamp_bounds _).2 (norm_nonneg _)).trans_eq (one_mul _)
  · exact hDerivI.norm
  · filter_upwards [mollification_ae_tends hu,ht] with x hx hxt
    exact (layerApprox_tends hx hxt).mul_const _

lemma layerEnergy_liminf_finite_ae {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u):∀ᵐ t:ℝ ∂volume,liminf (fun n=>layerEnergy u n t) atTop<⊤:=by
  have H:(∫⁻ t:ℝ,liminf (fun n=>layerEnergy u n t) atTop)≤2*G.mass univ:=
    (lintegral_liminf_le (layerEnergy_measurable hu)).trans
      (liminf_le_of_frequently_le' (Eventually.of_forall (layerEnergy_integral_bound hu G)).frequently)
  exact ae_lt_top (Measurable.liminf (layerEnergy_measurable hu)) (H.trans_lt (ENNReal.mul_lt_top (by norm_num) G.finite)).ne

lemma layerApprox_energy_integrable {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (n:ℕ) (t:ℝ):
    Integrable (fun x=>‖fderiv ℝ (layerApprox u n t) x‖) volume:=
  ⟨((layerApprox_smooth hu n t).continuous_fderiv (by norm_num)).norm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_norm _).mpr (by
      simp_rw [Real.norm_of_nonneg (norm_nonneg _),layerApprox_deriv_energy hu]
      exact layerEnergy_finite hu G n t)⟩

/-- Almost every true superlevel set of a finite BV derivative has finite
perimeter, constructed through smooth layer ramps, actual Fatou and genuine
signed Riesz-Markov BV closedness. No coarea equality is assumed. -/
theorem actualBV_superlevel_perimeter_ae {d:ℕ} {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u):
    ∀ᵐ t:ℝ ∂volume,Nonempty (PolarGradient univ (superlevelIndicator u t)):=by
  filter_upwards [layerEnergy_liminf_finite_ae hu G,ae_superlevel_nonatom hu.aestronglyMeasurable.aemeasurable] with t ht htn
  let E:=liminf (fun n=>layerEnergy u n t) atTop
  let C:=E.toReal+1
  have hC:0≤C:=by unfold C;positivity
  have hlt:E<ENNReal.ofReal C:=by
    have HH:ENNReal.ofReal C=E+1:=by
      unfold C
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one,ENNReal.ofReal_toReal ht.ne,ENNReal.ofReal_one]
    rw [HH]
    exact ENNReal.lt_add_right ht.ne one_ne_zero
  have hfreq:∃ᶠ n:ℕ in atTop,layerEnergy u n t<ENNReal.ofReal C:=frequently_lt_of_liminf_lt (by isBoundedDefault) hlt
  have hLoc:=superlevelIndicator_locallyIntegrable hu t
  obtain ⟨H,hH⟩:=actualGradient_of_sup_actions (superlevelIndicator u t) hLoc (fun _=>C) (fun _=>hC) (by
    intro i φ B hB hb
    let v:=EuclideanSpace.single i (1:ℝ)
    have hv:‖v‖=1:=by simp [v]
    change ‖-(∫ x,superlevelIndicator u t x*fderiv ℝ φ.1 x v)‖≤C*B
    rw [norm_neg]
    apply le_of_tendsto_of_frequently (layerApprox_test_tends hu htn φ.1 φ.2.1 φ.2.2 v).norm
    apply hfreq.mono
    intro n hn
    have hSm:=layerApprox_smooth hu n t
    have hEnergy:=layerApprox_energy_integrable hu G n t
    have hEn:(∫ x,‖fderiv ℝ (layerApprox u n t) x‖) ≤ C:=by
      have HH:=ENNReal.toReal_mono ENNReal.ofReal_ne_top hn.le
      rwa [ENNReal.toReal_ofReal hC,←show ENNReal.ofReal (∫ x,‖fderiv ℝ (layerApprox u n t) x‖)=layerEnergy u n t from by
        rw [ofReal_integral_eq_lintegral_ofReal hEnergy (Eventually.of_forall fun _=>norm_nonneg _)]
        simp_rw [layerApprox_deriv_energy hu];rfl,ENNReal.toReal_ofReal (integral_nonneg fun _=>norm_nonneg _)] at HH
    rw [smooth_test_ibp hSm (φ.2.1.of_le (by norm_num)) φ.2.2 v,norm_neg]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _ ≤ ∫ x,B*‖fderiv ℝ (layerApprox u n t) x‖:=by
        apply integral_mono_of_nonneg (Eventually.of_forall fun _=>norm_nonneg _) (hEnergy.const_mul B)
        apply Eventually.of_forall
        intro x
        change ‖fderiv ℝ (layerApprox u n t) x v *φ.1 x‖ ≤ B*‖fderiv ℝ (layerApprox u n t) x‖
        rw [norm_mul]
        have Hderiv:‖fderiv ℝ (layerApprox u n t) x v‖≤‖fderiv ℝ (layerApprox u n t) x‖:=
          (ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [hv,mul_one])
        exact (mul_le_mul Hderiv (show ‖φ.1 x‖≤B from hb x) (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _)
      _ = B*(∫ x,‖fderiv ℝ (layerApprox u n t) x‖):=integral_const_mul _ _
      _ ≤ B*C:=mul_le_mul_of_nonneg_left hEn hB
      _ = C*B:=mul_comm _ _)
  exact ⟨H⟩

end
end R136
