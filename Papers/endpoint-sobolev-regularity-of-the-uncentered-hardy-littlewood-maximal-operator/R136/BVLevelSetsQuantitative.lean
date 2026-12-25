import R136.BVLevelSets
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

lemma layerEnergy_liminf_integral_bound {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u):
    (∫⁻ t:ℝ,liminf (fun n=>layerEnergy u n t) atTop)≤2*G.mass univ:=
  (lintegral_liminf_le (layerEnergy_measurable hu)).trans
    (liminf_le_of_frequently_le' (Eventually.of_forall (layerEnergy_integral_bound hu G)).frequently)

theorem actualBV_superlevel_perimeter_bound {d:ℕ} {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) (t:ℝ)
    (ht:liminf (fun n=>layerEnergy u n t) atTop<⊤) (htn:∀ᵐ x ∂volume,u x≠t)
    {δ:ℝ} (hδ:0<δ):
    ∃ H:PolarGradient univ (superlevelIndicator u t),
      H.mass univ≤ENNReal.ofReal (3*(d:ℝ)*((liminf (fun n=>layerEnergy u n t) atTop).toReal+δ)):=by
  let E:=liminf (fun n=>layerEnergy u n t) atTop
  let C:=E.toReal+δ
  have hC:0≤C:=by unfold C;positivity
  have hlt:E<ENNReal.ofReal C:=by
    have HH:ENNReal.ofReal C=E+ENNReal.ofReal δ:=by
      unfold C
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hδ.le,ENNReal.ofReal_toReal ht.ne]
    rw [HH]
    exact ENNReal.lt_add_right ht.ne (ENNReal.ofReal_pos.mpr hδ).ne'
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
  refine ⟨H,hH.trans_eq ?_⟩
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [show (d:ℝ≥0∞)=ENNReal.ofReal (d:ℝ) by simp,←ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end
end R136
