import R263.ActualKernel
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

namespace R263
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1300000

abbrev ESpace (d:ℕ) := EuclideanSpace ℝ (Fin d)

def ballVolume (d:ℕ) : ℝ≥0∞ := volume (Metric.ball (0:ESpace d) 1)

lemma ballVolume_pos {d:ℕ} (hd:0<d):0<ballVolume d := by
  letI:Nonempty (Fin d):=⟨⟨0,hd⟩⟩
  unfold ballVolume
  rw [EuclideanSpace.volume_ball (Fin d)]
  simp only [ENNReal.ofReal_one,one_pow,one_mul,Fintype.card_fin]
  exact ENNReal.ofReal_pos.mpr (div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) _) (Real.Gamma_pos_of_pos (by positivity)))
lemma ballVolume_ne_top (d:ℕ):ballVolume d≠⊤ := measure_ball_lt_top.ne

lemma radius_eq_euclidean {d:ℕ} (x:ESpace d):
    radius ((EuclideanSpace.measurableEquiv (Fin d)) x)=‖x‖ := by
  rw [EuclideanSpace.norm_eq]
  unfold radius R245.radiusSq
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Real.norm_eq_abs,sq_abs]
  rfl

lemma radial_integral_euclidean {d:ℕ} (hd:0<d) (f:ℝ→ℝ≥0∞) (hf:Measurable f):
    (∫⁻ x:ESpace d,f ‖x‖) =
      (d:ℝ≥0∞)*ballVolume d*(∫⁻ r in Ioi (0:ℝ),ENNReal.ofReal (r^(d-1))*f r) := by
  letI:Nonempty (Fin d):=⟨⟨0,hd⟩⟩
  have hdim:Module.finrank ℝ (ESpace d)=d:=by simp [finrank_euclideanSpace]
  let μ:Measure (ESpace d):=volume
  have hSphere:MeasurePreserving (homeomorphUnitSphereProd (ESpace d))
      (μ.comap Subtype.val) (μ.toSphere.prod (Measure.volumeIoiPow (d-1))) := by
    simpa only [hdim] using μ.measurePreserving_homeomorphUnitSphereProd
  calc
    _ = ∫⁻ x:({(0:ESpace d)}ᶜ:Set (ESpace d)),f ‖x.1‖ ∂μ.comap Subtype.val := by
      rw [lintegral_subtype_comap (μ:=μ) (measurableSet_singleton (0:ESpace d)).compl (fun x:ESpace d=>f ‖x‖)]
      rw [restrict_compl_singleton]
    _ = ∫⁻ z:Metric.sphere (0:ESpace d) 1 × Ioi (0:ℝ), f z.2.1
          ∂μ.toSphere.prod (Measure.volumeIoiPow (d-1)) := by
      have hm:Measurable (fun z:Metric.sphere (0:ESpace d) 1 × Ioi (0:ℝ)=>f z.2.1) :=
        hf.comp (measurable_subtype_coe.comp measurable_snd)
      exact hSphere.lintegral_comp hm
    _ = μ.toSphere univ*(∫⁻ r:Ioi (0:ℝ),f r.1 ∂Measure.volumeIoiPow (d-1)) := by
      have hm:Measurable (fun z:Metric.sphere (0:ESpace d) 1 × Ioi (0:ℝ)=>f z.2.1) :=
        hf.comp (measurable_subtype_coe.comp measurable_snd)
      rw [lintegral_prod _ hm.aemeasurable]
      change (∫⁻ _x:Metric.sphere (0:ESpace d) 1,(∫⁻ r:Ioi (0:ℝ),f r.1 ∂Measure.volumeIoiPow (d-1)) ∂μ.toSphere)=_
      rw [lintegral_const,mul_comm]
    _ = _ := by
      rw [μ.toSphere_apply_univ,hdim]
      congr 1
      unfold Measure.volumeIoiPow
      have hm:Measurable (fun r:Ioi (0:ℝ)=>f r.1) := hf.comp measurable_subtype_coe
      have hw:Measurable (fun r:Ioi (0:ℝ)=>ENNReal.ofReal (r.1^(d-1))) :=
        (measurable_subtype_coe.pow_const _).ennreal_ofReal
      rw [lintegral_withDensity_eq_lintegral_mul _ hw hm]
      change (∫⁻ r:Ioi (0:ℝ),ENNReal.ofReal (r.1^(d-1))*f r.1 ∂(volume:Measure ℝ).comap Subtype.val)=_
      rw [lintegral_subtype_comap measurableSet_Ioi (fun r:ℝ=>ENNReal.ofReal (r^(d-1))*f r)]

theorem radial_integral {d:ℕ} (hd:0<d) (f:ℝ→ℝ≥0∞) (hf:Measurable f):
    (∫⁻ x:Space d,f (radius x)) =
      (d:ℝ≥0∞)*ballVolume d*(∫⁻ r in Ioi (0:ℝ),ENNReal.ofReal (r^(d-1))*f r) := by
  rw [(EuclideanSpace.volume_preserving_measurableEquiv (Fin d)).lintegral_map_equiv (fun x=>f (radius x))]
  simp_rw [radius_eq_euclidean]
  exact radial_integral_euclidean hd f hf

lemma one_dim_lintegral_change {A:Set ℝ} (hA:MeasurableSet A) {f f':ℝ→ℝ}
    (hd:∀ x∈A,HasDerivWithinAt f (f' x) A x) (hi:InjOn f A) (g:ℝ→ℝ≥0∞):
    ∫⁻ x in f '' A,g x = ∫⁻ x in A,ENNReal.ofReal |f' x| * g (f x) := by
  simpa only [ContinuousLinearMap.det_one_smulRight] using
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hA
      (fun x hx=>(hd x hx).hasFDerivWithinAt) hi g

end
end R263
