import AcuteSets.CovariancePositive

noncomputable section
namespace AcuteSets
open Set MeasureTheory
open scoped InnerProductSpace ENNReal Pointwise
variable {d : ℕ}

def normalizedBody (C : Set (Point d)) : Measure (Point d) :=
  (volume C)⁻¹ • volume.restrict C

/-- The actual normalized Lebesgue law transports under any invertible
linear coordinate change. The determinant factor cancels exactly. -/
theorem normalizedBody_map (W : Point d ≃L[ℝ] Point d)
    (C : Set (Point d)) : Measure.map W (normalizedBody C)=normalizedBody (W '' C) := by
  let a := ENNReal.ofReal |LinearMap.det (W : Point d →ₗ[ℝ] Point d)|
  have hd : LinearMap.det (W : Point d →ₗ[ℝ] Point d)≠0 :=
    (LinearEquiv.isUnit_det' W.toLinearEquiv).ne_zero
  have ha0 : a≠0 := ENNReal.ofReal_ne_zero_iff.mpr (abs_pos.mpr hd)
  have hat : a≠∞ := ENNReal.ofReal_ne_top
  have hv (U : Set (Point d)) : volume (W '' U)=a*volume U :=
    Measure.addHaar_image_continuousLinearEquiv volume W U
  ext V hV
  have he : V∩(W '' C)=W '' (W ⁻¹' V∩C) := by
    ext x; constructor
    · rintro ⟨hx,⟨y,hy,rfl⟩⟩
      exact ⟨y,⟨hx,hy⟩,rfl⟩
    · rintro ⟨y,⟨hy,hc⟩,rfl⟩
      exact ⟨hy,⟨y,hc,rfl⟩⟩
  unfold normalizedBody
  rw [Measure.map_apply W.continuous.measurable hV,Measure.smul_apply,smul_eq_mul,
    Measure.restrict_apply (W.continuous.measurable hV),Measure.smul_apply,smul_eq_mul,
    Measure.restrict_apply hV,he,hv,hv]
  rw [ENNReal.mul_inv (Or.inl ha0) (Or.inl hat)]
  symm
  calc
    _ = (volume C)⁻¹ * (a⁻¹*(a*volume (W ⁻¹' V∩C))) := by ac_rfl
    _ = _ := by rw [ENNReal.inv_mul_cancel_left ha0 hat]

/-- The genuine normalized measure of the whole space is one for a
compact positive-volume body. -/
theorem normalizedBody_probability {C : Set (Point d)} (hC : IsCompact C)
    (hpos : 0<volume.real C) : IsProbabilityMeasure (normalizedBody C) := by
  refine ⟨?_⟩
  rw [normalizedBody,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,
    univ_inter]
  exact ENNReal.inv_mul_cancel (ENNReal.toReal_pos_iff.mp hpos).1.ne' hC.measure_ne_top

/-- Actual direction second moments under the normalized law. -/
theorem normalizedBody_secondMoment (C : Set (Point d)) (v : Point d) :
    ∫ x, ⟪v,x⟫_ℝ^2 ∂normalizedBody C = directionalMoment C v := by
  rw [normalizedBody,integral_smul_measure,ENNReal.toReal_inv]
  rfl

/-- The normalized law of a centrally symmetric body has zero directional
mean, derived using true measure symmetry and the odd integrand. -/
theorem normalizedBody_mean_zero {C : Set (Point d)} (hSym : -C=C) (v : Point d) :
    ∫ x, ⟪v,x⟫_ℝ ∂normalizedBody C=0 := by
  let N : Point d ≃L[ℝ] Point d := ContinuousLinearEquiv.neg ℝ
  have hNC : N '' C=C := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      change -y∈C
      rw [←hSym]
      simpa using hy
    · intro hx
      refine ⟨-x,?_,?_⟩
      · rw [←hSym]; simpa using hx
      · change -(-x)=x; simp
  have hmp : MeasurePreserving N (normalizedBody C) (normalizedBody C) :=
    ⟨N.continuous.measurable,by rw [normalizedBody_map N C,hNC]⟩
  have hh := hmp.integral_comp N.toHomeomorph.measurableEmbedding (fun x : Point d => ⟪v,x⟫_ℝ)
  change (∫ x, ⟪v,-x⟫_ℝ ∂normalizedBody C) = ∫ x, ⟪v,x⟫_ℝ ∂normalizedBody C at hh
  simp_rw [inner_neg_right] at hh
  rw [integral_neg] at hh
  linarith

/-- Transport of actual second moments under the change of coordinates.
The remaining matrix whitening proof will instantiate this general identity. -/
theorem transported_secondMoment (W : Point d ≃L[ℝ] Point d) (C : Set (Point d))
    (v : Point d) :
    directionalMoment (W '' C) v = ∫ x, ⟪v,W x⟫_ℝ^2 ∂normalizedBody C := by
  rw [←normalizedBody_secondMoment,←normalizedBody_map W C]
  have hc : Continuous (fun x : Point d => ⟪v,x⟫_ℝ^2) :=
    (continuous_const.inner continuous_id).pow 2
  exact integral_map_of_stronglyMeasurable W.continuous.measurable hc.stronglyMeasurable

end AcuteSets
