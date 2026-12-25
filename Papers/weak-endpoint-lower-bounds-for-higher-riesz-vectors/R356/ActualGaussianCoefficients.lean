import R356.ActualSphereNet
import R248.ActualSphereGaussianProduct
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Finset Metric ProbabilityTheory
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2500000

lemma measurePreserving_density {X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f:X→Y} {μ:Measure X} {ν:Measure Y} (h:MeasurePreserving f μ ν)
    {g:Y→ℝ≥0∞} (hg:Measurable g):
    MeasurePreserving f (μ.withDensity (g ∘ f)) (ν.withDensity g):=by
  refine ⟨h.measurable,?_⟩
  ext s hs
  rw [Measure.map_apply h.measurable hs,withDensity_apply _ (h.measurable hs),withDensity_apply _ hs,
    ←lintegral_indicator (h.measurable hs),←lintegral_indicator hs]
  rw [←h.lintegral_comp (hg.indicator hs)]
  apply lintegral_congr
  intro x
  by_cases hx:f x∈s <;> simp [hx]

def gaussCoeff (n:ℕ):Measure (Space n):=
  volume.withDensity (fun x=>ENNReal.ofReal (sphereGauss n x))

lemma gaussCoeff_density_nonneg (n:ℕ) (x:Space n):0≤sphereGauss n x:=sphereGaussCoord_nonneg _ _
lemma gaussCoeff_density_measurable (n:ℕ):Measurable (sphereGauss n):=
  (sphereGaussCoord_measurable n).comp (EuclideanSpace.measurableEquiv (Fin n)).measurable

lemma gaussCoeff_probability (n:ℕ):IsProbabilityMeasure (gaussCoeff n):=by
  refine ⟨?_⟩
  rw [gaussCoeff,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal (sphereGauss_integrable n)
      (Eventually.of_forall (gaussCoeff_density_nonneg n)),sphereGauss_mass,ENNReal.ofReal_one]

lemma gaussCoeff_rotation (n:ℕ) (U:Space n≃ₗᵢ[ℝ]Space n):
    MeasurePreserving U (gaussCoeff n) (gaussCoeff n):=by
  have h:=measurePreserving_density (orthogonal_preserves_volume U)
    ((gaussCoeff_density_measurable n).ennreal_ofReal)
  have he:(fun x=>ENNReal.ofReal (sphereGauss n x)) ∘ U=(fun x=>ENNReal.ofReal (sphereGauss n x)):=by
    funext x;simp [Function.comp_apply,sphereGauss_eq_radial,U.norm_map]
  rw [he] at h
  exact h

lemma gaussCoeff_coord_product (n:ℕ):
    MeasurePreserving (EuclideanSpace.measurableEquiv (Fin n)) (gaussCoeff n) (sphereNormalPi n):=by
  rw [←sphereGaussCoordProb_eq_pi]
  let E:=EuclideanSpace.measurableEquiv (Fin n)
  have hM:MeasurePreserving E (volume:Measure (Space n)) (volume:Measure (R245.HeatSpace n)):=
    EuclideanSpace.volume_preserving_measurableEquiv (Fin n)
  have hD:Measurable (fun x:R245.HeatSpace n=>ENNReal.ofReal (sphereGaussCoord n x)):=(sphereGaussCoord_measurable n).ennreal_ofReal
  have H:=measurePreserving_density hM hD
  change MeasurePreserving E ((volume:Measure (Space n)).withDensity (fun x=>ENNReal.ofReal (sphereGaussCoord n (E x))))
    (sphereGaussCoordProb n)
  exact H

lemma normalPi_coordinate (n:ℕ) (i:Fin n):
    MeasurePreserving (fun x:R245.HeatSpace n=>x i) (sphereNormalPi n) sphereNormal:=by
  classical
  letI:IsProbabilityMeasure sphereNormal:=by unfold sphereNormal;infer_instance
  refine ⟨measurable_pi_apply i,?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply i) hs,sphereNormalPi]
  have hE:(fun x:R245.HeatSpace n=>x i) ⁻¹' s=Set.pi univ (Function.update (fun _=>univ) i s):=by
    ext x;constructor
    · intro hx j hj
      by_cases h:j=i
      · subst j;simpa using hx
      · simp [Function.update_of_ne h]
    · intro hx
      simpa using hx i (mem_univ _)
  rw [hE,Measure.pi_pi]
  rw [←Finset.mul_prod_erase _ _ (mem_univ i)]
  have he:∏ x∈univ.erase i,sphereNormal (Function.update (fun _=>univ) i s x)=1:=by
    apply prod_eq_one
    intro x hx
    rw [Function.update_of_ne (ne_of_mem_erase hx),measure_univ]
  rw [Function.update_self,he,mul_one]

lemma gaussCoeff_coordinate (n:ℕ) (i:Fin n):
    MeasurePreserving (fun x:Space n=>x i) (gaussCoeff n) sphereNormal:=
  (normalPi_coordinate n i).comp (gaussCoeff_coord_product n)

/-- Every actual unit projection of a genuine standard Euclidean Gaussian
has exactly the one-dimensional standard normal law. -/
theorem gaussCoeff_unit_projection {n:ℕ} (hn:0<n) (v:Space n) (hv:‖v‖=1):
    MeasurePreserving (fun x=>⟪v,x⟫_ℝ) (gaussCoeff n) sphereNormal:=by
  let i:Fin n:=⟨0,hn⟩
  let u:UnitSphere n:=⟨v,mem_sphere_zero_iff_norm.mpr hv⟩
  obtain ⟨U,hU⟩:=sphere_axis_to_point i u
  have he:(fun x:Space n=>⟪v,x⟫_ℝ)=(fun x:Space n=>x i) ∘ U.symm:=by
    funext x
    change ⟪v,x⟫_ℝ=(U.symm x) i
    calc
      _=⟪U (sphereAxis i),U (U.symm x)⟫_ℝ:=by rw [U.apply_symm_apply,show U (sphereAxis i)=v from hU]
      _=⟪sphereAxis i,U.symm x⟫_ℝ:=U.inner_map_map _ _
      _=_:=by rw [real_inner_comm,sphereAxis_inner]
  rw [he]
  exact (gaussCoeff_coordinate n i).comp (gaussCoeff_rotation n U.symm)

def gaussianAbsMean:ℝ:=∫ x:ℝ,|x| ∂sphereNormal

lemma gaussianAbsMean_pos:0<gaussianAbsMean:=by
  have hI:Integrable (fun x:ℝ=>|x|) sphereNormal:=by
    simpa [Real.norm_eq_abs] using (sphereNormal_integrable_pow 1).norm
  have hN:0≤gaussianAbsMean:=integral_nonneg (fun x=>abs_nonneg x)
  by_contra h
  have hZ:gaussianAbsMean=0:=le_antisymm (le_of_not_gt h) hN
  have hAE:∀ᵐ x:ℝ ∂sphereNormal,|x|=0:=
    (integral_eq_zero_iff_of_nonneg (fun x=>abs_nonneg x) hI).mp hZ
  have hSq: (∫ x:ℝ,x^2 ∂sphereNormal)=0:=by
    calc
      _=∫ x:ℝ,(0:ℝ) ∂sphereNormal:=integral_congr_ae (hAE.mono (fun x hx=>by rw [abs_eq_zero.mp hx,zero_pow (by norm_num:2≠0)]))
      _=0:=integral_zero _ _
  rw [sphereNormal_second] at hSq
  norm_num at hSq

lemma gaussian_projection_abs {n:ℕ} (hn:0<n) {v:Space n} (hv:‖v‖=1):
    (∫ x,|⟪v,x⟫_ℝ| ∂gaussCoeff n)=gaussianAbsMean:=by
  have h:=gaussCoeff_unit_projection hn v hv
  calc
    _=∫ y:ℝ,|y| ∂(Measure.map (fun x:Space n=>⟪v,x⟫_ℝ) (gaussCoeff n)):=
      (integral_map h.measurable.aemeasurable (f:=fun y:ℝ=>|y|) continuous_abs.aestronglyMeasurable).symm
    _=_:=by rw [h.map_eq,gaussianAbsMean]

lemma gaussian_projection_second {n:ℕ} (hn:0<n) {v:Space n} (hv:‖v‖=1):
    (∫ x,⟪v,x⟫_ℝ^2 ∂gaussCoeff n)=1:=by
  have h:=gaussCoeff_unit_projection hn v hv
  calc
    _=∫ y:ℝ,y^2 ∂(Measure.map (fun x:Space n=>⟪v,x⟫_ℝ) (gaussCoeff n)):=
      (integral_map h.measurable.aemeasurable (f:=fun y:ℝ=>y^2) ((continuous_id.pow 2).aestronglyMeasurable)).symm
    _=_:=by rw [h.map_eq,sphereNormal_second]

lemma gaussian_projection_mgf {n:ℕ} (hn:0<n) {v:Space n} (hv:‖v‖=1) (t:ℝ):
    (∫ x,Real.exp (t*⟪v,x⟫_ℝ) ∂gaussCoeff n)=Real.exp (t^2/2):=by
  have h:=mgf_gaussianReal (μ:=0) (v:=1) (gaussCoeff_unit_projection hn v hv).map_eq t
  simpa [mgf] using h

end
end R356.Actual
