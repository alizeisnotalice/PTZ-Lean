import R248.ActualSpherePolarRadial
import R248.ActualSphereRadialPower
import R245.ActualHeatGaussian
namespace R248.Actual
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
set_option maxHeartbeats 800000

def sphereGaussCoord (d:ℕ) (x:R245.HeatSpace d):ℝ:=R245.heatKernel d (1/2) 0 x
def sphereGauss (d:ℕ) (x:Space d):ℝ:=sphereGaussCoord d (EuclideanSpace.measurableEquiv (Fin d) x)
def sphereGaussRadial (d:ℕ) (r:ℝ):ℝ:=(2*Real.pi)^(-(d:ℝ)/2)*Real.exp (-r^2/2)
def sphereGaussCoordProb (d:ℕ):Measure (R245.HeatSpace d):=
  volume.withDensity (fun x=>ENNReal.ofReal (sphereGaussCoord d x))

lemma sphereGaussCoord_nonneg (d:ℕ) (x:R245.HeatSpace d):0≤sphereGaussCoord d x:=R245.heatKernel_nonneg _ _ _
lemma sphereGaussCoord_measurable (d:ℕ):Measurable (sphereGaussCoord d):=by
  unfold sphereGaussCoord R245.heatKernel R245.heat1
  fun_prop
lemma sphereGaussCoord_integrable (d:ℕ):Integrable (sphereGaussCoord d):=
  R245.heatKernel_integrable _ _ (by norm_num)
lemma sphereGaussCoord_mass (d:ℕ):∫ x,sphereGaussCoord d x=1:=R245.heatKernel_mass _ _ (by norm_num)
lemma sphereGaussCoordProb_probability (d:ℕ):IsProbabilityMeasure (sphereGaussCoordProb d) :=by
  refine ⟨?_⟩
  unfold sphereGaussCoordProb
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal (sphereGaussCoord_integrable d)
      (Eventually.of_forall (sphereGaussCoord_nonneg d)),sphereGaussCoord_mass,ENNReal.ofReal_one]

lemma sphereGaussCoordProb_integral (d:ℕ) (f:R245.HeatSpace d→ℝ):
    (∫ x,f x ∂sphereGaussCoordProb d)=∫ x,sphereGaussCoord d x*f x:=by
  unfold sphereGaussCoordProb
  rw [integral_withDensity_eq_integral_toReal_smul (sphereGaussCoord_measurable d).ennreal_ofReal
    (Eventually.of_forall (fun _=>ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  exact Eventually.of_forall (fun x=>by dsimp only;rw [ENNReal.toReal_ofReal (sphereGaussCoord_nonneg d x),smul_eq_mul])

lemma sphereGauss_eq_radial (d:ℕ) (x:Space d):sphereGauss d x=sphereGaussRadial d ‖x‖ :=by
  unfold sphereGauss sphereGaussCoord sphereGaussRadial
  rw [R245.heatKernel_exp (1/2:ℝ) 0 _ (by norm_num),sub_zero]
  have hrad:R245.radiusSq (EuclideanSpace.measurableEquiv (Fin d) x)=‖x‖^2:=by
    unfold R245.radiusSq
    exact (sphere_normSq_coords x).symm
  rw [hrad]
  congr 1 <;> ring_nf

lemma sphereGauss_integrable (d:ℕ):Integrable (sphereGauss d):=
  ((EuclideanSpace.volume_preserving_measurableEquiv (Fin d)).integrable_comp_emb
    (EuclideanSpace.measurableEquiv (Fin d)).measurableEmbedding).mpr (sphereGaussCoord_integrable d)
lemma sphereGauss_mass (d:ℕ):∫ x,sphereGauss d x=1:=by
  unfold sphereGauss
  rw [(EuclideanSpace.volume_preserving_measurableEquiv (Fin d)).integral_comp
    (EuclideanSpace.measurableEquiv (Fin d)).measurableEmbedding,sphereGaussCoord_mass]

lemma sphereGauss_radial_normalization {d:ℕ} (hd:0<d):
    (∫ r in Ioi (0:ℝ),r^(d-1)*sphereGaussRadial d r)*sphereArea d=1 :=by
  have h:=sphereGauss_mass d
  rw [sphere_polar_integral_radial_first hd (sphereGauss_integrable d)] at h
  simp_rw [sphereGauss_eq_radial,norm_smul,Real.norm_eq_abs,sphere_unit_norm,mul_one] at h
  have he:(∫ r in Ioi (0:ℝ),r^(d-1)*(∫ u:UnitSphere d,sphereGaussRadial d |r| ∂sphereSurface d))=
      ∫ r in Ioi (0:ℝ),(r^(d-1)*sphereGaussRadial d r)*sphereArea d :=by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    dsimp only
    rw [abs_of_pos hr,integral_const,smul_eq_mul]
    unfold sphereArea
    ring
  rw [he,integral_mul_const] at h
  exact h

/-- A true radially normalized Gaussian has the same direction law as the
unit sphere, for every bounded continuous scalar test of a coordinate. -/
theorem sphereGauss_direction_law {d:ℕ} (hd:0<d) (i:Fin d) {f:ℝ→ℝ} (hf:Continuous f)
    {M:ℝ} (hM:∀ z,‖f z‖≤M):
    (∫ x:Space d,sphereGauss d x*f (Real.sqrt (d:ℝ)*x i/‖x‖))=
      ∫ u:UnitSphere d,f (Real.sqrt (d:ℝ)*u.1 i) ∂sphereProb d :=by
  have hi:Integrable (fun x:Space d=>sphereGauss d x*f (Real.sqrt (d:ℝ)*x i/‖x‖)):=by
    have hh:Measurable (fun x:Space d=>sphereGauss d x*f (Real.sqrt (d:ℝ)*x i/‖x‖)):=by
      simp_rw [sphereGauss_eq_radial]
      unfold sphereGaussRadial
      exact (measurable_const.mul ((measurable_norm.pow_const 2 |>.neg.div_const 2).exp)).mul
        (hf.measurable.comp ((measurable_const.mul (sphere_coord_proj_contDiff (n:=1) i).continuous.measurable).div measurable_norm))
    apply ((sphereGauss_integrable d).mul_const M).mono' hh.aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    rw [norm_mul,Real.norm_of_nonneg (show 0≤sphereGauss d x from sphereGaussCoord_nonneg d _)]
    exact mul_le_mul_of_nonneg_left (hM _) (sphereGaussCoord_nonneg d _)
  rw [sphere_polar_integral_radial_first hd hi]
  let A:=∫ u:UnitSphere d,f (Real.sqrt (d:ℝ)*u.1 i) ∂sphereProb d
  have he : ∀ r∈Ioi (0:ℝ),r^(d-1)*(∫ u:UnitSphere d,sphereGauss d (r • u.1)*
    f (Real.sqrt (d:ℝ)*(r • u.1) i/‖r • u.1‖) ∂sphereSurface d)=
      (r^(d-1)*sphereGaussRadial d r)*(sphereArea d*A) :=by
    intro r hr
    have hr0:0<r:=hr
    have hpoint (u:UnitSphere d):sphereGauss d (r • u.1)*
      f (Real.sqrt (d:ℝ)*(r • u.1) i/‖r • u.1‖)=sphereGaussRadial d r*f (Real.sqrt (d:ℝ)*u.1 i) :=by
      rw [sphereGauss_eq_radial,norm_smul,Real.norm_eq_abs,abs_of_pos hr0,sphere_unit_norm,mul_one]
      change sphereGaussRadial d r*f (Real.sqrt (d:ℝ)*(r*u.1 i)/r)=_
      rw [show Real.sqrt (d:ℝ)*(r*u.1 i)/r=Real.sqrt (d:ℝ)*u.1 i by field_simp [hr0.ne'];ring]
    simp_rw [hpoint,integral_const_mul]
    rw [sphereSurface_integral_eq hd]
    unfold A
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi he,integral_mul_const]
  have h:=sphereGauss_radial_normalization hd
  change (∫ r in Ioi (0:ℝ),r^(d-1)*sphereGaussRadial d r)*(sphereArea d*A)=A
  rw [←mul_assoc,h,one_mul]

lemma sphereGaussCoord_direction_law {d:ℕ} (hd:0<d) (i:Fin d) {f:ℝ→ℝ} (hf:Continuous f)
    {M:ℝ} (hM:∀ z,‖f z‖≤M):
    (∫ x:R245.HeatSpace d,f (Real.sqrt (d:ℝ)*x i/Real.sqrt (R245.radiusSq x)) ∂sphereGaussCoordProb d)=
      ∫ u:UnitSphere d,f (Real.sqrt (d:ℝ)*u.1 i) ∂sphereProb d :=by
  rw [sphereGaussCoordProb_integral]
  have h:=sphereGauss_direction_law hd i hf hM
  unfold sphereGauss at h
  have he:(fun x:Space d=>sphereGaussCoord d ((EuclideanSpace.measurableEquiv (Fin d)) x)*
    f (Real.sqrt (d:ℝ)*x i/‖x‖))=
    fun x:Space d=>sphereGaussCoord d ((EuclideanSpace.measurableEquiv (Fin d)) x)*
      f (Real.sqrt (d:ℝ)*((EuclideanSpace.measurableEquiv (Fin d)) x) i/
        Real.sqrt (R245.radiusSq ((EuclideanSpace.measurableEquiv (Fin d)) x))) :=by
    funext x
    have hrad:R245.radiusSq ((EuclideanSpace.measurableEquiv (Fin d)) x)=‖x‖^2:=(sphere_normSq_coords x).symm
    rw [hrad,Real.sqrt_sq (norm_nonneg _)]
    rfl
  rw [he] at h
  have hc:=(EuclideanSpace.volume_preserving_measurableEquiv (Fin d)).integral_comp
    (EuclideanSpace.measurableEquiv (Fin d)).measurableEmbedding
    (fun x:R245.HeatSpace d=>sphereGaussCoord d x*f (Real.sqrt (d:ℝ)*x i/Real.sqrt (R245.radiusSq x)))
  rw [hc] at h
  exact h

#print axioms sphereGaussCoord_direction_law
end
end R248.Actual
