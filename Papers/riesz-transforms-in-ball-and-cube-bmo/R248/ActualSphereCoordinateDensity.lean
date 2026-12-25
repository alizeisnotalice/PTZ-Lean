import R248.ActualSphereGaussianProduct
import R248.ActualSphereAngularDerivative
import Mathlib.MeasureTheory.Function.Jacobian
namespace R248.Actual
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped Topology ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1200000

local instance normalProb : IsProbabilityMeasure sphereNormal:=by unfold sphereNormal;infer_instance
local instance normalPiProb (d:ℕ):IsProbabilityMeasure (sphereNormalPi d):=by unfold sphereNormalPi;infer_instance

def sphereZMap (D s x:ℝ):ℝ:=Real.sqrt D*x/Real.sqrt (x^2+s^2)
def sphereZInverse (D s z:ℝ):ℝ:=s*z/Real.sqrt (D-z^2)
def sphereZInverseDr (D s z:ℝ):ℝ:=s*D/(Real.sqrt (D-z^2))^3

lemma sphereZInverse_hasDeriv {D s z:ℝ} (hz:0<D-z^2):
    HasDerivAt (sphereZInverse D s) (sphereZInverseDr D s z) z :=by
  have h:=((hasDerivAt_id z).const_mul s).div
    (sphereAngularSqrt_hasDeriv hz) (Real.sqrt_ne_zero'.mpr hz)
  unfold sphereZInverse sphereZInverseDr
  convert h using 1
  simp only [id_eq,one_mul,mul_one]
  let r:=Real.sqrt (D-z^2)
  have hr:r≠0:=Real.sqrt_ne_zero'.mpr hz
  have hr2:r^2=D-z^2:=Real.sq_sqrt hz.le
  change s*D/r^3=(s*r-s*z*(-z/r))/r^2
  calc
    _=(s*r^2+s*z^2)/r^3:=by rw [hr2];congr 1;ring
    _=_:=by field_simp [hr];ring

lemma sphereZMap_inverse {D s z:ℝ} (hD:0<D) (hs:0<s) (hz:0<D-z^2):
    sphereZMap D s (sphereZInverse D s z)=z :=by
  let r:=Real.sqrt (D-z^2)
  let R:=Real.sqrt D
  have hr:0<r:=Real.sqrt_pos.mpr hz
  have hR:0<R:=Real.sqrt_pos.mpr hD
  have hr2:r^2=D-z^2:=Real.sq_sqrt hz.le
  have hR2:R^2=D:=Real.sq_sqrt hD.le
  change R*(s*z/r)/Real.sqrt ((s*z/r)^2+s^2)=z
  have he: (s*z/r)^2+s^2=(s*R/r)^2:=by
    field_simp [hr.ne']
    nlinarith [congrArg (fun y:ℝ=>s^2*y) hr2,congrArg (fun y:ℝ=>s^2*y) hR2]
  rw [he,Real.sqrt_sq (by positivity)]
  field_simp [hr.ne',hR.ne',hs.ne']
  ring

def sphereDensityConst :ℝ:=(Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-(16:ℝ)^2/2)/2
lemma sphereDensityConst_pos :0<sphereDensityConst:=by unfold sphereDensityConst;positivity

lemma sphereNormal_heat1_lower {x:ℝ} (hx:|x|≤16):
    2*sphereDensityConst≤R245.heat1 (1/2) 0 x :=by
  unfold sphereDensityConst R245.heat1
  have hx2:x^2≤16^2:=by nlinarith [(abs_le.mp hx).1,(abs_le.mp hx).2]
  have harg:-(16:ℝ)^2/2≤-(x-0)^2/(4*(1/2:ℝ)):=by norm_num;linarith
  have he:4*Real.pi*(1/2:ℝ)=2*Real.pi:=by ring
  rw [he,show 2*((Real.sqrt (2*Real.pi))⁻¹*Real.exp (-(16:ℝ)^2/2)/2)=
    (Real.sqrt (2*Real.pi))⁻¹*Real.exp (-(16:ℝ)^2/2) by ring]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (by positivity)

lemma sphereZInverse_bounds {D s z:ℝ} (hD:64≤D) (hs:0<s)
    (hs0:Real.sqrt D/2≤s) (hs1:s≤2*Real.sqrt D) (hz:|z|≤4):
    |sphereZInverse D s z|≤16 ∧ 1/2≤sphereZInverseDr D s z :=by
  let R:=Real.sqrt D
  let r:=Real.sqrt (D-z^2)
  have hd:0<D:=by linarith
  have hz2:z^2≤16:=by nlinarith [(abs_le.mp hz).1,(abs_le.mp hz).2]
  have hR:0<R:=Real.sqrt_pos.mpr hd
  have hr:0<r:=Real.sqrt_pos.mpr (by linarith)
  have hr2:r^2=D-z^2:=Real.sq_sqrt (by linarith)
  have hR2:R^2=D:=Real.sq_sqrt hd.le
  have hr0:R/2≤r:=by apply (sq_le_sq₀ (by positivity) hr.le).mp;nlinarith
  have hr1:r≤R:=Real.sqrt_le_sqrt (by nlinarith [sq_nonneg z])
  constructor
  · unfold sphereZInverse
    rw [abs_div,abs_mul,abs_of_pos hs,abs_of_pos hr]
    apply (div_le_iff₀ hr).mpr
    nlinarith [mul_le_mul_of_nonneg_left hz hs.le]
  · unfold sphereZInverseDr
    apply (le_div_iff₀ (pow_pos hr 3)).mpr
    have hpow:r^3≤R^3:=pow_le_pow_left₀ hr.le hr1 _
    have hSD:(R/2)*D≤s*D:=mul_le_mul_of_nonneg_right hs0 hd.le
    have he:R^3=R*D:=by rw [pow_succ,hR2];ring
    rw [he] at hpow
    linarith

/-- A true one-dimensional Gaussian provides a uniform lower density on
[-π,π] after normalizing by a fixed transverse radius in its typical range. -/
theorem sphereZMap_normal_lower {D s:ℝ} (hD:64≤D) (hs:0<s)
    (hs0:Real.sqrt D/2≤s) (hs1:s≤2*Real.sqrt D)
    {f:ℝ→ℝ} (hf:Measurable f) (hfn:∀ x,0≤f x)
    {M:ℝ} (hM:∀ x,‖f x‖≤M):
    sphereDensityConst*(∫ z in Icc (-Real.pi) Real.pi,f z) ≤
      ∫ x,f (sphereZMap D s x) ∂sphereNormal :=by
  let I:=Icc (-Real.pi) Real.pi
  have hI:MeasurableSet I:=measurableSet_Icc
  have h4:∀ z∈I,|z|≤4:=by
    intro z hz
    exact abs_le.mpr ⟨by linarith [hz.1,Real.pi_lt_four],by linarith [hz.2,Real.pi_lt_four]⟩
  have hpos:∀ z∈I,0<D-z^2:=by
    intro z hz
    have h:=abs_le.mp (h4 z hz)
    nlinarith
  have hcont:ContinuousOn (sphereZInverse D s) I:=
    (continuous_const.mul continuous_id).continuousOn.div
      ((continuous_const.sub (continuous_id.pow 2)).sqrt.continuousOn)
      (fun z hz=>Real.sqrt_ne_zero'.mpr (hpos z hz))
  have hmono:StrictMonoOn (sphereZInverse D s) I:=by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont
    intro z hz
    have hdv:=sphereZInverse_hasDeriv (s:=s) (hpos z (interior_subset hz))
    rw [hdv.deriv]
    unfold sphereZInverseDr
    exact div_pos (by linarith [mul_pos hs (show 0<D by linarith)]) (pow_pos (Real.sqrt_pos.mpr (hpos z (interior_subset hz))) _)
  rw [sphereNormal_integral_density]
  let G:ℝ→ℝ:=fun x=>R245.heat1 (1/2) 0 x*f (sphereZMap D s x)
  have hGm:Measurable G:=by
    unfold G R245.heat1 sphereZMap
    exact (measurable_const.mul ((measurable_id.sub measurable_const).pow_const 2 |>.neg.div_const _ |>.exp)).mul
      (hf.comp ((measurable_const.mul measurable_id).div
        (((measurable_id.pow_const 2).add measurable_const).sqrt)))
  have hGi:Integrable G:=by
    apply ((R245.heat1_integrable (1/2) 0 (by norm_num)).mul_const M).mono' hGm.aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    dsimp only [G]
    rw [norm_mul,Real.norm_of_nonneg (R245.heat1_nonneg _ _ _)]
    exact mul_le_mul_of_nonneg_left (hM _) (R245.heat1_nonneg _ _ _)
  have hJ:IsCompact (sphereZInverse D s '' I):=isCompact_Icc.image_of_continuousOn hcont
  have hjac:=integral_image_eq_integral_abs_deriv_smul hI
    (fun z hz=>(sphereZInverse_hasDeriv (s:=s) (hpos z hz)).hasDerivWithinAt) hmono.injOn G
  have hgInt:IntegrableOn (fun z=>|sphereZInverseDr D s z| • G (sphereZInverse D s z)) I:=
    (integrableOn_image_iff_integrableOn_abs_deriv_smul hI
      (fun z hz=>(sphereZInverse_hasDeriv (s:=s) (hpos z hz)).hasDerivWithinAt) hmono.injOn G).mp hGi.integrableOn
  have hfInt:IntegrableOn f I:=by
    haveI : IsFiniteMeasure (volume.restrict I) := ⟨by simp [I,Measure.restrict_apply_univ]⟩
    exact (integrable_const (μ:=volume.restrict I) M).mono' hf.aestronglyMeasurable
      (Eventually.of_forall hM)
  rw [←integral_const_mul]
  calc
    _≤∫ z in I,|sphereZInverseDr D s z| • G (sphereZInverse D s z) :=by
      apply setIntegral_mono_on (hfInt.const_mul _) hgInt hI
      intro z hz
      have hh:=sphereZInverse_bounds hD hs hs0 hs1 (h4 z hz)
      unfold G
      rw [sphereZMap_inverse (by linarith) hs (hpos z hz),smul_eq_mul]
      have hdv:0≤sphereZInverseDr D s z:=by linarith [hh.2]
      rw [abs_of_nonneg hdv]
      have hC:=sphereDensityConst_pos
      have hp:=sphereNormal_heat1_lower hh.1
      have hProd:sphereDensityConst≤sphereZInverseDr D s z*R245.heat1 (1/2) 0 (sphereZInverse D s z):=by
        calc
          _=(1/2:ℝ)*(2*sphereDensityConst):=by ring
          _≤_:=mul_le_mul hh.2 hp (by positivity) hdv
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right hProd (hfn z)
    _=∫ x in sphereZInverse D s '' I,G x:=hjac.symm
    _≤∫ x,G x:=setIntegral_le_integral hGi (Eventually.of_forall (fun x=>mul_nonneg (R245.heat1_nonneg _ _ _) (hfn _)))

theorem sphereGauss_direction_law_measurable {d:ℕ} (hd:0<d) (i:Fin d) {f:ℝ→ℝ} (hf:Measurable f)
    {M:ℝ} (hM:∀ z,‖f z‖≤M):
    (∫ x:Space d,sphereGauss d x*f (Real.sqrt (d:ℝ)*x i/‖x‖))=
      ∫ u:UnitSphere d,f (Real.sqrt (d:ℝ)*u.1 i) ∂sphereProb d :=by
  have hi:Integrable (fun x:Space d=>sphereGauss d x*f (Real.sqrt (d:ℝ)*x i/‖x‖)):=by
    have hh:Measurable (fun x:Space d=>sphereGauss d x*f (Real.sqrt (d:ℝ)*x i/‖x‖)):=by
      simp_rw [sphereGauss_eq_radial]
      unfold sphereGaussRadial
      exact (measurable_const.mul ((measurable_norm.pow_const 2 |>.neg.div_const 2).exp)).mul
        (hf.comp ((measurable_const.mul (sphere_coord_proj_contDiff (n:=1) i).continuous.measurable).div measurable_norm))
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

lemma sphereGaussCoord_direction_law_measurable {d:ℕ} (hd:0<d) (i:Fin d) {f:ℝ→ℝ} (hf:Measurable f)
    {M:ℝ} (hM:∀ z,‖f z‖≤M):
    (∫ x:R245.HeatSpace d,f (Real.sqrt (d:ℝ)*x i/Real.sqrt (R245.radiusSq x)) ∂sphereGaussCoordProb d)=
      ∫ u:UnitSphere d,f (Real.sqrt (d:ℝ)*u.1 i) ∂sphereProb d :=by
  rw [sphereGaussCoordProb_integral]
  have h:=sphereGauss_direction_law_measurable hd i hf hM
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


#print axioms sphereZMap_normal_lower
#print axioms sphereGaussCoord_direction_law_measurable
end
end R248.Actual
