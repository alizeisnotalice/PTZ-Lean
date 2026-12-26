import R339.ActualUniversalLaw
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

def affineScale {D:ℕ}(a:ℝ)(b:Param D)(x:Param D):Param D:=a•x+b
def affineInv {D:ℕ}(a:ℝ)(b:Param D)(x:Param D):Param D:=a⁻¹•(x-b)
lemma affineScale_dist {D:ℕ}(a:ℝ)(b x y:Param D):
    dist (affineScale a b x) (affineScale a b y)=|a| *dist x y:=by
  rw [affineScale,affineScale,dist_add_right,dist_eq_norm,dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs]
lemma affineScale_lipschitz {D:ℕ}(a:ℝ)(b:Param D):
    LipschitzWith ⟨|a|,abs_nonneg a⟩ (affineScale a b):=by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  exact (affineScale_dist a b x y).le
lemma affineInv_eq_affineScale {D:ℕ}(a:ℝ)(b:Param D):
    affineInv a b=affineScale a⁻¹ (-(a⁻¹•b)):=by
  funext x
  simp [affineInv,affineScale,smul_sub,sub_eq_add_neg]
lemma affineInv_lipschitz {D:ℕ}(a:ℝ)(b:Param D):
    LipschitzWith ⟨|a⁻¹|,abs_nonneg _⟩ (affineInv a b):=by
  rw [affineInv_eq_affineScale]
  exact affineScale_lipschitz _ _
lemma affineInv_leftInverse {D:ℕ}{a:ℝ}(ha:a≠0)(b:Param D):
    Function.LeftInverse (affineInv a b) (affineScale a b):=by
  intro x
  simp [affineScale,affineInv,smul_smul,ha]
lemma affineInv_rightInverse {D:ℕ}{a:ℝ}(ha:a≠0)(b:Param D):
    Function.RightInverse (affineInv a b) (affineScale a b):=by
  intro x
  simp [affineScale,affineInv,smul_sub,smul_smul,ha]
lemma affineScale_preimage_ball {D:ℕ}{a:ℝ}(ha:0<a)(b y:Param D)(r:ℝ):
    affineScale a b ⁻¹' ball y r=ball (affineInv a b y) (r/a):=by
  ext x
  change dist (affineScale a b x) y<r↔dist x (affineInv a b y)<r/a
  have H:dist (affineScale a b x) y=a*dist x (affineInv a b y):=by
    conv_lhs=>rw [←affineInv_rightInverse ha.ne' b y,affineScale_dist,abs_of_pos ha]
  rw [H]
  rw [lt_div_iff₀ ha,mul_comm]

lemma lowerMeasureDim_smul {D:ℕ}(σ:Measure (Param D)){c:ℝ≥0∞}(hc:0<c):
    lowerMeasureDim (c•σ)=lowerMeasureDim σ:=by
  unfold lowerMeasureDim
  have he:∀F:Set (Param D),0<(c•σ) F↔0<σ F:=by
    intro F
    rw [Measure.smul_apply,smul_eq_mul,ENNReal.mul_pos_iff]
    simp [hc]
  simp only [he]

lemma lowerMeasureDim_affine {D:ℕ}(σ:Measure (Param D))[IsFiniteMeasure σ](hσ:0<σ univ)
    {a:ℝ}(ha:a≠0)(b:Param D):
    lowerMeasureDim (σ.map (affineScale a b))=lowerMeasureDim σ:=by
  have hg:Measurable (affineScale a b):=(affineScale_lipschitz a b).continuous.measurable
  have hi:Measurable (affineInv a b):=(affineInv_lipschitz a b).continuous.measurable
  have h1:lowerMeasureDim (σ.map (affineScale a b))≤lowerMeasureDim σ:=
    (lowerMeasureDim_nonzero_map_le σ hσ (affineScale a b) (affineScale_lipschitz a b)).trans (min_le_right _ _)
  have hμ:0<σ.map (affineScale a b) univ:=by rwa [Measure.map_apply hg MeasurableSet.univ,preimage_univ]
  have h2:= (lowerMeasureDim_nonzero_map_le (σ.map (affineScale a b)) hμ (affineInv a b) (affineInv_lipschitz a b)).trans (min_le_right _ _)
  rw [Measure.map_map hi hg,show affineInv a b∘affineScale a b=id from funext (affineInv_leftInverse ha b),Measure.map_id] at h2
  exact le_antisymm h1 h2

def normalScale (M:ℕ):ℝ:=(2*((M:ℝ)+1))⁻¹
def normalShift (D:ℕ):Param D:=fun _=>1/2
lemma normalScale_pos (M:ℕ):0<normalScale M:=by unfold normalScale;positivity
lemma normal_on_ball {D:ℕ}(M:ℕ):
    MapsTo (affineScale (normalScale M) (normalShift D)) (ball 0 (M:ℝ)) (unitCube D):=by
  intro x hx i
  have H:|x i|≤(M:ℝ):=by
    have H:=dist_le_pi_dist x (0:Param D) i
    simp [Real.dist_eq] at H
    have hx':‖x‖<(M:ℝ):=by simpa [mem_ball,dist_zero_right] using hx
    exact H.trans hx'.le
  have hA:normalScale M*(M:ℝ)≤1/2:=by
    unfold normalScale
    rw [mul_comm,←div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  change 0≤ normalScale M*x i+1/2∧normalScale M*x i+1/2≤1
  have h0:=abs_le.mp H
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h0.1 (normalScale_pos M).le]
  · nlinarith [mul_le_mul_of_nonneg_left h0.2 (normalScale_pos M).le]

def normalizedMeasure {D:ℕ}(σ:Measure (Param D))(M:ℕ):Measure (Param D):=
    (σ univ)⁻¹ • (σ.map (affineScale (normalScale M) (normalShift D)))
lemma normalizedMeasure_probability {D:ℕ}(σ:Measure (Param D))[IsFiniteMeasure σ]
    (hσ:0<σ univ)(M:ℕ):IsProbabilityMeasure (normalizedMeasure σ M):=by
  refine ⟨?_⟩
  rw [normalizedMeasure,Measure.smul_apply,smul_eq_mul,
    Measure.map_apply (affineScale_lipschitz _ _).continuous.measurable MeasurableSet.univ,preimage_univ,
    ENNReal.inv_mul_cancel hσ.ne' (measure_ne_top σ _)]
lemma normalizedMeasure_unit {D:ℕ}(σ:Measure (Param D))[IsFiniteMeasure σ]
    (M:ℕ)(hσ:σ (ball 0 (M:ℝ))ᶜ=0):
    normalizedMeasure σ M (unitCube D)ᶜ=0:=by
  rw [normalizedMeasure,Measure.smul_apply,smul_eq_mul,
    Measure.map_apply (affineScale_lipschitz _ _).continuous.measurable (unitCube_measurable D).compl]
  have hSub:affineScale (normalScale M) (normalShift D) ⁻¹' (unitCube D)ᶜ⊆(ball 0 (M:ℝ))ᶜ:=
    fun x hx H=>hx (normal_on_ball M H)
  rw [measure_mono_null hSub hσ,mul_zero]

lemma normalizedMeasure_frostman {D:ℕ}(σ:Measure (Param D))[IsFiniteMeasure σ]
    (hσ:0<σ univ)(M:ℕ)(t:NNReal)(hF:Frostman σ t):Frostman (normalizedMeasure σ M) t:=by
  obtain ⟨C,hC,hF⟩:=hF
  let a:=normalScale M
  have ha:0<a:=normalScale_pos M
  let A:= (σ univ)⁻¹*C*ENNReal.ofReal (a⁻¹^(t:ℝ))
  have hA:A≠⊤:=ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hσ.ne') hC) ENNReal.ofReal_ne_top
  refine ⟨A,hA,?_⟩
  intro x r hr
  unfold normalizedMeasure A
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply (affineScale_lipschitz _ _).continuous.measurable measurableSet_ball,
    affineScale_preimage_ball ha]
  have H:=mul_le_mul_left' (hF (affineInv a (normalShift D) x) (r/a) (div_pos hr ha)) ((σ univ)⁻¹)
  refine H.trans_eq ?_
  rw [div_eq_mul_inv,Real.mul_rpow hr.le (inv_nonneg.mpr ha.le),ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
  ring

lemma coordinateProjection_affineScale {k m:ℕ}(θ:Param (k*m))(a:ℝ)(b:Param (k+m)):
    coordinateProjection θ∘affineScale a b=affineScale a (coordinateProjection θ b)∘coordinateProjection θ:=by
  funext x
  simp only [Function.comp_apply,affineScale,coordinateProjection_add,coordinateProjection_smul]
lemma normalizedMeasure_projected_dim {k m:ℕ}(σ:Measure (Param (k+m)))[IsFiniteMeasure σ]
    (hσ:0<σ univ)(M:ℕ)(θ:Param (k*m)):
    lowerMeasureDim ((normalizedMeasure σ M).map (coordinateProjection θ))=
      lowerMeasureDim (σ.map (coordinateProjection θ)):=by
  let a:=normalScale M
  let b:=normalShift (k+m)
  have ha:0<a:=normalScale_pos M
  have hPr:Measurable (coordinateProjection θ):=(coordinateProjection_lipschitz θ).choose_spec.continuous.measurable
  have hN:Measurable (affineScale a b):=(affineScale_lipschitz a b).continuous.measurable
  have hA:Measurable (affineScale a (coordinateProjection θ b)):=(affineScale_lipschitz a _).continuous.measurable
  have hμ:0<σ.map (coordinateProjection θ) univ:=by rwa [Measure.map_apply hPr MeasurableSet.univ,preimage_univ]
  rw [normalizedMeasure,Measure.map_smul,Measure.map_map hPr hN,coordinateProjection_affineScale,
    ←Measure.map_map hA hPr,lowerMeasureDim_smul _ (ENNReal.inv_pos.mpr (measure_ne_top σ _))]
  exact lowerMeasureDim_affine _ hμ ha.ne' _
end
end R339.Actual
