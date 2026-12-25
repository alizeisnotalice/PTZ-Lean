import R248.ActualCubeUnboundedExterior
import R248.ActualFiniteDimEndpoint

/-! Actual affine normalization of geometric cube atoms. All volume and
kernel homogeneity factors are explicit and derived from genuine Haar
Lebesgue measure. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset Complex Metric
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

theorem cubeRegion_volume_formula {d:ℕ} (c:Space d) {r:ℝ} (hr:0<r):
    volume (geometricRegion .cube c r)=ENNReal.ofReal ((2*r)^d):=by
  let E:=heatCoordEquiv d
  let T:Set (R245.HeatSpace d):=Set.pi Set.univ (fun i=>Icc (c i-r) (c i+r))
  have hTm:MeasurableSet T:=MeasurableSet.pi Set.countable_univ (fun _ _=>measurableSet_Icc)
  have he:geometricRegion .cube c r=E⁻¹' T:=by
    ext x
    unfold geometricRegion T
    simp only [Set.mem_preimage,Set.mem_pi,Set.mem_univ,true_implies,Set.mem_Icc]
    constructor
    · intro h i
      have H:=abs_le.mp (h i)
      exact ⟨by change c i-r≤x i;linarith [H.1],by change x i≤c i+r;linarith [H.2]⟩
    · intro h i
      have H:=h i
      change c i-r≤x i ∧ x i≤c i+r at H
      exact abs_le.mpr ⟨by linarith [H.1],by linarith [H.2]⟩
  rw [he,(heatCoord_preserving d).measure_preimage hTm.nullMeasurableSet]
  unfold T
  rw [volume_pi,Measure.pi_pi]
  simp_rw [Real.volume_Icc,show ∀ i:Fin d,c i+r-(c i-r)=2*r from fun i=>by ring]
  simp [ENNReal.ofReal_pow (by positivity : 0≤2*r)]

theorem cubeRegion_volume_real {d:ℕ} (c:Space d) {r:ℝ} (hr:0<r):
    regionVolume (geometricRegion .cube c r)=(2*r)^d:=by
  unfold regionVolume
  rw [cubeRegion_volume_formula c hr,ENNReal.toReal_ofReal (by positivity)]

theorem affine_integral {d:ℕ} {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f:Space d→F) (c:Space d) {r:ℝ} (hr:0<r):
    ∫ x,f (c+r • x)=(r^d)⁻¹ • ∫ y,f y:=by
  have H:=Measure.integral_comp_smul_of_nonneg (volume:Measure (Space d)) (fun y=>f (c+y)) r (hR:=hr.le)
  rw [finrank_euclideanSpace_fin,integral_add_left_eq_self] at H
  exact H

theorem affine_integrable {d:ℕ} {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f:Space d→F} (hf:Integrable f) (c:Space d) {r:ℝ} (hr:0<r):
    Integrable (fun x=>f (c+r • x)):=by
  exact (hf.comp_add_left c).comp_smul hr.ne'

theorem affine_cube_membership {d:ℕ} (c:Space d) {r:ℝ} (hr:0<r) (x:Space d):
    c+r • x∈geometricRegion .cube c r ↔heatCoordEquiv d x∈unitCube d:=by
  unfold geometricRegion unitCube
  change (∀ i:Fin d,|(c+r • x) i-c i| ≤ r) ↔∀ i:Fin d,heatCoordEquiv d x i∈intervalI
  simp only [PiLp.add_apply,PiLp.smul_apply,add_sub_cancel_left,smul_eq_mul,abs_mul,abs_of_pos hr]
  constructor
  · intro h i
    change -1≤x i ∧ x i≤1
    exact abs_le.mp ((mul_le_iff_le_one_right hr).mp (h i))
  · intro h i
    exact mul_le_of_le_one_right hr.le (abs_le.mpr (h i))

theorem classicalKernel_smul {d:ℕ} (i:Fin d) {r:ℝ} (hr:0<r) (x:Space d):
    classicalKernel i (r • x)=((r^d)⁻¹:ℝ) • classicalKernel i x:=by
  by_cases hx:x=0
  · subst x;simp [classicalKernel]
  · have hn:‖x‖≠0:=norm_ne_zero_iff.mpr hx
    unfold classicalKernel
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,PiLp.smul_apply,smul_eq_mul,mul_pow,pow_succ r d]
    rw [Complex.real_smul,←Complex.ofReal_mul]
    congr 1
    field_simp [hr.ne',hn] <;> ring

def normalizedAffineDatum {d:ℕ} (f:Space d→ℝ) (c:Space d) (r:ℝ) (y:R245.HeatSpace d):ℝ:=
    (2*r)^d*f (c+r • (heatCoordEquiv d).symm y)

theorem normalizedAffineDatum_measurable {d:ℕ} {f:Space d→ℝ} (hf:Measurable f) (c:Space d) (r:ℝ):
    Measurable (normalizedAffineDatum f c r):=
  measurable_const.mul (hf.comp (measurable_const.add (measurable_const.smul (heatCoordEquiv d).symm.measurable)))

theorem normalizedAffineDatum_input_eq {d:ℕ} {f:Space d→ℝ} (c:Space d) {r:ℝ} (hr:0<r)
    (hS:∀ y,y∉geometricRegion .cube c r→f y=0) (x:Space d):
    cubeInput (normalizedAffineDatum f c r) (heatCoordEquiv d x)=r^d*f (c+r • x):=by
  unfold cubeInput normalizedAffineDatum
  rw [MeasurableEquiv.symm_apply_apply,cubeUniform_indicator]
  by_cases hx:heatCoordEquiv d x∈unitCube d
  · rw [indicator_of_mem hx]
    rw [mul_pow]
    have H:(1/2:ℝ)^d*2^d=1:=by rw [←mul_pow];norm_num
    calc
      _=((1/2:ℝ)^d*2^d)*r^d*f (c+r • x):=by ring
      _=_:=by rw [H,one_mul]
  · rw [indicator_of_notMem hx,hS _ (fun h=>hx ((affine_cube_membership c hr x).mp h))]
    simp

theorem normalizedAffineDatum_mean {d:ℕ} {f:Space d→ℝ} (c:Space d) {r:ℝ} (hr:0<r)
    (hS:∀ y,y∉geometricRegion .cube c r→f y=0):
    ∫ y,normalizedAffineDatum f c r y ∂cubeProb d=∫ x,f x:=by
  rw [cubeProb_integral_eq]
  have H:∫ y,cubeInput (normalizedAffineDatum f c r) y=∫ x,cubeInput (normalizedAffineDatum f c r) (heatCoordEquiv d x):=
    ((heatCoord_preserving d).integral_comp (heatCoordEquiv d).measurableEmbedding _).symm
  change (∫ y,cubeInput (normalizedAffineDatum f c r) y)=_
  rw [H]
  simp_rw [normalizedAffineDatum_input_eq c hr hS,integral_const_mul,affine_integral f c hr,smul_eq_mul]
  field_simp [hr.ne']

theorem normalizedAffineDatum_square {d:ℕ} {f:Space d→ℝ} (c:Space d) {r:ℝ} (hr:0<r)
    (hS:∀ y,y∉geometricRegion .cube c r→f y=0):
    ∫ y,(normalizedAffineDatum f c r y)^2 ∂cubeProb d=(2*r)^d*∫ x,(f x)^2:=by
  rw [cubeProb_integral_eq]
  have H:(∫ y,cubeUniform y*(normalizedAffineDatum f c r y)^2)=
      ∫ x,cubeUniform (heatCoordEquiv d x)*(normalizedAffineDatum f c r (heatCoordEquiv d x))^2:=
    ((heatCoord_preserving d).integral_comp (heatCoordEquiv d).measurableEmbedding _).symm
  rw [H]
  have he:∀ x:Space d,cubeUniform (heatCoordEquiv d x)*(normalizedAffineDatum f c r (heatCoordEquiv d x))^2=
      (2*r)^d*r^d*(f (c+r • x))^2:=by
    intro x
    have H:=normalizedAffineDatum_input_eq c hr hS x
    change cubeUniform (heatCoordEquiv d x)*normalizedAffineDatum f c r (heatCoordEquiv d x)=_ at H
    rw [pow_two,←mul_assoc,H]
    unfold normalizedAffineDatum
    rw [MeasurableEquiv.symm_apply_apply]
    ring
  simp_rw [he,integral_const_mul,affine_integral (fun x=>(f x)^2) c hr,smul_eq_mul]
  field_simp [hr.ne'] <;> ring

theorem normalizedAffineDatum_integrable {d:ℕ} {f:Space d→ℝ} (hf:Integrable f) (hfm:Measurable f)
    (c:Space d) {r:ℝ} (hr:0<r) (hS:∀ y,y∉geometricRegion .cube c r→f y=0):
    Integrable (normalizedAffineDatum f c r) (cubeProb d):=by
  unfold cubeProb
  apply (integrable_withDensity_iff_integrable_smul' ((cubeUniform_measurable d).ennreal_ofReal)
    (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)).mpr
  apply ((heatCoord_preserving d).integrable_comp_emb (heatCoordEquiv d).measurableEmbedding).mp
  apply ((affine_integrable hf c hr).const_mul (r^d)).congr
  exact Eventually.of_forall fun x=>by
    dsimp only [Function.comp_apply]
    rw [ENNReal.toReal_ofReal (cubeUniform_nonneg _),smul_eq_mul]
    exact (normalizedAffineDatum_input_eq c hr hS x).symm

theorem normalizedAffineDatum_sq_integrable {d:ℕ} {f:Space d→ℝ} (hf:Integrable (fun x=>(f x)^2)) (hfm:Measurable f)
    (c:Space d) {r:ℝ} (hr:0<r) (hS:∀ y,y∉geometricRegion .cube c r→f y=0):
    Integrable (fun y=>(normalizedAffineDatum f c r y)^2) (cubeProb d):=by
  unfold cubeProb
  apply (integrable_withDensity_iff_integrable_smul' ((cubeUniform_measurable d).ennreal_ofReal)
    (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)).mpr
  apply ((heatCoord_preserving d).integrable_comp_emb (heatCoordEquiv d).measurableEmbedding).mp
  apply ((affine_integrable hf c hr).const_mul ((2*r)^d*r^d)).congr
  exact Eventually.of_forall fun x=>by
    dsimp only [Function.comp_apply]
    rw [ENNReal.toReal_ofReal (cubeUniform_nonneg _),smul_eq_mul]
    have H:=normalizedAffineDatum_input_eq c hr hS x
    change cubeUniform (heatCoordEquiv d x)*normalizedAffineDatum f c r (heatCoordEquiv d x)=_ at H
    change _=cubeUniform (heatCoordEquiv d x)*(normalizedAffineDatum f c r (heatCoordEquiv d x))^2
    rw [show cubeUniform (heatCoordEquiv d x)*(normalizedAffineDatum f c r (heatCoordEquiv d x))^2=
      (cubeUniform (heatCoordEquiv d x)*normalizedAffineDatum f c r (heatCoordEquiv d x))*normalizedAffineDatum f c r (heatCoordEquiv d x) by ring,H]
    unfold normalizedAffineDatum
    rw [MeasurableEquiv.symm_apply_apply]
    ring


def affineScaled {d:ℕ} (f:Space d→ℂ) (c:Space d) (r:ℝ) (x:Space d):ℂ:=(r^d:ℝ) • f (c+r • x)

theorem convolution_affine_scaled {d:ℕ} (i:Fin d) (f:Space d→ℂ) (c x:Space d) {r:ℝ} (hr:0<r):
    convolution (classicalKernel i) (affineScaled f c r) x=(r^d:ℝ) • convolution (classicalKernel i) f (c+r • x):=by
  simp_rw [convolution_commute_source]
  have H:∀ y:Space d,classicalKernel i (x-y)*affineScaled f c r y=
      ((r^d)^2:ℝ) • (classicalKernel i ((c+r • x)-(c+r • y))*f (c+r • y)):=by
    intro y
    unfold affineScaled
    rw [show c+r • x-(c+r • y)=r • (x-y) by rw [smul_sub];abel,classicalKernel_smul i hr]
    simp only [Complex.real_smul]
    push_cast
    field_simp [hr.ne'];ring
  simp_rw [H,integral_smul,affine_integral (fun y=>classicalKernel i ((c+r • x)-y)*f y) c hr]
  rw [←mul_smul]
  congr 1
  field_simp [hr.ne'];ring

theorem affine_lintegral {d:ℕ} (f:Space d→ℝ≥0∞) (hf:Measurable f) (c:Space d) {r:ℝ} (hr:0<r):
    ∫⁻ x,f (c+r • x)=ENNReal.ofReal ((r^d)⁻¹)*∫⁻ y,f y:=by
  have hTm:Measurable (fun x:Space d=>r • x):=measurable_const.smul measurable_id
  have hMap:Measure.map (fun x:Space d=>r • x) volume=ENNReal.ofReal ((r^d)⁻¹) • volume:=by
    rw [Measure.map_addHaar_smul _ hr.ne',finrank_euclideanSpace_fin,abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hr.le _))]
  have hG:Measurable (fun y:Space d=>f (c+y)):=hf.comp (measurable_const.add measurable_id)
  rw [←lintegral_map hG hTm,hMap,lintegral_smul_measure]
  rw [←(measurePreserving_add_left volume c).lintegral_comp (f:=f) hf]
  rfl

theorem affine_exterior_membership {n:ℕ} (c:Space (n+1)) {r:ℝ} (hr:0<r) (x:Space (n+1)):
    c+r • x∉geometricRegion .cube c (r*(1+1/((n+1:ℕ):ℝ)))↔x∈physicalCubeExterior (n+1):=by
  unfold geometricRegion physicalCubeExterior cubeExterior
  simp only [Set.mem_preimage,Set.mem_setOf_eq,not_forall,not_le,PiLp.add_apply,PiLp.smul_apply,
    add_sub_cancel_left,smul_eq_mul,abs_mul,abs_of_pos hr,mul_lt_mul_left hr]
  rfl

theorem normalized_affine_exterior_lintegral {n:ℕ}
    (f:Fin (n+1)→Space (n+1)→ℂ) (hf:∀ i,Measurable (f i)) (c:Space (n+1)) {r:ℝ} (hr:0<r):
    ∫⁻ x in (geometricRegion .cube c (r*(1+1/((n+1:ℕ):ℝ))))ᶜ,ENNReal.ofReal
        ‖∑ i,convolution (classicalKernel i) (f i) x‖=
      ∫⁻ x in physicalCubeExterior (n+1),ENNReal.ofReal
        ‖∑ i,convolution (classicalKernel i) (affineScaled (f i) c r) x‖:=by
  let T:=geometricRegion .cube c (r*(1+1/((n+1:ℕ):ℝ)))
  let H:=fun x:Space (n+1)=>ENNReal.ofReal ‖∑ i:Fin (n+1),convolution (classicalKernel i) (f i) x‖
  have hm:Measurable H:=(Finset.measurable_sum _ (fun i _=>convolution_measurable_actual (classicalKernel_measurable i) (hf i))).norm.ennreal_ofReal
  have hT:MeasurableSet T:=(geometricRegion_closed .cube c _).measurableSet
  have Hm:Measurable (Tᶜ.indicator H):=hm.indicator hT.compl
  have hAff:=affine_lintegral (Tᶜ.indicator H) Hm c hr
  have hEq:∀ x:Space (n+1),
       (physicalCubeExterior (n+1)).indicator
        (fun y=>ENNReal.ofReal ‖∑ i:Fin (n+1),convolution (classicalKernel i) (affineScaled (f i) c r) y‖) x=
      ENNReal.ofReal (r^(n+1))*((Tᶜ.indicator H) (c+r • x)):=by
    intro x
    have Ht:=affine_exterior_membership c hr x
    by_cases hx:x∈physicalCubeExterior (n+1)
    · have hx':c+r • x∈Tᶜ:=Ht.mpr hx
      simp only [indicator_of_mem hx,indicator_of_mem hx']
      have he:∀ i:Fin (n+1),convolution (classicalKernel i) (affineScaled (f i) c r) x=
          (r^(n+1):ℝ) • convolution (classicalKernel i) (f i) (c+r • x):=fun i=>convolution_affine_scaled i (f i) c x hr
      simp_rw [he,←Finset.smul_sum,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hr.le _),ENNReal.ofReal_mul (pow_nonneg hr.le _)]
      rfl
    · have hx':c+r • x∉Tᶜ:=fun h=>hx (Ht.mp h)
      simp [hx,hx']
  rw [←lintegral_indicator hT.compl,←lintegral_indicator (physicalCubeExterior_measurable (n+1))]
  change (∫⁻ x,Tᶜ.indicator H x)=_
  have Hcomp:Measurable (fun x:Space (n+1)=>(Tᶜ.indicator H) (c+r • x)):=Hm.comp (measurable_const.add (measurable_const.smul measurable_id))
  simp_rw [hEq]
  rw [lintegral_const_mul _ Hcomp,hAff,←mul_assoc]
  rw [←ENNReal.ofReal_mul (pow_nonneg hr.le _),mul_inv_cancel₀ (pow_ne_zero _ hr.ne'),ENNReal.ofReal_one,one_mul]

end
end R248.Actual
