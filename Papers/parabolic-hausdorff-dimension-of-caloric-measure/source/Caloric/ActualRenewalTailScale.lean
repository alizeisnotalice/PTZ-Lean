import Caloric.ActualRenewalJointCorrection
import Caloric.ActualRenewalFirstRunScale

/-! Actual parabolic dilation of arbitrary open-domain physical
first-hit law, and of the exact finite renewal tail. The original
continuous path is scaled by Brownian covariance, with true
measure-preserving Wiener dilation. Both the finite hit carrier
and all output locations/times transform exactly. This extends
the previously verified single-window scaling to actual
multi-clock domains, preserving all older phases. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1000000

def actualParabolicNormalize {n:ℕ}(d:ℝ≥0)(z:SpaceTime n):SpaceTime n:=
  ((√(d:ℝ))⁻¹•z.1,timeMake (timeValue z.2/(d:ℝ)))

def actualParabolicDenormalize {n:ℕ}(d:ℝ≥0)(z:SpaceTime n):SpaceTime n:=
  (√(d:ℝ)•z.1,timeMake ((d:ℝ)*timeValue z.2))

theorem actualParabolicNormalize_continuous {n:ℕ}(d:ℝ≥0):
    Continuous (actualParabolicNormalize (n:=n) d):=
  (continuous_fst.const_smul ((√(d:ℝ))⁻¹)).prodMk
    (continuous_timeMake.comp ((continuous_timeValue.comp continuous_snd).div_const (d:ℝ)))

theorem actualParabolicDenormalize_continuous {n:ℕ}(d:ℝ≥0):
    Continuous (actualParabolicDenormalize (n:=n) d):=
  (continuous_fst.const_smul (√(d:ℝ))).prodMk
    (continuous_timeMake.comp (continuous_const.mul (continuous_timeValue.comp continuous_snd)))

theorem actualParabolicDenormalize_normalize {n:ℕ}{d:ℝ≥0}(hd:0<d)(z:SpaceTime n):
    actualParabolicDenormalize d (actualParabolicNormalize d z)=z:=by
  have hdR:0<(d:ℝ):=hd
  have hS:√(d:ℝ)≠0:=ne_of_gt (sqrt_pos.2 hdR)
  apply Prod.ext
  · change √(d:ℝ)•((√(d:ℝ))⁻¹•z.1)=z.1
    rw [smul_smul,mul_inv_cancel₀ hS,one_smul]
  · change timeMake ((d:ℝ)*timeValue (timeMake (timeValue z.2/(d:ℝ))))=z.2
    rw [timeValue_make,show (d:ℝ)*(timeValue z.2/(d:ℝ))=timeValue z.2 by field_simp [hdR.ne'],
      timeMake_value]

theorem actualParabolicNormalize_denormalize {n:ℕ}{d:ℝ≥0}(hd:0<d)(z:SpaceTime n):
    actualParabolicNormalize d (actualParabolicDenormalize d z)=z:=by
  have hdR:0<(d:ℝ):=hd
  have hS:√(d:ℝ)≠0:=ne_of_gt (sqrt_pos.2 hdR)
  apply Prod.ext
  · change (√(d:ℝ))⁻¹•(√(d:ℝ)•z.1)=z.1
    rw [smul_smul,inv_mul_cancel₀ hS,one_smul]
  · change timeMake (timeValue (timeMake ((d:ℝ)*timeValue z.2))/(d:ℝ))=z.2
    rw [timeValue_make,show ((d:ℝ)*timeValue z.2)/(d:ℝ)=timeValue z.2 by field_simp [hdR.ne'],
      timeMake_value]

/-- Actual normalized trajectory at normalized time t maps back
to the physical trajectory at d*t, with no distributional
approximation or temporal translation. -/
theorem actualParabolicDenormalize_trajectory {n:ℕ}{d:ℝ≥0}(hd:0<d)
    (z:SpaceTime n)(p:SpatialPath n)(t:ℝ≥0):
    actualParabolicDenormalize d
      (trajectory .forward (actualParabolicNormalize d z) (spatialPathScale d p) t)=
      trajectory .forward z p (d*t):=by
  have hdR:0<(d:ℝ):=hd
  have hS:√(d:ℝ)≠0:=ne_of_gt (sqrt_pos.2 hdR)
  apply Prod.ext
  · change √(d:ℝ)•((√(d:ℝ))⁻¹•z.1+√(2:ℝ)•((√(d:ℝ))⁻¹•p (d*t)))=
      z.1+√(2:ℝ)•p (d*t)
    rw [smul_add,smul_smul,mul_inv_cancel₀ hS,one_smul]
    congr 1
    simp only [smul_smul]
    congr 1
    field_simp [hS]
  · change timeMake ((d:ℝ)*timeValue
      (timeMake (timeValue (timeMake (timeValue z.2/(d:ℝ)))+(t:ℝ))))=
      timeMake (timeValue z.2 + ((d*t:ℝ≥0):ℝ))
    rw [timeValue_make,timeValue_make,NNReal.coe_mul]
    congr 1
    field_simp [hdR.ne'] <;> ring

theorem actualParabolicNormalize_trajectory {n:ℕ}{d:ℝ≥0}(hd:0<d)
    (z:SpaceTime n)(p:SpatialPath n)(t:ℝ≥0):
    actualParabolicNormalize d (trajectory .forward z p (d*t))=
      trajectory .forward (actualParabolicNormalize d z) (spatialPathScale d p) t:=by
  rw [←actualParabolicDenormalize_trajectory hd z p t,actualParabolicNormalize_denormalize hd]

def actualParabolicNormalizedDomain {n:ℕ}(d:ℝ≥0)(D:Set (SpaceTime n)):Set (SpaceTime n):=
  actualParabolicDenormalize d ⁻¹' D

theorem actualParabolicNormalizedDomain_open {n:ℕ}(d:ℝ≥0){D:Set (SpaceTime n)}(hD:IsOpen D):
    IsOpen (actualParabolicNormalizedDomain d D):=
  hD.preimage (actualParabolicDenormalize_continuous d)

theorem actualParabolicExit_sublevel {n:ℕ}{d:ℝ≥0}(hd:0<d)
    {D:Set (SpaceTime n)}(hD:IsOpen D)(z:SpaceTime n)(p:SpatialPath n)(t:ℝ≥0):
    exitTime .forward D z p≤(d*t:ℝ≥0)↔
      exitTime .forward (actualParabolicNormalizedDomain d D)
        (actualParabolicNormalize d z) (spatialPathScale d p)≤t:=by
  let Ω:=actualParabolicNormalizedDomain d D
  let y:=actualParabolicNormalize d z
  have hΩ:=actualParabolicNormalizedDomain_open d hD
  change exitTime .forward D z p≤(d*t:ℝ≥0)↔exitTime .forward Ω y (spatialPathScale d p)≤t
  rw [exitTime_le_iff_hit hD,exitTime_le_iff_hit hΩ]
  constructor
  · rintro ⟨r,hr,hHit⟩
    let u:=r/d
    have he:d*u=r:=by unfold u;rw [mul_comm,div_mul_cancel₀ _ hd.ne']
    have hu:u≤t:=by apply (div_le_iff₀ hd).2;simpa [mul_comm] using hr
    refine ⟨u,hu,?_⟩
    change actualParabolicDenormalize d (trajectory .forward y (spatialPathScale d p) u)∉D
    rwa [actualParabolicDenormalize_trajectory hd,he]
  · rintro ⟨u,hu,hHit⟩
    refine ⟨d*u,mul_le_mul_right hu _,?_⟩
    change actualParabolicDenormalize d (trajectory .forward y (spatialPathScale d p) u)∉D at hHit
    rwa [actualParabolicDenormalize_trajectory hd] at hHit

theorem actualParabolicExit_scale {n:ℕ}{d:ℝ≥0}(hd:0<d)
    {D:Set (SpaceTime n)}(hD:IsOpen D)(z:SpaceTime n)(p:SpatialPath n):
    exitTime .forward D z p=(d:ℝ≥0∞)*
      exitTime .forward (actualParabolicNormalizedDomain d D)
        (actualParabolicNormalize d z) (spatialPathScale d p):=by
  let A:=exitTime .forward D z p
  let U:=exitTime .forward (actualParabolicNormalizedDomain d D)
    (actualParabolicNormalize d z) (spatialPathScale d p)
  have hs:∀t:ℝ≥0,A≤(d*t:ℝ≥0)↔U≤t:=actualParabolicExit_sublevel hd hD z p
  change A=(d:ℝ≥0∞)*U
  apply le_antisymm
  · by_cases hU:U=⊤
    · rw [hU,ENNReal.mul_top (by exact_mod_cast hd.ne')]
      exact le_top
    · have he:(U.toNNReal:ℝ≥0∞)=U:=ENNReal.coe_toNNReal hU
      have h:A≤(d*U.toNNReal:ℝ≥0):=(hs U.toNNReal).mpr (by rw [he])
      simpa only [ENNReal.coe_mul,he] using h
  · by_cases hA:A=⊤
    · rw [hA]
      exact le_top
    · let t:=A.toNNReal/d
      have he:d*t=A.toNNReal:=by unfold t;rw [mul_comm,div_mul_cancel₀ _ hd.ne']
      have hA':(d*t:ℝ≥0∞)=A:=by rw [←ENNReal.coe_mul,he,ENNReal.coe_toNNReal hA]
      have hU:U≤t:=(hs t).mp (by rw [show ((d*t:ℝ≥0):ℝ≥0∞)=A from by rw [he,ENNReal.coe_toNNReal hA]])
      exact (mul_le_mul_right hU (d:ℝ≥0∞)).trans_eq hA'

theorem actualParabolicExit_finite_iff {n:ℕ}{d:ℝ≥0}(hd:0<d)
    {D:Set (SpaceTime n)}(hD:IsOpen D)(z:SpaceTime n)(p:SpatialPath n):
    exitTime .forward D z p≠⊤↔
      exitTime .forward (actualParabolicNormalizedDomain d D)
        (actualParabolicNormalize d z) (spatialPathScale d p)≠⊤:=by
  rw [actualParabolicExit_scale hd hD]
  constructor
  · intro h hU
    rw [hU,ENNReal.mul_top (by exact_mod_cast hd.ne')] at h
    exact h rfl
  · intro h
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top h

theorem actualParabolicExit_record {n:ℕ}{d:ℝ≥0}(hd:0<d)
    {D:Set (SpaceTime n)}(hD:IsOpen D)(z:SpaceTime n)(p:SpatialPath n):
    actualParabolicNormalize d (actualPhysicalExitRecord D (z,p))=
      actualPhysicalExitRecord (actualParabolicNormalizedDomain d D)
        (actualParabolicNormalize d z,spatialPathScale d p):=by
  unfold actualPhysicalExitRecord
  rw [actualParabolicExit_scale hd hD,ENNReal.toNNReal_mul]
  exact actualParabolicNormalize_trajectory hd z p _

/-- Entire true finite-hit kernel transforms under actual Wiener
dilation, for arbitrary open domain and arbitrary starting state.
No assertion of finiteness is needed. -/
theorem actualPhysicalHitKernel_parabolic_scale {n:ℕ}{d:ℝ≥0}(hd:0<d)
    {D:Set (SpaceTime n)}(hD:IsOpen D)(z:SpaceTime n):
    Measure.map (actualParabolicNormalize d) (actualPhysicalHitKernel hD z)=
      actualPhysicalHitKernel (actualParabolicNormalizedDomain_open d hD)
        (actualParabolicNormalize d z):=by
  let Ω:=actualParabolicNormalizedDomain d D
  let y:=actualParabolicNormalize d z
  let N:=actualParabolicNormalize (n:=n) d
  let P:=wienerMeasure n
  let H:=spatialPathScale (n:=n) d
  have hN:= (actualParabolicNormalize_continuous (n:=n) d).measurable
  have hΩ:=actualParabolicNormalizedDomain_open d hD
  have hH:=spatialPathScale_measurable (n:=n) d
  have hLaw:Measure.map H P=P:=actual_wiener_scale (wienerLaw_actual n) hd.ne'
  ext1 S hS
  let E:Set (SpatialPath n):={p|exitTime .forward Ω y p≠⊤∧actualPhysicalExitRecord Ω (y,p)∈S}
  let A:Set (SpatialPath n):={p|exitTime .forward D z p≠⊤∧actualPhysicalExitRecord D (z,p)∈N ⁻¹' S}
  have hZ:Measurable (fun p:SpatialPath n=>(y,p)):=measurable_const.prodMk measurable_id
  have hE:MeasurableSet E:=hZ
    ((actualPhysicalExitSuccess_measurable hΩ).inter (actualPhysicalExitRecord_measurable hΩ hS))
  have he:A=H ⁻¹' E:=by
    ext p
    change (exitTime .forward D z p≠⊤∧actualParabolicNormalize d (actualPhysicalExitRecord D (z,p))∈S)↔
      (exitTime .forward Ω y (H p)≠⊤∧actualPhysicalExitRecord Ω (y,H p)∈S)
    have hR:=actualParabolicExit_record hd hD z p
    exact and_congr (actualParabolicExit_finite_iff hd hD z p)
      (Iff.of_eq (congrArg (fun u:SpaceTime n=>u∈S) hR))
  calc
    _=actualPhysicalHitKernel hD z (N ⁻¹' S):=Measure.map_apply hN hS
    _=P A:=actualPhysicalHitKernel_apply hD z (hN hS)
    _=P (H ⁻¹' E):=congrArg P he
    _=(Measure.map H P) E:=(Measure.map_apply hH hE).symm
    _=P E:=congrArg (fun τ:Measure (SpatialPath n)=>τ E) hLaw
    _=_:=(actualPhysicalHitKernel_apply hΩ y hS).symm

end Caloric.Actual
