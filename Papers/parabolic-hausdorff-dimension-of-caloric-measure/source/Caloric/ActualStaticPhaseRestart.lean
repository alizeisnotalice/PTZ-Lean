import Caloric.ActualKilledComposition
import Caloric.ActualStaticGapDensity

/-! Exact same-trajectory restart on a fixed closed phase.
The initial path is not resampled until the genuine deterministic
full-frame Markov identity has been applied. The first absorption
during the phase is the true static compact return, not an assumed
new transition density. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real

lemma static_phase_hit_equiv {C:Set (Spatial 1)}{Ω:Set (SpaceTime 1)}
    (x:Spatial 1)(s:ℝ)(u v:ℝ≥0)(p:SpatialPath 1)
    (hPhase:∀t:ℝ≥0,t≤v→∀y:Spatial 1,
      (y,timeMake (s+(u:ℝ)+(t:ℝ)))∉Ω↔y∈C)
    (t:ℝ≥0)(ht:t≤v):
    u+t∈hitTimes .forward Ω (x,timeMake s) p ↔
      t∈hitTimes .forward (renewalCompactReturnDomain C)
        (physicalPos x u p,timeMake 0) (spatialPathShift u p) := by
  let y:=physicalPos x u p
  let q:=spatialPathShift u p
  have hX:physicalPos x (u+t) p=physicalPos y t q :=
    congrArg Prod.fst (actual_trajectory_restart .forward (x,timeMake s) p u t)
  unfold hitTimes
  change trajectory .forward (x,timeMake s) p (u+t)∉Ω ↔
    trajectory .forward (y,timeMake 0) q t∉renewalCompactReturnDomain C
  have hT:trajectory .forward (x,timeMake s) p (u+t)=
      (physicalPos x (u+t) p,timeMake (s+(u:ℝ)+(t:ℝ))) := by
    unfold trajectory physicalPos clockTime
    simp only [timeValue_make,NNReal.coe_add]
    congr 2;ring
  rw [hT,(hPhase t ht),hX]
  change physicalPos y t q∈C↔¬physicalPos y t q∉C
  exact not_not.symm

/-- Exact relative first time in the closed phase. The full actual
first contact has survived the fixed restart and is in this interval
if and only if the true static next contact lies in that interval. -/
theorem actual_static_phase_first_time {C:Set (Spatial 1)}(hC:IsClosed C)
    {Ω:Set (SpaceTime 1)}(hΩ:IsOpen Ω)(x:Spatial 1)(s:ℝ)(u v:ℝ≥0)(p:SpatialPath 1)
    (hPhase:∀t:ℝ≥0,t≤v→∀y:Spatial 1,
      (y,timeMake (s+(u:ℝ)+(t:ℝ)))∉Ω↔y∈C)
    (hSurv:(u:ℝ≥0∞)<exitTime .forward Ω (x,timeMake s) p):
    let τ:=exitTime .forward Ω (x,timeMake s) p
    let σ:=renewalCompactReturnTime C (physicalPos x u p,timeMake 0) (spatialPathShift u p)
    (τ≤((u+v:ℝ≥0):ℝ≥0∞)↔σ≤(v:ℝ≥0∞)) ∧
    (τ≤((u+v:ℝ≥0):ℝ≥0∞)→τ=(u:ℝ≥0∞)+σ) := by
  dsimp
  let τ:=exitTime .forward Ω (x,timeMake s) p
  let σ:=renewalCompactReturnTime C (physicalPos x u p,timeMake 0) (spatialPathShift u p)
  let z:SpaceTime 1:=(physicalPos x u p,timeMake 0)
  let q:=spatialPathShift u p
  have hS:=renewalCompactReturnDomain_open hC
  have hEq(hτ:τ≤((u+v:ℝ≥0):ℝ≥0∞)):σ≤(v:ℝ≥0∞)∧τ=(u:ℝ≥0∞)+σ := by
    have hτf:τ≠⊤:=ne_top_of_le_ne_top ENNReal.coe_ne_top hτ
    let T:=τ.toNNReal
    have hT:((T:ℝ≥0):ℝ≥0∞)=τ:=ENNReal.coe_toNNReal hτf
    have hU:u≤T :=by exact_mod_cast (show (u:ℝ≥0∞)≤(T:ℝ≥0∞) by rw [hT];exact hSurv.le)
    have hTV:T≤u+v:=by exact_mod_cast (show (T:ℝ≥0∞)≤((u+v:ℝ≥0):ℝ≥0∞) by rw [hT];exact hτ)
    have hV:T-u≤v:=tsub_le_iff_right.mpr (by simpa [add_comm] using hTV)
    have hHit:T∈hitTimes .forward Ω (x,timeMake s) p:=(exitTime_isLeast hΩ hτf).1
    have hHit':T-u∈hitTimes .forward (renewalCompactReturnDomain C) z q := by
      apply (static_phase_hit_equiv x s u v p hPhase (T-u) hV).mp
      rwa [add_comm,tsub_add_cancel_of_le hU]
    have hσ:σ≤((T-u:ℝ≥0):ℝ≥0∞):=(exitTime_le_iff_hit hS z q (T-u)).2 ⟨_,le_rfl,hHit'⟩
    have hσf:σ≠⊤:=ne_top_of_le_ne_top ENNReal.coe_ne_top hσ
    let S:=σ.toNNReal
    have hSc:((S:ℝ≥0):ℝ≥0∞)=σ:=ENNReal.coe_toNNReal hσf
    have hSV:S≤T-u:=by exact_mod_cast (show (S:ℝ≥0∞)≤((T-u:ℝ≥0):ℝ≥0∞) by rw [hSc];exact hσ)
    have hHitS:S∈hitTimes .forward (renewalCompactReturnDomain C) z q:=(exitTime_isLeast hS hσf).1
    have hHitFull:u+S∈hitTimes .forward Ω (x,timeMake s) p :=
      (static_phase_hit_equiv x s u v p hPhase S (hSV.trans hV)).2 hHitS
    have ht:T≤u+S:=(exitTime_isLeast hΩ hτf).2 hHitFull
    have ht':u+S≤T:=(add_le_add_right hSV u).trans_eq (add_tsub_cancel_of_le hU)
    exact ⟨hσ.trans (by exact_mod_cast hV),by rw [←hT,le_antisymm ht ht',ENNReal.coe_add,hSc]⟩
  have hReverse(hσ:σ≤(v:ℝ≥0∞)):τ≤((u+v:ℝ≥0):ℝ≥0∞) := by
    have hσf:σ≠⊤:=ne_top_of_le_ne_top ENNReal.coe_ne_top hσ
    let S:=σ.toNNReal
    have hSle:S≤v:=by exact_mod_cast (show (S:ℝ≥0∞)≤(v:ℝ≥0∞) by
      rw [ENNReal.coe_toNNReal hσf];exact hσ)
    have hHit:S∈hitTimes .forward (renewalCompactReturnDomain C) z q:=(exitTime_isLeast hS hσf).1
    have hHit':u+S∈hitTimes .forward Ω (x,timeMake s) p:=
      (static_phase_hit_equiv x s u v p hPhase S hSle).2 hHit
    exact (exitTime_le_iff_hit hΩ (x,timeMake s) p (u+v)).2 ⟨_,add_le_add_right hSle u,hHit'⟩
  exact ⟨⟨fun h=>(hEq h).1,hReverse⟩,fun h=>(hEq h).2⟩

/-- When the static first hit occurs in the phase, the actual output
location is exactly its true static contact position. -/
lemma actual_static_phase_output_point {C:Set (Spatial 1)}(hC:IsClosed C)
    {Ω:Set (SpaceTime 1)}(hΩ:IsOpen Ω)(x:Spatial 1)(s:ℝ)(u v:ℝ≥0)(p:SpatialPath 1)
    (hPhase:∀t:ℝ≥0,t≤v→∀y:Spatial 1,
      (y,timeMake (s+(u:ℝ)+(t:ℝ)))∉Ω↔y∈C)
    (hSurv:(u:ℝ≥0∞)<exitTime .forward Ω (x,timeMake s) p)
    (hτ:exitTime .forward Ω (x,timeMake s) p≤((u+v:ℝ≥0):ℝ≥0∞)):
    (exitPoint .forward Ω (x,timeMake s) p).1=
      staticContactPoint C (physicalPos x u p) (spatialPathShift u p) := by
  obtain ⟨he,hAdd⟩:=actual_static_phase_first_time hC hΩ x s u v p hPhase hSurv
  have hσf:=ne_top_of_le_ne_top ENNReal.coe_ne_top (he.mp hτ)
  have hτf:=ne_top_of_le_ne_top ENNReal.coe_ne_top hτ
  unfold staticContactPoint exitPoint
  rw [hAdd hτ,ENNReal.toNNReal_add ENNReal.coe_ne_top hσf,ENNReal.toNNReal_coe]
  have h := congrArg Prod.fst (actual_trajectory_restart .forward (x,timeMake s) p u
    (renewalCompactReturnTime C (physicalPos x u p,timeMake 0) (spatialPathShift u p)).toNNReal)
  exact h

end Caloric.Actual
