import Caloric.ActualFreeReturnTail
import Caloric.ActualRenewalCompactRelease
import Caloric.ActualAnchorLiteralDelay
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact

/-! A true first contact from outside a compact subset of the line
can hit only the two adjacent gap endpoints. Existence of endpoints
and the exclusion of farther points use compactness plus continuity
of each actual Wiener path, not a geometric model. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real

def coordinateSet (C:Set (Spatial 1)):Set ℝ := (fun x:Spatial 1=>x 0) '' C

lemma coordinateSet_compact {C:Set (Spatial 1)} (hC:IsCompact C) : IsCompact (coordinateSet C) :=
  hC.image (PiLp.continuous_apply 2 _ 0)

lemma spatial_one_coord_injective : Injective (fun x:Spatial 1=>x 0) := by
  intro x y h
  ext i
  have hi:i=0:=Subsingleton.elim _ _
  subst i;exact h

lemma coordinateSet_mem_iff {C:Set (Spatial 1)} {x:Spatial 1} : x 0∈coordinateSet C↔x∈C := by
  constructor
  · rintro ⟨z,hz,hEq⟩
    exact (spatial_one_coord_injective hEq) ▸ hz
  · intro h;exact ⟨x,h,rfl⟩

/-- Left adjacent point exists whenever the compact set has points
below the start; the right analogue uses its least greater point. -/
lemma actual_left_gap_endpoint {C:Set (Spatial 1)}(hC:IsCompact C) {y:Spatial 1}(hy:y∉C)
    (h:∃x∈C,x 0<y 0) : ∃x∈C,x 0<y 0∧∀z∈C,z 0<y 0→z 0≤x 0 := by
  let A:=coordinateSet C∩Iic (y 0)
  have hA:IsCompact A:=(coordinateSet_compact hC).inter_right isClosed_Iic
  obtain ⟨z,hz,hzy⟩:=h
  obtain ⟨v,hv⟩:=hA.exists_isGreatest ⟨z 0,⟨coordinateSet_mem_iff.mpr hz,hzy.le⟩⟩
  obtain ⟨x,hx,hEq⟩:=hv.1.1
  change x 0=v at hEq
  refine ⟨x,hx,?_ ,?_⟩
  · have hle := hv.1.2
    rw [←hEq] at hle
    exact lt_of_le_of_ne hle (fun he=>hy (spatial_one_coord_injective he ▸ hx))
  · intro z hz hzy
    rw [hEq]
    exact hv.2 ⟨coordinateSet_mem_iff.mpr hz,hzy.le⟩

lemma actual_right_gap_endpoint {C:Set (Spatial 1)}(hC:IsCompact C) {y:Spatial 1}(hy:y∉C)
    (h:∃x∈C,y 0<x 0) : ∃x∈C,y 0<x 0∧∀z∈C,y 0<z 0→x 0≤z 0 := by
  let A:=coordinateSet C∩Ici (y 0)
  have hA:IsCompact A:=(coordinateSet_compact hC).inter_right isClosed_Ici
  obtain ⟨z,hz,hzy⟩:=h
  obtain ⟨v,hv⟩:=hA.exists_isLeast ⟨z 0,⟨coordinateSet_mem_iff.mpr hz,hzy.le⟩⟩
  obtain ⟨x,hx,hEq⟩:=hv.1.1
  change x 0=v at hEq
  refine ⟨x,hx,?_ ,?_⟩
  · have hle := hv.1.2
    rw [←hEq] at hle
    exact lt_of_le_of_ne hle (fun he=>hy ((spatial_one_coord_injective he).symm ▸ hx))
  · intro z hz hzy
    rw [hEq]
    exact hv.2 ⟨coordinateSet_mem_iff.mpr hz,hzy.le⟩

def staticContactPoint (C:Set (Spatial 1)) (y:Spatial 1) (p:SpatialPath 1):Spatial 1 :=
  (trajectory .forward (y,timeMake 0) p (renewalCompactReturnTime C (y,timeMake 0) p).toNNReal).1

lemma staticContactPoint_measurable {C:Set (Spatial 1)} (hC:IsClosed C) :
    Measurable (fun z:Spatial 1×SpatialPath 1=>staticContactPoint C z.1 z.2) := by
  let F (z:Spatial 1×SpatialPath 1):SpaceTime 1×SpatialPath 1:=((z.1,timeMake 0),z.2)
  have hF:Measurable F:=(measurable_fst.prodMk measurable_const).prodMk measurable_snd
  exact ((actual_trajectory_all_continuous .forward).measurable.comp
    ((hF.fst.prodMk hF.snd).prodMk (ENNReal.measurable_toNNReal.comp
      ((renewalCompactReturnTime_joint_measurable hC).comp hF)))).fst

lemma staticContactPoint_mem {C:Set (Spatial 1)} (hC:IsClosed C) (y:Spatial 1) (p:SpatialPath 1)
    (h:renewalCompactReturnTime C (y,timeMake 0) p≠⊤) : staticContactPoint C y p∈C :=
  renewalCompactReturnTime_at_C hC _ _ h

/-- If actual first hit lies to the left, it must be the last
point below the initial position. A strictly nearer initial-boundary
crossing would contradict the actual infimum of hit times. -/
theorem actual_static_contact_left_endpoint {C:Set (Spatial 1)} (hC:IsClosed C)
    {y x:Spatial 1}(hy:y∉C)(hx:x∈C)(hxy:x 0<y 0)
    (hMax:∀z∈C,z 0<y 0→z 0≤x 0) (p:SpatialPath 1)(hp:p 0=0)
    (hf:renewalCompactReturnTime C (y,timeMake 0) p≠⊤)
    (hLeft:staticContactPoint C y p 0<y 0): staticContactPoint C y p=x := by
  let τ:ℝ≥0:=(renewalCompactReturnTime C (y,timeMake 0) p).toNNReal
  let F (t:ℝ≥0):ℝ:=(trajectory .forward (y,timeMake 0) p t).1 0
  have hF:Continuous F:=(PiLp.continuous_apply 2 _ 0).comp (continuous_trajectory .forward _ p).fst
  have h0:F 0=y 0:=by unfold F;rw [trajectory_zero _ _ _ hp]
  have ht:F τ=staticContactPoint C y p 0:=rfl
  have hm:=hMax _ (staticContactPoint_mem hC y p hf) hLeft
  apply spatial_one_coord_injective
  refine le_antisymm hm ?_
  by_contra! hLt
  have hBetween:x 0∈Icc (F τ) (F 0) := by rw [ht,h0];exact ⟨hLt.le,hxy.le⟩
  obtain ⟨r,hr,hEq⟩:=intermediate_value_Icc' (show (0:ℝ≥0)≤τ from zero_le) hF.continuousOn hBetween
  have hHit:r∈hitTimes .forward (renewalCompactReturnDomain C) (y,timeMake 0) p := by
    have he: (trajectory .forward (y,timeMake 0) p r).1=x:=spatial_one_coord_injective hEq
    change ¬(trajectory .forward (y,timeMake 0) p r).1∉C
    rw [he];exact not_not.mpr hx
  have hLeast:= (exitTime_isLeast (renewalCompactReturnDomain_open hC) hf).2 hHit
  have he:r=τ:=le_antisymm hr.2 hLeast
  rw [he,ht] at hEq
  linarith

theorem actual_static_contact_right_endpoint {C:Set (Spatial 1)} (hC:IsClosed C)
    {y x:Spatial 1}(hy:y∉C)(hx:x∈C)(hxy:y 0<x 0)
    (hMin:∀z∈C,y 0<z 0→x 0≤z 0) (p:SpatialPath 1)(hp:p 0=0)
    (hf:renewalCompactReturnTime C (y,timeMake 0) p≠⊤)
    (hRight:y 0<staticContactPoint C y p 0): staticContactPoint C y p=x := by
  let τ:ℝ≥0:=(renewalCompactReturnTime C (y,timeMake 0) p).toNNReal
  let F (t:ℝ≥0):ℝ:=(trajectory .forward (y,timeMake 0) p t).1 0
  have hF:Continuous F:=(PiLp.continuous_apply 2 _ 0).comp (continuous_trajectory .forward _ p).fst
  have h0:F 0=y 0:=by unfold F;rw [trajectory_zero _ _ _ hp]
  have ht:F τ=staticContactPoint C y p 0:=rfl
  have hm:=hMin _ (staticContactPoint_mem hC y p hf) hRight
  apply spatial_one_coord_injective
  refine le_antisymm ?_ hm
  by_contra! hLt
  have hBetween:x 0∈Icc (F 0) (F τ) := by rw [ht,h0];exact ⟨hxy.le,hLt.le⟩
  obtain ⟨r,hr,hEq⟩:=intermediate_value_Icc (show (0:ℝ≥0)≤τ from zero_le) hF.continuousOn hBetween
  have hHit:r∈hitTimes .forward (renewalCompactReturnDomain C) (y,timeMake 0) p := by
    have he: (trajectory .forward (y,timeMake 0) p r).1=x:=spatial_one_coord_injective hEq
    change ¬(trajectory .forward (y,timeMake 0) p r).1∉C
    rw [he];exact not_not.mpr hx
  have hLeast:= (exitTime_isLeast (renewalCompactReturnDomain_open hC) hf).2 hHit
  have he:r=τ:=le_antisymm hr.2 hLeast
  rw [he,ht] at hEq
  linarith

/-- When the first compact contact is a point x, its actual time
is also the first time the same full path reaches that point. -/
lemma staticContact_time_eq_point {C:Set (Spatial 1)}(hC:IsClosed C) {y x:Spatial 1}(hx:x∈C)
    (p:SpatialPath 1)(hf:renewalCompactReturnTime C (y,timeMake 0) p≠⊤)
    (he:staticContactPoint C y p=x):
    renewalCompactReturnTime C (y,timeMake 0) p=pointReturnTime x (y,timeMake 0) p := by
  apply le_antisymm (renewalCompactReturnTime_le_point hC hx _ p)
  have hh:(renewalCompactReturnTime C (y,timeMake 0) p).toNNReal∈hitTimes .forward
      (pointReturnDomain x) (y,timeMake 0) p := by
    change ¬staticContactPoint C y p≠x
    rw [he];simp
  have h:= (exitTime_le_iff_hit (pointReturnDomain_open x) (y,timeMake 0) p _).2 ⟨_,le_rfl,hh⟩
  rwa [ENNReal.coe_toNNReal hf] at h

end Caloric.Actual
