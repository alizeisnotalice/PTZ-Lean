import Caloric.ActualBoundedStripRemainder

/-! Exact actual boundary cover: central component cannot have an
internal boundary point in the open remainder. Inside the outer
box, each boundary point belongs to an actual cut obstacle, and
each spatial seam misses the actual periodic Cantor carrier by
the exact half-integer scale. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Metric
set_option maxHeartbeats 1200000

lemma actual_component_frontier_outside {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)(z:SpaceTime n):
    frontier (connectedComponentIn Ω z)⊆Ωᶜ:=by
  intro x hx hIn
  let U:=connectedComponentIn Ω z
  have hU:=actual_component_open hΩ z
  have hX:=actual_component_open hΩ x
  have hxX:x∈connectedComponentIn Ω x:=mem_connectedComponentIn hIn
  have hcl:x∈closure U:=frontier_subset_closure hx
  obtain ⟨v,hvX,hvU⟩:((connectedComponentIn Ω x)∩U).Nonempty:=
    (mem_closure_iff_nhds.mp hcl) _ (hX.mem_nhds hxX)
  have hEq:U=connectedComponentIn Ω x:=
    (connectedComponentIn_eq hvU).trans (connectedComponentIn_eq hvX).symm
  have hxU:x∈U:=hEq.symm ▸ hxX
  have hOut:=((hU.frontier_eq).symm ▸ hx).2
  exact hOut hxU

lemma sourceBox_closure_weak {n:ℕ}{z:SpaceTime n}(hz:z∈closure (sourceOpenBox n 1)):
    (∀i:Fin n,|z.1 i|≤1)∧|timeValue z.2|≤1:=by
  let S:Set (SpaceTime n):={z|(∀i:Fin n,|z.1 i|≤1)∧|timeValue z.2|≤1}
  have he:S=(⋂i:Fin n,{z:SpaceTime n| |z.1 i|≤1})∩{z| |timeValue z.2|≤1}:=by
    ext z;simp [S]
  have hS:IsClosed S:=by
    rw [he]
    exact (isClosed_iInter fun i=>isClosed_le (((PiLp.continuous_apply 2 _ i).comp continuous_fst).abs)
      continuous_const).inter (isClosed_le (continuous_timeValue.comp continuous_snd).abs continuous_const)
  have hSub:sourceOpenBox n 1⊆S:=fun x hx=>⟨fun i=>(hx.1 i).le,hx.2.le⟩
  exact hS.closure_subset_iff.mpr hSub hz

theorem sourceBoundedDomain_frontier_closed_cover {n:ℕ}{D:Set (SpaceTime 1)}(hD:IsCompact D)
    (hX:∀z∈D,|z.1 0|≤1)(hT:∀z∈D,0≤timeValue z.2∧timeValue z.2≤7):
    frontier (sourceBoundedDomain (n:=n) D)⊆sourceOuterFace (n+1)∪
      ⋃I:SourceStripIndex n,sourceCutStripObstacle D I:=by
  let Ω:=sourceBoundedDomain (n:=n) D
  let U:=sourceBoundedRemainder (n:=n) D
  intro x hx
  have hCl:x∈closure (sourceOpenBox (n+1) 1):=
    closure_mono (sourceBoundedDomain_subset_box D) (frontier_subset_closure hx)
  have hWeak:=sourceBox_closure_weak hCl
  by_cases hFace:x∈sourceOuterFace (n+1)
  · exact Or.inl hFace
  · right
    have hStrict:x∈sourceOpenBox (n+1) 1:=by
      refine ⟨fun i=>lt_of_le_of_ne (hWeak.1 i) (fun h=>hFace (Or.inl ⟨i,h⟩)),?_⟩
      exact lt_of_le_of_ne hWeak.2 (fun h=>hFace (Or.inr h))
    by_contra h
    have hxU:x∈U:=⟨hStrict,h⟩
    exact (actual_component_frontier_outside (sourceBoundedRemainder_open hD hX hT) (0,timeMake 0) hx) hxU

def sourceTimeStripSeam {n:ℕ}(D:Set (SpaceTime 1))(J:Bool×ℕ×Bool):Set (SpaceTime (n+1)):=
  sourceFullStripObstacle D (J.1,J.2.1,none)∩
    {z|timeValue z.2=(if J.2.2 then sourceStripUpper J.1 J.2.1 else sourceStripLower J.1 J.2.1)}

lemma sourceTimeStripSeam_measurable {n:ℕ}{D:Set (SpaceTime 1)}(hD:IsCompact D)
    (hX:∀z∈D,|z.1 0|≤1)(hT:∀z∈D,0≤timeValue z.2∧timeValue z.2≤7)(J:Bool×ℕ×Bool):
    MeasurableSet (sourceTimeStripSeam (n:=n) D J):=
  (sourceFullStripObstacle_closed hD hX hT _).measurableSet.inter
    (measurableSet_eq_fun (continuous_timeValue.measurable.comp measurable_snd) measurable_const)

lemma sourceSpatialStrip_seam_miss {n:ℕ}{D:Set (SpaceTime 1)}{C:Set ℝ}
    (hC:C⊆Icc (-1/4:ℝ) 0)(hD:∀z∈D,z.1 0∈C)
    (b:Bool)(j:ℕ)(i:Fin (n+1)){z:SpaceTime (n+1)}
    (he:z.1 i=sourceStripLower b j∨z.1 i=sourceStripUpper b j):
    z∉sourceFullStripObstacle D (b,j,some i):=by
  let I:SourceStripIndex n:=(b,j,some i)
  let ℓ:=sourceStripLength I
  have hℓ:0<ℓ:=sourceStripLength_pos I
  have hScale:0<ℓ^2:=by positivity
  have hS:√((ℓ^2:ℝ≥0):ℝ)=(ℓ:ℝ):=by push_cast;exact sqrt_sq ℓ.coe_nonneg
  have hW:sourceStripUpper b j-sourceStripLower b j=sourceStripWidth j:=sourceStripInterval_width b j
  have hℓW:4096*(ℓ:ℝ)=sourceStripWidth j:=by
    change 4096*((sourceStripWidth j/4096:ℝ≥0):ℝ)=_
    push_cast
    ring
  have hShift:sourceStripShift I=sourceStripLower b j+(ℓ:ℝ)/2:=rfl
  rcases he with he|he
  · apply actualSourceScaledPeriodic_spatial_seam i hScale (sourceStripShift I) hC hD (-1)
    rw [he,hShift,hS]
    push_cast
    ring
  · apply actualSourceScaledPeriodic_spatial_seam i hScale (sourceStripShift I) hC hD 4095
    rw [he,hShift,hS]
    push_cast
    linarith

theorem sourceBoundedDomain_frontier_cover {n:ℕ}{D:Set (SpaceTime 1)}(hD:IsCompact D)
    (hX:∀z∈D,|z.1 0|≤1)(hT:∀z∈D,0≤timeValue z.2∧timeValue z.2≤7)
    {C:Set ℝ}(hC:C⊆Icc (-1/4:ℝ) 0)(hCar:∀z∈D,z.1 0∈C):
    frontier (sourceBoundedDomain (n:=n) D)⊆sourceOuterFace (n+1)∪
      ((⋃I:SourceStripIndex n,sourceFullStripObstacle D I∩sourceStripOpen I)∪
        ⋃J:Bool×ℕ×Bool,sourceTimeStripSeam D J):=by
  intro x hx
  rcases sourceBoundedDomain_frontier_closed_cover hD hX hT hx with hf|hU
  · exact Or.inl hf
  · right
    obtain ⟨I,hI⟩:=mem_iUnion.mp hU
    by_cases hActive:x∈sourceStripOpen I
    · exact Or.inl (mem_iUnion.mpr ⟨I,hI.1,hActive⟩)
    · right
      have hClosed:=hI.2
      have hEq:sourceStripCoordinate I x=sourceStripLower I.1 I.2.1∨
          sourceStripCoordinate I x=sourceStripUpper I.1 I.2.1:=by
        by_contra! hn
        exact hActive ⟨lt_of_le_of_ne hClosed.1 hn.1.symm,lt_of_le_of_ne hClosed.2 hn.2⟩
      rcases I with ⟨b,j,i⟩
      cases i with
      | none=>
        rcases hEq with he|he
        · exact mem_iUnion.mpr ⟨(b,j,false),hI.1,he⟩
        · exact mem_iUnion.mpr ⟨(b,j,true),hI.1,he⟩
      | some i=>exact False.elim ((sourceSpatialStrip_seam_miss hC hCar b j i hEq) hI.1)

end Caloric.Actual
