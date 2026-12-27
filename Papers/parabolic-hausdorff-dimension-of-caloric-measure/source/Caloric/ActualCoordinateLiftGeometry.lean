import Caloric.ActualAllPoleBackwardBlock

/-! Actual arbitrary coordinate decomposition, preserving the chosen
space-time coordinate and the independent transverse Euclidean path.
No proxy coordinate/law. Source-only until compilation. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real Metric
set_option maxHeartbeats 1600000

def actualCoordinateProject {n:ℕ}(i:Fin (n+1))(z:SpaceTime (n+1)):SpaceTime 1:=
  (renewalScalarPoint (z.1 i),z.2)

def actualCoordinateDrop {n:ℕ}(i:Fin (n+1))(x:Spatial (n+1)):Spatial n:=
  WithLp.toLp 2 (fun j=>x (i.succAbove j))

def actualCoordinateMerge {n:ℕ}(i:Fin (n+1))(w:SpaceTime 1×Spatial n):SpaceTime (n+1):=
  (WithLp.toLp 2 (i.insertNth (w.1.1 0) (fun j=>w.2 j)),w.1.2)

theorem actualCoordinateProject_continuous {n:ℕ}(i:Fin (n+1)):
    Continuous (actualCoordinateProject i):=by
  unfold actualCoordinateProject
  exact (renewalScalarPoint_continuous.comp ((PiLp.continuous_apply 2 _ i).comp continuous_fst)).prodMk continuous_snd

theorem actualCoordinateDrop_continuous {n:ℕ}(i:Fin (n+1)):
    Continuous (actualCoordinateDrop i):=by
  unfold actualCoordinateDrop
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j=>PiLp.continuous_apply 2 _ _)

theorem actualCoordinateMerge_continuous {n:ℕ}(i:Fin (n+1)):
    Continuous (actualCoordinateMerge i):=by
  apply Continuous.prodMk _ (continuous_snd.comp continuous_fst)
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro j
  by_cases hj:j=i
  · subst j
    simp only [Fin.insertNth_apply_same]
    exact (PiLp.continuous_apply 2 (fun _:Fin 1=>ℝ) 0).comp (continuous_fst.comp continuous_fst)
  · obtain ⟨k,rfl⟩:=Fin.exists_succAbove_eq hj
    simp only [Fin.insertNth_apply_succAbove]
    exact (PiLp.continuous_apply 2 (fun _:Fin n=>ℝ) k).comp (continuous_snd:Continuous (Prod.snd:SpaceTime 1×Spatial n→Spatial n))

theorem actualCoordinateProject_merge {n:ℕ}(i:Fin (n+1))(w:SpaceTime 1×Spatial n):
    actualCoordinateProject i (actualCoordinateMerge i w)=w.1:=by
  apply Prod.ext
  · change renewalScalarPoint (Fin.insertNth (α:=fun _=>ℝ) i (w.1.1 0) (fun j=>w.2 j) i)=w.1.1
    rw [Fin.insertNth_apply_same,renewalScalarPoint_coord_inverse]
  · rfl

theorem actualCoordinateDrop_merge {n:ℕ}(i:Fin (n+1))(w:SpaceTime 1×Spatial n):
    actualCoordinateDrop i (actualCoordinateMerge i w).1=w.2:=by
  ext j
  change Fin.insertNth (α:=fun _=>ℝ) i (w.1.1 0) (fun j=>w.2 j) (i.succAbove j)=w.2 j
  exact Fin.insertNth_apply_succAbove i _ _ j

theorem actualCoordinateMerge_split {n:ℕ}(i:Fin (n+1))(z:SpaceTime (n+1)):
    actualCoordinateMerge i (actualCoordinateProject i z,actualCoordinateDrop i z.1)=z:=by
  apply Prod.ext
  · ext j
    change Fin.insertNth (α:=fun _=>ℝ) i (z.1 i) (fun j=>z.1 (i.succAbove j)) j=z.1 j
    by_cases hj:j=i
    · subst j
      exact Fin.insertNth_apply_same i _ _
    · obtain ⟨k,rfl⟩:=Fin.exists_succAbove_eq hj
      exact Fin.insertNth_apply_succAbove i _ _ k
  · rfl

def actualSinglePath (p:RealPath):SpatialPath 1 where
  toFun:=fun t=>renewalScalarPoint (p t)
  continuous_toFun:=renewalScalarPoint_continuous.comp p.continuous

theorem actualSinglePath_measurable:Measurable actualSinglePath:=by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact renewalScalarPoint_continuous.measurable.comp (ContinuousMap.measurable_eval t)

theorem actualSinglePath_wiener_map:
    Measure.map actualSinglePath realWienerMeasure=wienerMeasure 1:=by
  rw [←scalarPath_wiener_map 1 0,Measure.map_map actualSinglePath_measurable (scalarPath_measurable 0)]
  have he:actualSinglePath∘scalarPath 0=id:=by
    funext p
    apply ContinuousMap.ext
    intro t
    exact renewalScalarPoint_coord_inverse _
  rw [he,Measure.map_id]

def actualSplitPath {n:ℕ}(i:Fin (n+1))(p:SpatialPath (n+1)):SpatialPath 1×SpatialPath n:=
  (actualSinglePath (scalarPath i p),pathFromCoords (fun j=>scalarPath (i.succAbove j) p))

theorem actualSplitPath_measurable {n:ℕ}(i:Fin (n+1)):Measurable (actualSplitPath i):=by
  unfold actualSplitPath
  exact (actualSinglePath_measurable.comp (scalarPath_measurable i)).prodMk
    (pathFromCoords_measurable.comp (measurable_pi_iff.mpr fun j=>scalarPath_measurable _))

/-- Genuine independent Wiener factors for arbitrary coordinate i. -/
theorem actualSplitPath_wiener_map {n:ℕ}(i:Fin (n+1)):
    Measure.map (actualSplitPath i) (wienerMeasure (n+1))=
      (wienerMeasure 1).prod (wienerMeasure n):=by
  let e:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>RealPath) i
  have he:=measurePreserving_piFinSuccAbove (fun _:Fin (n+1)=>realWienerMeasure) i
  unfold wienerMeasure
  rw [Measure.map_map (actualSplitPath_measurable i) pathFromCoords_measurable]
  have hcomp:actualSplitPath i∘pathFromCoords=(Prod.map actualSinglePath (@pathFromCoords n))∘e:=by
    funext p
    apply Prod.ext
    · change actualSinglePath (scalarPath i (pathFromCoords p))=actualSinglePath (p i)
      rw [scalarPath_pathFromCoords]
    · change pathFromCoords (fun j=>scalarPath (i.succAbove j) (pathFromCoords p))=pathFromCoords (fun j=>p (i.succAbove j))
      simp_rw [scalarPath_pathFromCoords]
  rw [hcomp,←Measure.map_map (actualSinglePath_measurable.prodMap pathFromCoords_measurable) e.measurable]
  change Measure.map _ (Measure.map e (Measure.pi (fun _:Fin (n+1)=>realWienerMeasure)))=_
  rw [he.map_eq,←Measure.map_prod_map _ _ actualSinglePath_measurable pathFromCoords_measurable,actualSinglePath_wiener_map]
  rfl

theorem actualCoordinateProject_trajectory {n:ℕ}(i:Fin (n+1))(c:Clock)
    (z:SpaceTime (n+1))(p:SpatialPath (n+1))(u:ℝ≥0):
    actualCoordinateProject i (trajectory c z p u)=
      trajectory c (actualCoordinateProject i z) (actualSplitPath i p).1 u:=by
  apply Prod.ext _ rfl
  ext j
  rfl

theorem actualCoordinateDrop_trajectory {n:ℕ}(i:Fin (n+1))(c:Clock)
    (z:SpaceTime (n+1))(p:SpatialPath (n+1))(u:ℝ≥0):
    actualCoordinateDrop i (trajectory c z p u).1=
      actualCoordinateDrop i z.1+√(2:ℝ) • (actualSplitPath i p).2 u:=by
  ext j
  rfl

theorem actualCoordinate_exitTime {n:ℕ}(i:Fin (n+1))(c:Clock)(Ω:Set (SpaceTime 1))
    (z:SpaceTime (n+1))(p:SpatialPath (n+1)):
    exitTime c (actualCoordinateProject i ⁻¹' Ω) z p=
      exitTime c Ω (actualCoordinateProject i z) (actualSplitPath i p).1:=by
  have he:hitTimes c (actualCoordinateProject i ⁻¹' Ω) z p=
      hitTimes c Ω (actualCoordinateProject i z) (actualSplitPath i p).1:=by
    ext u
    change (actualCoordinateProject i (trajectory c z p u)∉Ω)↔_
    rw [actualCoordinateProject_trajectory]
    rfl
  simp only [exitTime,he]

theorem actualCoordinate_exitPoint {n:ℕ}(i:Fin (n+1))(c:Clock)(Ω:Set (SpaceTime 1))
    (z:SpaceTime (n+1))(p:SpatialPath (n+1)):
    exitPoint c (actualCoordinateProject i ⁻¹' Ω) z p=
      actualCoordinateMerge i (exitPoint c Ω (actualCoordinateProject i z) (actualSplitPath i p).1,
      actualCoordinateDrop i z.1+√(2:ℝ) • (actualSplitPath i p).2
        (exitTime c Ω (actualCoordinateProject i z) (actualSplitPath i p).1).toNNReal):=by
  unfold exitPoint
  rw [actualCoordinate_exitTime]
  rw [←actualCoordinateProject_trajectory,←actualCoordinateDrop_trajectory (c:=c)]
  exact (actualCoordinateMerge_split i _).symm

end Caloric.Actual
