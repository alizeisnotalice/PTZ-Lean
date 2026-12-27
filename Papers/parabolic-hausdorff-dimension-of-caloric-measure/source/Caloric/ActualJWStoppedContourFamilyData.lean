import Caloric.ActualJWContourMassBudget
import Caloric.ActualJWPhysicalContour
/-! The actual, simultaneous stopped-disk contour family. The local
choice type stores one genuine level curve and its exact scalar
bounds, not independent auxiliary level/gradient certificates.
Construction from the two genuine physical contour theorems is in
the separate stopped-contour selection module. Source-only. -/
noncomputable section
open scoped Classical ENNReal BigOperators
namespace Caloric.Actual
open Set Metric MeasureTheory
open JWGridSquare
namespace JWStoppingState
variable {N k:ℕ}{O A:Finset (JWGridSquare N)}

structure StoppedContourData (C:JWStoppingState N k O A)(b:ℂ)(M:ℝ)(P:JWGridSquare N) where
  bound : ℝ
  localContour : JWPhysicalLevelContour (C.contourLaw b) (C.contourCarrier b)
    (C.contourDisk b P) (contourCenter b P) (jwLogEnergy (C.contourLaw b)).toReal bound
  outer_le : localContour.outer≤3*P.side/4
  outer_unit : ball (contourCenter b P) localContour.outer⊆ball (0:ℂ) 1
  global_cap : bound≤jwAllGradientFactor*M*((N+2:ℕ):ℝ)
  small_cap : ∀ρ δ:ℝ,0<ρ→ρ≤1→0<δ→
    (C.contourLaw b (C.contourDisk b P)).toReal≤C.contourRadius P*ρ^δ→
      bound≤jwBoundaryGradientFactor*ρ^δ

variable (C:JWStoppingState N k O A)(b:ℂ){M:ℝ}
variable (q:∀i:↥C.active,StoppedContourData C b M i.val)

def stoppedContourPlateau (i:↥C.active):Set ℂ:=
  jwStarRegion (contourCenter b i.val) (q i).localContour.radius

def stoppedContourOpen (i:↥C.active):Set ℂ:=
  ball (contourCenter b i.val) (q i).localContour.outer

def stoppedContourGraph (i:↥C.active):ℝ→ℂ:=
  jwRadialGraph (contourCenter b i.val) ((q i).localContour.radius∘jwAngleDirection)

def stoppedContourSigned (i:↥C.active):ℝ:=
  jwNormalizedContourEntropy (C.contourLaw b) (C.contourCarrier b) (C.stoppedContourGraph b q i)

def stoppedContourPositive (i:↥C.active):ℝ:=
  jwNormalizedContourPositive (C.contourLaw b) (C.contourCarrier b) (C.stoppedContourGraph b q i)

theorem contourDisk_subtype_union (C:JWStoppingState N k O A)(b:ℂ):
    C.contourCarrier b=⋃i:↥C.active,C.contourDisk b i.val:=by
  rw [C.contourCarrier_eq b]
  ext z
  constructor
  · intro hz
    obtain ⟨P,hP⟩:=Set.mem_iUnion.mp hz
    obtain ⟨hPa,hzP⟩:=Set.mem_iUnion.mp hP
    exact Set.mem_iUnion.mpr ⟨⟨P,hPa⟩,hzP⟩
  · intro hz
    obtain ⟨i,hi⟩:=Set.mem_iUnion.mp hz
    exact Set.mem_iUnion.mpr ⟨i.val,Set.mem_iUnion.mpr ⟨i.property,hi⟩⟩

theorem contourDisk_subtype_pairwise (C:JWStoppingState N k O A)(b:ℂ):
    Pairwise (fun i j:↥C.active=>Disjoint (C.contourDisk b i.val) (C.contourDisk b j.val)):=by
  intro i j hij
  exact C.contourDisks_disjoint b i.property j.property (fun h=>hij (Subtype.ext h))

theorem stoppedContour_geometry (hk:2≤k)
    (hBound:C.contourCarrier b⊆closedBall (0:ℂ) (1/2:ℝ)):
    Pairwise (fun i j=>Disjoint (C.stoppedContourPlateau b q i) (C.stoppedContourPlateau b q j))∧
    C.contourCarrier b⊆⋃i,interior (C.stoppedContourPlateau b q i)∧
    (∀i j:↥C.active,i≠j→Disjoint (C.stoppedContourOpen b q i) (C.stoppedContourPlateau b q j))∧
    (∀i,C.stoppedContourOpen b q i⊆ball (0:ℂ) 1)∧
    (∀i,contourCenter b i.val∈C.stoppedContourPlateau b q i):=by
  obtain ⟨hDis,hCover,hOther,_⟩:=C.contourFamily_geometry b hk hBound
    (C.stoppedContourPlateau b q) (fun i=>(q i).localContour.outer)
    (fun i=>(q i).localContour.plateau_inside) (fun i=>(q i).outer_le)
    (fun i=>(q i).localContour.physical_interior)
  refine ⟨hDis,hCover,hOther,fun i=>(q i).outer_unit,?_⟩
  intro i
  apply interior_subset ((q i).localContour.physical_interior ?_)
  exact mem_closedBall_self (C.contourRadius_bounds i.property).1.le

theorem stoppedContour_outer_disjoint (hk:2≤k):
    Pairwise (fun i j=>Disjoint (C.stoppedContourOpen b q i) (C.stoppedContourOpen b q j)):=by
  intro i j hne
  have hD:=C.contourCellBalls_disjoint b hk i.property j.property
    (fun h=>hne (Subtype.ext h))
  have hSub(i:↥C.active):C.stoppedContourOpen b q i⊆contourCellBall b i.val:=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (q i).outer_le)
  exact (hD.mono_left (hSub i)).mono_right (hSub j)

theorem stoppedContour_positive_total (hN:0<N)(hM:1≤M)
    (hNe:C.active.Nonempty)
    (hBound:C.contourCarrier b⊆closedBall (0:ℂ) (1/2:ℝ)):
    ∑i,C.stoppedContourPositive b q i≤
      Real.log ((max 1 (3*jwAllGradientFactor/Real.log 2))*M^2*
        Real.log (1/(1/2:ℝ)^N)):=by
  apply C.contourPositive_entropy_sum_bound b hNe hBound hN hM (fun i=>(q i).bound)
    (C.stoppedContourPositive b q)
  · exact fun i=>(q i).localContour.bound_pos
  · exact fun i=>(q i).global_cap
  · exact fun i=>(q i).localContour.positive_entropy_bound

theorem stoppedContour_small_gradient (i:↥C.active){ρ δ:ℝ}
    (hρ:0<ρ)(hρ1:ρ≤1)(hδ:0<δ)
    (hSmall:(C.actualStateLaw i.val.cell).toReal≤C.contourRadius i.val*ρ^δ):
    (q i).bound≤jwBoundaryGradientFactor*ρ^δ:=by
  apply (q i).small_cap ρ δ hρ hρ1 hδ
  rw [C.contourLaw_measure_disk b i.property]
  exact hSmall

end JWStoppingState
#print axioms JWStoppingState.contourDisk_subtype_union
#print axioms JWStoppingState.contourDisk_subtype_pairwise
#print axioms JWStoppingState.stoppedContour_geometry
#print axioms JWStoppingState.stoppedContour_outer_disjoint
#print axioms JWStoppingState.stoppedContour_positive_total
#print axioms JWStoppingState.stoppedContour_small_gradient
end Caloric.Actual
