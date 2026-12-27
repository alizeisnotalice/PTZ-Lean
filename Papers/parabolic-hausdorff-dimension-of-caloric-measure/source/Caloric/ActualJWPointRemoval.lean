import Caloric.ActualJWPointPolar

/-! Actual full bounded-domain law unchanged by removing the
polar point zero. Along almost every original path, the punctured
first exit is not zero and hence is the same original first exit.
No equality of laws is assumed beyond the already separately
established zero mass of the singleton. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter Metric MeasureTheory

theorem jw_harmonic_remove_zero_eq {D:Set (Spatial 2)}
    (hD:IsOpen D)(hB:Bornology.IsBounded D){x:Spatial 2}(hx:x∈D)(hx0:x≠0)
    (hPolar:harmonicMeasure (D\{0}) x {0}=0):
    harmonicMeasure (D\{0}) x=harmonicMeasure D x:=by
  let U:=D\({0}:Set (Spatial 2))
  let P:=wienerMeasure 2
  have hU:IsOpen U:=hD.sdiff isClosed_singleton
  have hUB:Bornology.IsBounded U:=hB.subset diff_subset
  have hxU:x∈U:=⟨hx,hx0⟩
  have hFinU:∀ᵐp∂P,harmonicExitTime U x p≠∞:=
    ellipticExitTime_finite_all (by norm_num) hU hUB x
  have hFinD:∀ᵐp∂P,harmonicExitTime D x p≠∞:=
    ellipticExitTime_finite_all (by norm_num) hD hB x
  have hUP:harmonicMeasure U x=Measure.map (harmonicExitPoint U x) P:=by
    unfold harmonicMeasure
    rw [Measure.restrict_eq_self_of_ae_mem hFinU]
  have hDP:harmonicMeasure D x=Measure.map (harmonicExitPoint D x) P:=by
    unfold harmonicMeasure
    rw [Measure.restrict_eq_self_of_ae_mem hFinD]
  change harmonicMeasure U x {0}=0 at hPolar
  rw [hUP,Measure.map_apply (harmonicExitPoint_measurable hU x)
    (measurableSet_singleton (0:Spatial 2))] at hPolar
  have hPN:∀ᵐp∂P,harmonicExitPoint U x p≠0:=ae_iff.mpr (by
    convert hPolar using 2
    ext p
    simp)
  have hSame:harmonicExitPoint U x=ᵐ[P]harmonicExitPoint D x:=by
    filter_upwards [hFinU,hPN] with p hp hne
    have hExit:=harmonic_exit_outside hU hp
    have hOut:harmonicExitPoint U x p∉D:=by
      intro hd
      exact hExit ⟨hd,hne⟩
    have hLe:harmonicExitTime U x p≤harmonicExitTime D x p:=
      exitTime_mono_domain (harmonicCylinder_open hU) (harmonicCylinder_open hD)
        (fun z hz=>hz.1) (harmonicPole x) p
    have hTraj:trajectory .forward (harmonicPole x) p (harmonicExitTime U x p).toNNReal
        ∉harmonicCylinder D:=hOut
    have hBack:harmonicExitTime D x p≤harmonicExitTime U x p:=
      (exitTime_le_of_outside_at (harmonicCylinder_open hD) (harmonicPole x) p _ hTraj).trans_eq
        (ENNReal.coe_toNNReal hp)
    rw [harmonicExitPoint_formula,harmonicExitPoint_formula,le_antisymm hLe hBack]
  change harmonicMeasure U x=harmonicMeasure D x
  rw [hUP,hDP]
  exact Measure.map_congr hSame

theorem jwComplexExit_remove_zero_eq {D:Set ℂ}(hD:IsOpen D)(hB:Bornology.IsBounded D)
    {x:ℂ}(hx:x∈D)(hx0:x≠0)(hPolar:jwComplexExit (D\{0}) x {0}=0):
    jwComplexExit (D\{0}) x=jwComplexExit D x:=by
  let U:=diskCoordinate ⁻¹' D
  have hU:IsOpen U:=hD.preimage diskCoordinate.continuous
  have hUB:Bornology.IsBounded U:=complexChart_bounded hB
  have hEq:diskCoordinate ⁻¹' (D\({0}:Set ℂ))=U\{0}:=by
    ext y; simp [U]
  have hX:diskCoordinate.symm x∈U:=by simpa [U] using hx
  have hX0:diskCoordinate.symm x≠0:=fun he=>hx0 (by simpa using congrArg diskCoordinate he)
  have hZero:(diskCoordinate:Spatial 2→ℂ) ⁻¹' {0}={0}:=by ext y;simp
  unfold jwComplexExit at hPolar ⊢
  rw [Measure.map_apply diskCoordinate.continuous.measurable (measurableSet_singleton (0:ℂ)),hEq,hZero] at hPolar
  rw [hEq,jw_harmonic_remove_zero_eq hU hUB hX hX0 hPolar]

end Caloric.Actual
