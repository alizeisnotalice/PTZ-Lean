import Caloric.ActualBaseBadCarrier
import Caloric.ActualImmediateAffineTransfer

/-! Actual positive-lag immediate return in a periodic union,
then through the full coordinate/space/time scaling used by the
source. Individual copies are closed; the starting point lies outside
the exceptional carrier of the same copy. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Function
set_option maxHeartbeats 1500000

theorem actualImmediateReturn_mono_domain {n:ℕ}(c:Clock){U V:Set (SpaceTime n)}
    (h:U⊆V)(z:SpaceTime n):
    actualImmediateReturn c V z⊆actualImmediateReturn c U z:=by
  intro p hp ε hε
  obtain ⟨t,ht,hεt,hHit⟩:=hp ε hε
  exact ⟨t,ht,hεt,fun hMem=>hHit (h hMem)⟩

theorem actualImmediateReturn_shrink_domain {n:ℕ}(c:Clock){U V:Set (SpaceTime n)}
    (h:U⊆V)(z:SpaceTime n)(hReg:wienerMeasure n (actualImmediateReturn c V z)=1):
    wienerMeasure n (actualImmediateReturn c U z)=1:=by
  refine le_antisymm ((measure_mono (subset_univ _)).trans_eq measure_univ) ?_
  rw [←hReg]
  exact measure_mono (actualImmediateReturn_mono_domain c h z)

theorem actual_periodic_immediate_outside {D E:Set (SpaceTime 1)}(hD:IsCompact D)
    (hReg:∀c:Clock,∀z∈D,z∉E→wienerMeasure 1 (actualImmediateReturn c Dᶜ z)=1)
    (c:Clock)(z:SpaceTime 1)(hz:z∈actualPeriodicObstacle D)
    (hGood:z∉actualPeriodicObstacle E):
    wienerMeasure 1 (actualImmediateReturn c (actualPeriodicObstacle D)ᶜ z)=1:=by
  obtain ⟨⟨j,m,b⟩,y,hy,rfl⟩:=mem_iUnion.mp hz
  let a:=renewalScalarPoint (j:ℝ)
  let t:=16*(m:ℝ)-15/2
  have hyE:y∉actualPeriodicBase E b:=by
    intro h
    apply hGood
    exact mem_iUnion.2 ⟨(j,m,b),y,h,rfl⟩
  have hBC:IsCompact (actualPeriodicBase D b):=actualPeriodicBase_compact hD b
  have hBase:wienerMeasure 1 (actualImmediateReturn c (actualPeriodicBase D b)ᶜ y)=1:=by
    cases b
    · exact hReg c y (by simpa [actualPeriodicBase] using hy)
        (by simpa [actualPeriodicBase] using hyE)
    · obtain ⟨v,hv,rfl⟩:y∈actualBlockReflect 15 '' D:=by simpa [actualPeriodicBase] using hy
      have hvE:v∉E:=by
        intro h
        apply hyE
        simpa [actualPeriodicBase] using mem_image_of_mem (actualBlockReflect 15) h
      have h:=actual_immediate_reflect 15 c hD.isClosed.isOpen_compl
        (show (Dᶜ)ᶜ.Nonempty by rw [compl_compl];exact ⟨v,hv⟩) (actualBlockReflect 15 v)
      rw [actualBlockReflect_involutive] at h
      have hSet:(actualPeriodicBase D true)ᶜ=actualBlockReflect 15 ⁻¹' Dᶜ:=by
        simp [actualPeriodicBase,actualBlockReflect_image]
      rw [hSet,h]
      exact hReg (oppositeClock c) v hv hvE
  let Z:=actualPeriodicTranslation j m y
  let U:=(actualPeriodicCopy D (j,m,b))ᶜ
  have hC:((actualPeriodicBase D b)ᶜ)ᶜ.Nonempty:=by rw [compl_compl];exact ⟨y,hy⟩
  have hEq:U=actualBlockTranslate (-a) (-t) ⁻¹' (actualPeriodicBase D b)ᶜ:=by
    unfold U actualPeriodicCopy actualPeriodicTranslation
    rw [actualBlockTranslate_image] <;> rfl
  have hTrans:wienerMeasure 1 (actualImmediateReturn c U Z)=1:=by
    rw [hEq,actual_immediate_translate (-a) (-t) c hBC.isClosed.isOpen_compl hC]
    change wienerMeasure 1 (actualImmediateReturn c (actualPeriodicBase D b)ᶜ
      (actualBlockTranslate (-a) (-t) (actualBlockTranslate a t y)))=1
    rwa [actualBlockTranslate_inverse]
  apply actualImmediateReturn_shrink_domain c (V:=U) _ Z hTrans
  intro w hw hwCopy
  exact hw (mem_iUnion.2 ⟨(j,m,b),hwCopy⟩)

theorem actual_scaled_periodic_immediate_outside {n:ℕ}(i:Fin (n+1)){d:ℝ≥0}
    (hd:0<d)(a:ℝ){D E:Set (SpaceTime 1)}(hD:IsCompact D)
    (hX:∀z∈D,|z.1 0|≤1)(hT:∀z∈D,0≤timeValue z.2∧timeValue z.2≤7)
    (hReg:∀c:Clock,∀z∈D,z∉E→wienerMeasure 1 (actualImmediateReturn c Dᶜ z)=1)
    (c:Clock)(z:SpaceTime (n+1))(hz:z∈actualSourceScaledPeriodic i d a D)
    (hGood:z∉actualSourceScaledPeriodic i d a E):
    wienerMeasure (n+1) (actualImmediateReturn c (actualSourceScaledPeriodic i d a D)ᶜ z)=1:=by
  let U:=(actualPeriodicObstacle D)ᶜ
  let V:=actualCoordinateProject i ⁻¹' U
  let T:=actualBlockTranslate (-(actualPeriodicAxisShift i a)) 0
  let N:=actualParabolicNormalize (n:=n+1) d
  have hU:IsOpen U:=(actualPeriodicObstacle_closed hD hX hT).isOpen_compl
  have hV:IsOpen V:=hU.preimage (actualCoordinateProject_continuous i)
  have h1:actualCoordinateProject i (N (T z))∉U:=by
    change ¬actualCoordinateProject i (N (T z))∉actualPeriodicObstacle D
    exact not_not_intro hz
  have hUC:Uᶜ.Nonempty:=⟨actualCoordinateProject i (N (T z)),h1⟩
  have hVC:Vᶜ.Nonempty:=⟨N (T z),h1⟩
  have hNVC:(N⁻¹'V)ᶜ.Nonempty:=⟨T z,h1⟩
  change wienerMeasure (n+1) (actualImmediateReturn c (T⁻¹'(N⁻¹'V)) z)=1
  change wienerMeasure (n+1) (actualImmediateReturn c
      (actualBlockTranslate (-(actualPeriodicAxisShift i a)) 0 ⁻¹' (N⁻¹'V)) z)=1
  rw [actual_immediate_translate _ _ c (hV.preimage (actualParabolicNormalize_continuous d)) hNVC]
  change wienerMeasure (n+1) (actualImmediateReturn c (actualParabolicNormalize d ⁻¹' V) (T z))=1
  rw [actual_immediate_scale hd c hV hVC]
  change wienerMeasure (n+1) (actualImmediateReturn c (actualCoordinateProject i ⁻¹' U) (N (T z)))=1
  rw [actual_immediate_coordinate_lift i c hU hUC]
  exact actual_periodic_immediate_outside hD hReg c _ hz hGood

end Caloric.Actual
