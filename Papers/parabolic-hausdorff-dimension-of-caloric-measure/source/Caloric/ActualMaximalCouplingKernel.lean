import Caloric.ActualMaximalCoupling
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.MeasureTheory.Measure.SubFinite
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.Composition.MapComap

/-! Measurable family of the explicit maximal coupling. Genuine
kernel Radon–Nikodym derivatives give the true residual measures;
there is no arbitrary nonmeasurable choice of per-state couplings.
This is needed for repeated actual release couplings in Lemma8. -/
noncomputable section
open scoped ENNReal
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function

variable {X Y:Type*}[MeasurableSpace X][MeasurableSpace Y][MeasurableEq Y]
    [MeasurableSpace.CountablyGenerated Y]

def actualResidualKernel (κ η:Kernel X Y)[IsFiniteKernel κ][IsFiniteKernel η]:Kernel X Y:=
  (κ+η).withDensity (fun x y=>κ.rnDeriv (κ+η) x y-η.rnDeriv (κ+η) x y)

lemma actualResidualKernel_apply (κ η:Kernel X Y)[IsFiniteKernel κ][IsFiniteKernel η](x:X):
    actualResidualKernel κ η x=κ x-η x := by
  have hMeas:Measurable (Function.uncurry fun x y=>κ.rnDeriv (κ+η) x y-η.rnDeriv (κ+η) x y):=
    (Kernel.measurable_rnDeriv κ _).sub (Kernel.measurable_rnDeriv η _)
  have hκ:κ x≪(κ+η) x:=Measure.absolutelyContinuous_of_le (by rw [Kernel.add_apply];exact Measure.le_add_right le_rfl)
  have hη:η x≪(κ+η) x:=Measure.absolutelyContinuous_of_le (by rw [Kernel.add_apply];exact Measure.le_add_left le_rfl)
  have hκ':((κ+η) x).withDensity (κ.rnDeriv (κ+η) x)=κ x := by
    rw [←Kernel.withDensity_apply _ (κ.measurable_rnDeriv _)]
    exact Kernel.withDensity_rnDeriv_eq hκ
  have hη':((κ+η) x).withDensity (η.rnDeriv (κ+η) x)=η x := by
    rw [←Kernel.withDensity_apply _ (η.measurable_rnDeriv _)]
    exact Kernel.withDensity_rnDeriv_eq hη
  letI:IsFiniteMeasure (((κ+η) x).withDensity (η.rnDeriv (κ+η) x)):=by rw [hη'];infer_instance
  unfold actualResidualKernel
  rw [Kernel.withDensity_apply _ hMeas]
  change ((κ+η) x).withDensity (κ.rnDeriv (κ+η) x-η.rnDeriv (κ+η) x)=_
  rw [Measure.withDensity_sub (κ.measurable_rnDeriv_right _ _) (η.measurable_rnDeriv_right _ _),hκ',hη']

instance actualResidualKernel_finite (κ η:Kernel X Y)[IsFiniteKernel κ][IsFiniteKernel η]:
    IsFiniteKernel (actualResidualKernel κ η) := by
  apply isFiniteKernel_of_le (ν:=κ)
  intro x S
  rw [actualResidualKernel_apply]
  exact Measure.sub_le S

def actualCommonKernel (κ η:Kernel X Y)[IsFiniteKernel κ][IsFiniteKernel η]:Kernel X Y:=
  actualResidualKernel κ (actualResidualKernel κ η)

lemma actualCommonKernel_apply (κ η:Kernel X Y)[IsFiniteKernel κ][IsFiniteKernel η](x:X):
    actualCommonKernel κ η x=commonCouplingPart (κ x) (η x) := by
  unfold actualCommonKernel commonCouplingPart
  rw [actualResidualKernel_apply,actualResidualKernel_apply]

def actualMaximalCouplingKernel (κ η:Kernel X Y)[IsMarkovKernel κ][IsMarkovKernel η]:Kernel X (Y×Y) :=
  ⟨fun x=>actualMaximalCoupling (κ x) (η x),by
    apply Measure.measurable_of_measurable_coe
    intro S hS
    let q:=actualResidualKernel κ η
    let r:=actualResidualKernel η κ
    let c:=actualCommonKernel κ η
    have hD:Measurable (fun y:Y=>(y,y)):=measurable_id.prodMk measurable_id
    have hC:Measurable (fun x=>Measure.map (fun y:Y=>(y,y)) (c x) S):=by
      simp_rw [Measure.map_apply hD hS]
      exact Kernel.measurable_coe _ (hD hS)
    have hM:Measurable (fun x=>(q x univ)⁻¹):=(Kernel.measurable_coe q MeasurableSet.univ).inv
    have hP:Measurable (fun x=>(q x).prod (r x) S):=by
      simp_rw [←Kernel.prod_apply]
      exact Kernel.measurable_coe _ hS
    have he(x:X):actualMaximalCoupling (κ x) (η x) S=
        Measure.map (fun y:Y=>(y,y)) (c x) S+(q x univ)⁻¹*(q x).prod (r x) S := by
      unfold actualMaximalCoupling couplingResidualMass q r c
      rw [actualResidualKernel_apply,actualResidualKernel_apply,actualCommonKernel_apply,Measure.add_apply,Measure.smul_apply]
      rfl
    simp_rw [he]
    exact hC.add (hM.mul hP)⟩

lemma actualMaximalCouplingKernel_marginals (κ η:Kernel X Y)[IsMarkovKernel κ][IsMarkovKernel η](x:X):
    (actualMaximalCouplingKernel κ η x).fst=κ x∧
    (actualMaximalCouplingKernel κ η x).snd=η x :=
  actual_maximal_coupling_marginals (κ x) (η x)

instance actualMaximalCouplingKernel_markov (κ η:Kernel X Y)[IsMarkovKernel κ][IsMarkovKernel η]:
    IsMarkovKernel (actualMaximalCouplingKernel κ η) := by
  constructor
  intro x
  constructor
  have h:((actualMaximalCouplingKernel κ η) x).fst=κ x:=(actualMaximalCouplingKernel_marginals κ η x).1
  have hU:=congrArg (fun μ:Measure Y=>μ univ) h
  rw [Measure.fst_apply MeasurableSet.univ,preimage_univ] at hU
  exact hU.trans measure_univ

theorem actualMaximalCouplingKernel_mismatch (κ η:Kernel X Y)[IsMarkovKernel κ][IsMarkovKernel η](x:X):
    2*(actualMaximalCouplingKernel κ η x) {z:Y×Y|z.1≠z.2}≤signedMeasureTV (κ x) (η x) :=
  actual_maximal_coupling_mismatch (κ x) (η x)

end Caloric.Actual
