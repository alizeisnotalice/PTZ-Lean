import Caloric.ActualJointFamilyDensity
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! A simultaneous a.e. conditional law identity, from actual
rectangle integrals and bounded-interval finite section masses.
Only rational intervals are used in the exceptional set; no
uncountable intersection of a.e. statements is needed. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 750000

def actualRationalIntervalFamily:Set (Set ℝ):=
  {E|∃(u v:ℚ),(u:ℝ)<(v:ℝ)∧Ioc (u:ℝ) (v:ℝ)=E}

theorem actualRationalInterval_generates:
    (inferInstance:MeasurableSpace ℝ)=MeasurableSpace.generateFrom actualRationalIntervalFamily:=by
  rw [BorelSpace.measurable_eq (α:=ℝ)]
  unfold actualRationalIntervalFamily
  simpa only [exists_range_iff] using
    (Rat.denseRange_cast (𝕜:=ℝ)).borel_eq_generateFrom_Ioc_mem

def actualRationalWindow (n:ℕ):Set ℝ:=Ioc (-((n:ℝ)+1)) ((n:ℝ)+1)

theorem actualRationalWindow_cover:⋃n,actualRationalWindow n=univ:=by
  ext x
  simp only [mem_iUnion,mem_univ,iff_true]
  obtain ⟨n,hn⟩:=exists_nat_gt |x|
  exact ⟨n,by unfold actualRationalWindow;constructor <;> linarith [le_abs_self x,neg_abs_le x]⟩

theorem actualRationalWindow_mem(n:ℕ):actualRationalWindow n∈actualRationalIntervalFamily:=by
  refine ⟨-((n:ℚ)+1),(n:ℚ)+1,?_,?_⟩ <;> push_cast
  · have hn:0≤(n:ℝ):=Nat.cast_nonneg _
    linarith
  · rfl

theorem actual_conditional_measure_equality {W:Type*}[MeasurableSpace W]
    (μ:Measure W)[SigmaFinite μ](P Q:W→Measure ℝ)
    (hP:∀u v:ℚ,Measurable (fun w=>P w (Ioc (u:ℝ) (v:ℝ))))
    (hQ:∀u v:ℚ,Measurable (fun w=>Q w (Ioc (u:ℝ) (v:ℝ))))
    (hEq:∀(E:Set W),MeasurableSet E→∀u v:ℚ,
      (∫⁻w in E,P w (Ioc (u:ℝ) (v:ℝ))∂μ)=
        ∫⁻w in E,Q w (Ioc (u:ℝ) (v:ℝ))∂μ)
    (hFinite:∀ᵐw∂μ,∀n,P w (actualRationalWindow n)≠⊤):
    P=ᵐ[μ]Q:=by
  have hI:∀u v:ℚ,(fun w=>P w (Ioc (u:ℝ) (v:ℝ)))=ᵐ[μ]
      (fun w=>Q w (Ioc (u:ℝ) (v:ℝ))):=fun u v=>
    ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (hP u v) (hQ u v) (fun E hE _=>hEq E hE u v)
  have hAll:∀ᵐw∂μ,∀u v:ℚ,P w (Ioc (u:ℝ) (v:ℝ))=Q w (Ioc (u:ℝ) (v:ℝ)):=
    ae_all_iff.mpr (fun u=>ae_all_iff.mpr (hI u))
  filter_upwards [hAll,hFinite] with w hw hf
  apply Measure.ext_of_generateFrom_of_iUnion actualRationalIntervalFamily actualRationalWindow
    actualRationalInterval_generates (isPiSystem_Ioc (fun r:ℚ=>(r:ℝ)) (fun r:ℚ=>(r:ℝ)))
    actualRationalWindow_cover actualRationalWindow_mem hf
  rintro _ ⟨u,v,_,rfl⟩
  exact hw u v

end Caloric.Actual
