import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
open Set Filter MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace GS.SphericalEmpirical
set_option maxHeartbeats 2200000

lemma bounded_integrable {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    {X:Ω→ℝ} (hX:Measurable X) (R:ℝ) (hr:∀ x,|X x| ≤ R) : Integrable X μ :=
  (integrable_const R).mono' hX.aestronglyMeasurable (Eventually.of_forall fun x=>by rw [Real.norm_eq_abs];exact hr x)

lemma boundedExp_integrable {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    {X:Ω→ℝ} (hX:Measurable X) (R s:ℝ) (hr:∀ x,|X x| ≤ R) :
    Integrable (fun x=>Real.exp (s*X x)) μ := by
  apply bounded_integrable μ ((Real.continuous_exp.measurable).comp (measurable_const.mul hX)) (Real.exp (|s| * R))
  intro x
  rw [Function.comp_apply,abs_of_nonneg (Real.exp_pos _).le]
  apply Real.exp_le_exp.mpr
  exact (le_abs_self _).trans (by rw [abs_mul];exact mul_le_mul_of_nonneg_left (hr x) (abs_nonneg _))

/-- Direct probability-space bounded-variable MGF, via convexity of exp
on the chord and the exact mean-zero identity. -/
theorem bounded_mgf_measure {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (X:Ω→ℝ) (hX:Measurable X) (R:ℝ) (hR:0<R) (bounds:∀ x,X x∈Icc (0:ℝ) R) (s:ℝ) :
    (∫ x,Real.exp (s*(X x-∫ y,X y ∂μ)) ∂μ) ≤ Real.exp (s^2*R^2/2) := by
  let u:=∫ y,X y ∂μ
  let Y (x:Ω):=X x-u
  have hXi : Integrable X μ := bounded_integrable μ hX R (fun x=>by rw [abs_of_nonneg (bounds x).1];exact (bounds x).2)
  have hu0:0 ≤ u := integral_nonneg fun x=>(bounds x).1
  have hu1:u ≤ R := by have H:=integral_mono hXi (integrable_const R) (fun x=>(bounds x).2);simpa using H
  have hY:Measurable Y := hX.sub measurable_const
  have hYi:Integrable Y μ := hXi.sub (integrable_const u)
  have hY0 : ∫ x,Y x ∂μ=0 := by
    change (∫ x,X x-u ∂μ)=0
    rw [integral_sub hXi (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul,sub_self]
  have hYr (x:Ω) : |Y x| ≤ R := by unfold Y;exact abs_le.mpr ⟨by linarith [(bounds x).1],by linarith [(bounds x).2]⟩
  let A (x:Ω):=(1+Y x/R)/2
  let B (x:Ω):=(1-Y x/R)/2
  have ha (x:Ω):0 ≤ A x := by
    dsimp[A];have H: -1 ≤ Y x/R := (le_div_iff₀ hR).mpr (by linarith [(abs_le.mp (hYr x)).1]);linarith
  have hb (x:Ω):0 ≤ B x := by
    dsimp[B];have H: Y x/R ≤ 1 := (div_le_iff₀ hR).mpr (by linarith [(abs_le.mp (hYr x)).2]);linarith
  have hab (x:Ω):A x+B x=1 := by dsimp[A,B];ring
  have hp (x:Ω) : Real.exp (s*Y x) ≤ A x*Real.exp (s*R)+B x*Real.exp (-s*R) := by
    have H := convexOn_exp.2 (Set.mem_univ (s*R)) (Set.mem_univ (-s*R)) (ha x) (hb x) (hab x)
    simp only [smul_eq_mul] at H
    rw [show A x*(s*R)+B x*(-s*R)=s*Y x by dsimp[A,B];field_simp [hR.ne'];ring] at H
    exact H
  have haI : Integrable A μ := by
    exact ((integrable_const 1).add (hYi.div_const R)).div_const 2
  have hbI : Integrable B μ := by
    exact ((integrable_const 1).sub (hYi.div_const R)).div_const 2
  have hAi : ∫ x,A x ∂μ=1/2 := by
    unfold A
    rw [integral_div,integral_add (integrable_const _) (hYi.div_const _),integral_div,hY0]
    simp
  have hBi : ∫ x,B x ∂μ=1/2 := by
    unfold B
    rw [integral_div,integral_sub (integrable_const _) (hYi.div_const _),integral_div,hY0]
    simp
  have hInt := integral_mono (boundedExp_integrable μ hY R s hYr)
    ((haI.mul_const _).add (hbI.mul_const _)) hp
  change (∫ x,Real.exp (s*Y x) ∂μ) ≤ ∫ x,A x*Real.exp (s*R)+B x*Real.exp (-s*R) ∂μ at hInt
  rw [integral_add (haI.mul_const _) (hbI.mul_const _),integral_mul_const,integral_mul_const,hAi,hBi] at hInt
  apply hInt.trans
  have HH := Real.cosh_le_exp_half_sq (s*R)
  rw [Real.cosh_eq,show -(s*R)= -s*R by ring,mul_pow] at HH
  linarith

def sampleMeasure {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) (k:ℕ) : Measure (Fin k→Ω) :=
  Measure.pi (fun _=>μ)
instance {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ] (k:ℕ) :
    IsProbabilityMeasure (sampleMeasure μ k) := by unfold sampleMeasure;infer_instance

theorem iid_average_tail {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (k:ℕ) (X:Ω→ℝ) (hX:Measurable X) (R δ:ℝ) (hR:0<R) (hδ:0<δ) (bounds:∀ x,X x∈Icc (0:ℝ) R) :
    (sampleMeasure μ k).real {ω | (k:ℝ)*((∫ x,X x ∂μ)+δ) ≤ ∑ i,X (ω i)} ≤ Real.exp (-(k:ℝ)*δ^2/(2*R^2)) := by
  let u:=∫ x,X x ∂μ
  let Y (x:Ω):=X x-u
  let s:=δ/R^2
  let S:= {ω:Fin k→Ω | (k:ℝ)*(u+δ) ≤ ∑ i,X (ω i)}
  let F (ω:Fin k→Ω):=Real.exp (s*∑ i,Y (ω i))
  have hs:0<s := div_pos hδ (sq_pos_of_pos hR)
  have hY:Measurable Y := hX.sub measurable_const
  have hXi : Integrable X μ := bounded_integrable μ hX R (fun x=>by rw [abs_of_nonneg (bounds x).1];exact (bounds x).2)
  have hu0:0 ≤ u := integral_nonneg fun x=>(bounds x).1
  have hu1:u ≤ R := by have H:=integral_mono hXi (integrable_const R) (fun x=>(bounds x).2);simpa using H
  have hYr (x:Ω) : |Y x| ≤ R := by unfold Y;exact abs_le.mpr ⟨by linarith [(bounds x).1],by linarith [(bounds x).2]⟩
  have hFm : Measurable F := (Real.continuous_exp.measurable).comp
    (measurable_const.mul (Finset.measurable_sum _ (fun i _=>hY.comp (measurable_pi_apply i))))
  have hFi : Integrable F (sampleMeasure μ k) := by
    apply bounded_integrable (sampleMeasure μ k) hFm (Real.exp (s*(k:ℝ)*R))
    intro ω
    unfold F
    rw [abs_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_exp.mpr
    have H : ∑ i,Y (ω i) ≤ (k:ℝ)*R :=
      (Finset.sum_le_sum (g:=fun _=>R) fun i _=>(abs_le.mp (hYr (ω i))).2).trans_eq (by simp)
    exact (mul_le_mul_of_nonneg_left H hs.le).trans_eq (by ring)
  have hS:MeasurableSet S := measurableSet_le measurable_const (Finset.measurable_sum _ fun i _=>hX.comp (measurable_pi_apply i))
  have hF (ω:Fin k→Ω) (hω:ω∈S) : Real.exp (s*((k:ℝ)*δ)) ≤ F ω := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hs.le
    dsimp[Y];rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
    change (k:ℝ)*(u+δ) ≤ ∑ i,X (ω i) at hω
    linarith
  have H := (setIntegral_ge_of_const_le hS (measure_ne_top _ _) hF hFi.integrableOn).trans
    (setIntegral_le_integral hFi (Eventually.of_forall fun x=>(Real.exp_pos _).le))
  have he (ω:Fin k→Ω) : F ω=∏ i,Real.exp (s*Y (ω i)) := by
    unfold F;rw [Finset.mul_sum,Real.exp_sum]
  simp_rw [he] at H
  rw [sampleMeasure,integral_fintype_prod_eq_prod (Fin k) (fun _ x=>Real.exp (s*Y x)),Finset.prod_const,Finset.card_univ,Fintype.card_fin] at H
  have H1 := H.trans (pow_le_pow_left₀ (integral_nonneg fun _=>(Real.exp_pos _).le) (bounded_mgf_measure μ X hX R hR bounds s) k)
  change (sampleMeasure μ k).real S ≤ _
  apply (mul_le_mul_right (Real.exp_pos (s*((k:ℝ)*δ)))).mp
  rw [←Real.exp_nat_mul] at H1
  rw [←Real.exp_add]
  -- H1 has exp(s*kδ) multiplied by measure, need commute
  have hEq : -(k:ℝ)*δ^2/(2*R^2)+s*((k:ℝ)*δ)=(k:ℝ)*(s^2*R^2/2) := by
    dsimp[s];field_simp [hR.ne'];ring
  rw [hEq]
  simpa only [mul_comm] using H1
end GS.SphericalEmpirical
