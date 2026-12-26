import R256.ActualAtomKernel
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-! True finite-prefix atom functions, actual integral decomposition,
a.e. non-null prefixes, and the genuine L² contraction of atom
averaging. No assumed finite conditional law. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
variable {Ω:Type*} [MeasurableSpace Ω]
variable {α:Type*} [Fintype α] [DecidableEq α]
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem actualAtom_prefix_partition (p:Ω→List α) (k:ℕ)
    (hp:∀ x,k≤(p x).length) :
    (⋃ w:List.Vector α k,actualAtom p w.val)=Set.univ := by
  ext x
  constructor
  · intro; trivial
  · intro _
    let w:List.Vector α k:=⟨(p x).take k,by rw [List.length_take,min_eq_left (hp x)]⟩
    exact mem_iUnion.mpr ⟨w,by simp [actualAtom,w]⟩

theorem actualAtom_prefix_disjoint (p:Ω→List α) (k:ℕ) :
    Pairwise (fun a b:List.Vector α k=>Disjoint (actualAtom p a.val) (actualAtom p b.val)) := by
  intro a b hab
  apply Set.disjoint_left.mpr
  intro x hx hy
  change (p x).take a.val.length=a.val at hx
  change (p x).take b.val.length=b.val at hy
  rw [a.property] at hx
  rw [b.property] at hy
  exact hab (Subtype.ext (hx.symm.trans hy))

theorem actualAtom_prefix_eq_sum (p:Ω→List α) (k:ℕ)
    (hp:∀ x,k≤(p x).length) (F:List α→H) :
    (fun x=>F ((p x).take k))=
      fun x=>∑ w:List.Vector α k,(actualAtom p w.val).indicator (fun _=>F w.val) x := by
  funext x
  let w:List.Vector α k:=⟨(p x).take k,by rw [List.length_take,min_eq_left (hp x)]⟩
  have hw:x∈actualAtom p w.val := by simp [actualAtom,w]
  rw [Finset.sum_eq_single w]
  · rw [Set.indicator_of_mem hw]
  · intro a ha hne
    apply Set.indicator_of_notMem
    intro hx
    have H:=actualAtom_prefix_disjoint p k hne
    exact Set.disjoint_left.mp H hx hw
  · simp

theorem actualAtom_prefix_integrable (μ:Measure Ω) [IsFiniteMeasure μ] (p:Ω→List α) (k:ℕ)
    (hp:∀ x,k≤(p x).length) (hA:∀ w,MeasurableSet (actualAtom p w)) (F:List α→H) :
    Integrable (fun x=>F ((p x).take k)) μ := by
  rw [actualAtom_prefix_eq_sum p k hp F]
  exact integrable_finset_sum _ (fun w _=>(integrable_const _).indicator (hA w.val))

theorem actualAtom_prefix_integral (μ:Measure Ω) [IsFiniteMeasure μ] (p:Ω→List α) (k:ℕ)
    (hp:∀ x,k≤(p x).length) (hA:∀ w,MeasurableSet (actualAtom p w)) (F:List α→H) :
    ∫ x,F ((p x).take k) ∂μ=∑ w:List.Vector α k,actualAtomMass μ p w.val•F w.val := by
  rw [actualAtom_prefix_eq_sum p k hp F,integral_finset_sum _
    (fun w _=>(integrable_const (F w.val)).indicator (hA w.val))]
  apply Finset.sum_congr rfl
  intro w hw
  rw [integral_indicator (hA w.val),setIntegral_const,measureReal_def]
  rfl

theorem actualAtom_prefix_mass_pos_ae (μ:Measure Ω) [IsFiniteMeasure μ] (p:Ω→List α) (k:ℕ)
    (hp:∀ x,k≤(p x).length) :
    ∀ᵐ x ∂μ,0<actualAtomMass μ p ((p x).take k) := by
  rw [ae_iff]
  apply measure_mono_null (t:=⋃ w:List.Vector α k,if actualAtomMass μ p w.val=0 then actualAtom p w.val else ∅)
  · intro x hx
    change ¬0<actualAtomMass μ p ((p x).take k) at hx
    let w:List.Vector α k:=⟨(p x).take k,by rw [List.length_take,min_eq_left (hp x)]⟩
    have hzero : actualAtomMass μ p w.val=0 := le_antisymm (le_of_not_gt hx) (actualAtomMass_nonneg _ _ _)
    apply mem_iUnion.mpr
    refine ⟨w,?_⟩
    rw [if_pos hzero]
    simp [actualAtom,w]
  · apply measure_iUnion_null
    intro w
    split_ifs with h
    · exact actualAtomMass_zero_measure μ p w.val h
    · simp

theorem actualAtomKernel_integral_label (μ:Measure Ω) [IsFiniteMeasure μ]
    (p:Ω→List α) (N:ℕ) (hp:∀ x,(p x).length=N)
    (hA:∀ w,MeasurableSet (actualAtom p w)) (a0:α) (F:List α→H) :
    actualAtomMass μ p []•kernelAverage (actualAtomKernel μ p N a0) N [] F=
      ∫ x,F (p x) ∂μ := by
  have htake (x:Ω) : (p x).take N=p x := List.take_of_length_le (hp x).le
  have hf : Integrable (fun x=>F (p x)) μ := by
    simpa only [htake] using actualAtom_prefix_integrable μ p N (fun x=>(hp x).ge) hA F
  have H := actualAtomKernel_weighted_average_eq_integral μ p N hp hA a0
    (fun x=>F (p x)) hf F ?_ N [] (by simp)
  · rwa [actualAtom_empty,setIntegral_univ] at H
  · intro w hw
    change μ.real (actualAtom p w)•F w=∫ x in actualAtom p w,F (p x) ∂μ
    rw [←setIntegral_const]
    apply setIntegral_congr_fun (hA w)
    intro x hx
    change (p x).take w.length=w at hx
    rw [hw,htake] at hx
    change F w=F (p x)
    rw [hx]

theorem actualAtomMean_sq_weight_le (μ:Measure Ω) [IsFiniteMeasure μ]
    (p:Ω→List α) (w:List α) (f:Ω→H) (hf:MemLp f 2 μ) :
    actualAtomMass μ p w*‖actualAtomMean μ p f w‖^2≤
      ∫ x in actualAtom p w,‖f x‖^2 ∂μ := by
  let ν:=μ.restrict (actualAtom p w)
  let mass0 : ℝ := actualAtomMass μ p w
  have hm0 : 0 ≤ mass0 := actualAtomMass_nonneg _ _ _
  by_cases hm:mass0=0
  · change mass0*‖actualAtomMean μ p f w‖^2≤_
    rw [hm,zero_mul]
    exact integral_nonneg (fun _=>sq_nonneg _)
  · have hm' : 0 < mass0 := lt_of_le_of_ne hm0 (Ne.symm hm)
    have hfν : MemLp f 2 ν := hf.restrict _
    have hnorm : ‖∫ x,f x ∂ν‖≤∫ x,‖f x‖ ∂ν := norm_integral_le_integral_norm _
    have H := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=ν) (p:=2) (q:=2)
      (by rw [Real.holderConjugate_iff]; norm_num : (2:ℝ).HolderConjugate 2)
      (Eventually.of_forall (fun x=>norm_nonneg (f x))) (Eventually.of_forall (fun _=>(zero_le_one:0≤(1:ℝ))))
      (show MemLp (fun x=>‖f x‖) (ENNReal.ofReal 2) ν by simpa using hfν.norm)
      (memLp_const (1:ℝ))
    simp only [mul_one,Real.rpow_two,Real.one_rpow,integral_const,smul_eq_mul,mul_one] at H
    have hmass : ν.real univ=mass0 := by simp [ν,mass0,actualAtomMass,measureReal_def]
    rw [hmass,one_pow,mul_one] at H
    let I:=∫ x,‖f x‖^2 ∂ν
    change (∫ x,‖f x‖ ∂ν)≤I ^ ((1:ℝ)/2) * mass0 ^ ((1:ℝ)/2) at H
    have hI:0≤I := integral_nonneg (fun _=>sq_nonneg _)
    rw [←Real.sqrt_eq_rpow,←Real.sqrt_eq_rpow] at H
    have hnorm' := hnorm.trans H
    have hsq:=mul_self_le_mul_self (norm_nonneg _) hnorm'
    have he : (Real.sqrt I*Real.sqrt mass0)^2=I*mass0 := by rw [mul_pow,Real.sq_sqrt hI,Real.sq_sqrt hm0]
    rw [←pow_two,←pow_two,he] at hsq
    change mass0*‖mass0⁻¹•(∫ x,f x ∂ν)‖^2≤I
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hm0),mul_pow,inv_pow]
    calc
      _=‖∫ x,f x ∂ν‖^2/mass0 := by field_simp [hm] <;> ring
      _≤I := (div_le_iff₀ hm').mpr hsq

theorem actualAtomMean_sq_integral_le (μ:Measure Ω) [IsFiniteMeasure μ]
    (p:Ω→List α) (k:ℕ) (hp:∀ x,k≤(p x).length)
    (hA:∀ w,MeasurableSet (actualAtom p w)) (f:Ω→H) (hf:MemLp f 2 μ) :
    (∫ x,‖actualAtomMean μ p f ((p x).take k)‖^2 ∂μ)≤∫ x,‖f x‖^2 ∂μ := by
  rw [actualAtom_prefix_integral μ p k hp hA (fun w=>‖actualAtomMean μ p f w‖^2)]
  simp only [smul_eq_mul]
  apply (Finset.sum_le_sum (fun (w:List.Vector α k) _=>actualAtomMean_sq_weight_le μ p w.val f hf)).trans_eq
  have H := integral_iUnion (s:=fun w:List.Vector α k=>actualAtom p w.val) (f:=fun x=>‖f x‖^2)
    (fun w=>hA w.val) (actualAtom_prefix_disjoint p k)
    ((memLp_two_iff_integrable_sq_norm hf.1).mp hf).integrableOn
  rw [←tsum_fintype,←H,actualAtom_prefix_partition p k hp,setIntegral_univ]

end
end R256.Actual
