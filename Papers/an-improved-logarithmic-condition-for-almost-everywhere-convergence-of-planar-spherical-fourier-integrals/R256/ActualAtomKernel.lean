import R256.ActualKernelStrong2
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Actual finite measurable atom tree, with exact true measure ratios,
zero-mass fibers, true vector integrals and conditional means. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
variable {Ω:Type*} [MeasurableSpace Ω]
variable {α:Type*} [Fintype α] [DecidableEq α]
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def actualAtom (p:Ω→List α) (w:List α) : Set Ω := {x|(p x).take w.length=w}

def actualAtomMass (μ:Measure Ω) (p:Ω→List α) (w:List α) : ℝ :=
  (μ (actualAtom p w)).toReal

def actualAtomKernel (μ:Measure Ω) (p:Ω→List α) (N:ℕ) (a0:α) (w:List α) (a:α) : ℝ :=
  if w.length<N ∧ 0<actualAtomMass μ p w then actualAtomMass μ p (w++[a])/actualAtomMass μ p w
  else if a=a0 then 1 else 0

def actualAtomMean (μ:Measure Ω) (p:Ω→List α) (f:Ω→H) (w:List α) : H :=
  (actualAtomMass μ p w)⁻¹•(∫ x in actualAtom p w,f x ∂μ)

theorem actualAtom_empty (p:Ω→List α) : actualAtom p []=Set.univ := by
  ext x
  simp [actualAtom]

theorem actualAtom_child_subset (p:Ω→List α) (w:List α) (a:α) :
    actualAtom p (w++[a])⊆actualAtom p w := by
  intro x hx
  change (p x).take (w++[a]).length=w++[a] at hx
  have h:=congrArg (List.take w.length) hx
  simpa [actualAtom,List.take_take,min_eq_left,List.take_append_of_le_length] using h

theorem actualAtom_children_disjoint (p:Ω→List α) (w:List α) :
    Pairwise (fun a b:α=>Disjoint (actualAtom p (w++[a])) (actualAtom p (w++[b]))) := by
  intro a b hne
  apply Set.disjoint_left.mpr
  intro x hx hy
  change (p x).take (w++[a]).length=w++[a] at hx
  change (p x).take (w++[b]).length=w++[b] at hy
  simp only [List.length_append,List.length_singleton] at hx hy
  have he : w++[a]=w++[b] := hx.symm.trans hy
  exact hne (List.cons.inj ((List.append_right_inj w).mp he)).1

theorem actualAtom_children_union (p:Ω→List α) (N:ℕ) (hp:∀ x,(p x).length=N)
    (w:List α) (hw:w.length<N) :
    actualAtom p w=⋃ a:α,actualAtom p (w++[a]) := by
  apply le_antisymm
  · intro x hx
    change (p x).take w.length=w at hx
    have hidx : w.length<(p x).length := by rw [hp]; exact hw
    let a:=(p x)[w.length]
    apply Set.mem_iUnion.mpr
    refine ⟨a,?_⟩
    change (p x).take (w++[a]).length=w++[a]
    rw [List.length_append,List.length_singleton,List.take_succ_eq_append_getElem hidx,hx]
  · intro x hx
    obtain ⟨a,ha⟩:=Set.mem_iUnion.mp hx
    exact actualAtom_child_subset p w a ha

theorem actualAtomMass_nonneg (μ:Measure Ω) (p:Ω→List α) (w:List α) :
    0≤actualAtomMass μ p w := ENNReal.toReal_nonneg

theorem actualAtomMass_children_sum (μ:Measure Ω) [IsFiniteMeasure μ]
    (p:Ω→List α) (N:ℕ) (hp:∀ x,(p x).length=N)
    (hA:∀ w,MeasurableSet (actualAtom p w)) (w:List α) (hw:w.length<N) :
    (∑ a:α,actualAtomMass μ p (w++[a]))=actualAtomMass μ p w := by
  unfold actualAtomMass
  rw [actualAtom_children_union p N hp w hw,measure_iUnion (actualAtom_children_disjoint p w)
    (fun a=>hA (w++[a])),tsum_fintype,ENNReal.toReal_sum (fun a _=>measure_ne_top μ _)]

theorem actualAtomIntegral_children_sum (μ:Measure Ω) (p:Ω→List α) (N:ℕ)
    (hp:∀ x,(p x).length=N) (hA:∀ w,MeasurableSet (actualAtom p w))
    (f:Ω→H) (hf:Integrable f μ) (w:List α) (hw:w.length<N) :
    (∑ a:α,∫ x in actualAtom p (w++[a]),f x ∂μ)=∫ x in actualAtom p w,f x ∂μ := by
  rw [actualAtom_children_union p N hp w hw,
    integral_iUnion (fun a=>hA (w++[a])) (actualAtom_children_disjoint p w) hf.integrableOn,tsum_fintype]

theorem actualAtomKernel_nonneg (μ:Measure Ω) (p:Ω→List α) (N:ℕ) (a0:α) (w:List α) (a:α) :
    0≤actualAtomKernel μ p N a0 w a := by
  unfold actualAtomKernel
  split
  · exact div_nonneg (actualAtomMass_nonneg _ _ _) (actualAtomMass_nonneg _ _ _)
  · split <;> norm_num

theorem actualAtomKernel_sum (μ:Measure Ω) [IsFiniteMeasure μ]
    (p:Ω→List α) (N:ℕ) (hp:∀ x,(p x).length=N)
    (hA:∀ w,MeasurableSet (actualAtom p w)) (a0:α) (w:List α) :
    (∑ a:α,actualAtomKernel μ p N a0 w a)=1 := by
  unfold actualAtomKernel
  split_ifs with h
  · rw [←Finset.sum_div,actualAtomMass_children_sum μ p N hp hA w h.1]
    exact div_self h.2.ne'
  · simp

theorem actualAtomMass_zero_measure (μ:Measure Ω) [IsFiniteMeasure μ]
    (p:Ω→List α) (w:List α) (h:actualAtomMass μ p w=0) :
    μ (actualAtom p w)=0 := by
  unfold actualAtomMass at h
  rw [←ENNReal.ofReal_toReal (measure_ne_top μ _),h,ENNReal.ofReal_zero]

theorem actualAtomMean_mass (μ:Measure Ω) [IsFiniteMeasure μ]
    (p:Ω→List α) (f:Ω→H) (w:List α) :
    actualAtomMass μ p w•actualAtomMean μ p f w=∫ x in actualAtom p w,f x ∂μ := by
  by_cases h:actualAtomMass μ p w=0
  · rw [h,zero_smul,setIntegral_zero_measure f (actualAtomMass_zero_measure μ p w h)]
  · simp [actualAtomMean,smul_smul,h]

theorem actualAtomKernel_weighted_average_eq_integral (μ:Measure Ω) [IsFiniteMeasure μ]
    (p:Ω→List α) (N:ℕ) (hp:∀ x,(p x).length=N)
    (hA:∀ w,MeasurableSet (actualAtom p w)) (a0:α)
    (f:Ω→H) (hf:Integrable f μ) (F:List α→H)
    (hF:∀ w,w.length=N→actualAtomMass μ p w•F w=∫ x in actualAtom p w,f x ∂μ)
    (n:ℕ) (w:List α) (hw:w.length+n=N) :
    actualAtomMass μ p w•kernelAverage (actualAtomKernel μ p N a0) n w F=
      ∫ x in actualAtom p w,f x ∂μ := by
  induction n generalizing w with
  |zero => exact hF w (by simpa using hw)
  |succ n ih=>
    have hlen:w.length<N := by omega
    by_cases hm:actualAtomMass μ p w=0
    · rw [hm,zero_smul,setIntegral_zero_measure f (actualAtomMass_zero_measure μ p w hm)]
    · have hm' : 0<actualAtomMass μ p w := lt_of_le_of_ne (actualAtomMass_nonneg _ _ _) (Ne.symm hm)
      rw [kernelAverage,Finset.smul_sum,←actualAtomIntegral_children_sum μ p N hp hA f hf w hlen]
      apply Finset.sum_congr rfl
      intro a ha
      rw [smul_smul,actualAtomKernel,if_pos ⟨hlen,hm'⟩,
        show actualAtomMass μ p w*(actualAtomMass μ p (w++[a])/actualAtomMass μ p w)=actualAtomMass μ p (w++[a]) by field_simp [hm]]
      exact ih (w++[a]) (by simp; omega)

theorem actualAtomKernel_mean (μ:Measure Ω) [IsFiniteMeasure μ]
    (p:Ω→List α) (N:ℕ) (hp:∀ x,(p x).length=N)
    (hA:∀ w,MeasurableSet (actualAtom p w)) (a0:α)
    (f:Ω→H) (hf:Integrable f μ) (w:List α) (hw:w.length≤N) (hm:0<actualAtomMass μ p w) :
    kernelNodeMean (actualAtomKernel μ p N a0) N (actualAtomMean μ p f) w=actualAtomMean μ p f w := by
  unfold kernelNodeMean
  have H := actualAtomKernel_weighted_average_eq_integral μ p N hp hA a0 f hf
    (actualAtomMean μ p f) (fun w _=>actualAtomMean_mass μ p f w) (N-w.length) w (by omega)
  calc
    _=(actualAtomMass μ p w)⁻¹•(actualAtomMass μ p w•
      kernelAverage (actualAtomKernel μ p N a0) (N-w.length) w (actualAtomMean μ p f)) := by
      simp [smul_smul,hm.ne']
    _=_ := by rw [H]; rfl

end
end R256.Actual
