import R157.InvertibleMaskApprox
import R157.ActualPositiveMaskL2
import Mathlib.MeasureTheory.Measure.Regular
namespace R157
local infixr:25 " →ₛ " => MeasureTheory.SimpleFunc
open Set Filter MeasureTheory Finset
open scoped ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 1100000
variable {α E:Type*}[MeasurableSpace α][NormedAddCommGroup E][NormedSpace ℂ E]
variable {μ:Measure α}[IsProbabilityMeasure μ]

/-- Any true simple function has a pointwise norm bound uniformly over
its actual finite range. -/
def simpleNormBound (g:α→ₛ E):ℝ:=∑v∈g.range,‖v‖
lemma simpleNormBound_nonneg (g:α→ₛ E):0≤simpleNormBound g:=Finset.sum_nonneg (fun _ _=>norm_nonneg _)
lemma simpleNormBound_bound (g:α→ₛ E)(x:α):‖g x‖≤simpleNormBound g:=
  Finset.single_le_sum (f:=fun v:E=>‖v‖) (fun _ _=>norm_nonneg _) (SimpleFunc.mem_range_self g x)

/-- Bounded actual simple approximation with no invertibility
restriction. -/
theorem actual_simple_approx {f:α→E}(hf:MemLp f 2 μ){ε:ℝ}(hε:0<ε):
    ∃g:α→ₛ E,eLpNorm (f-⇑g) 2 μ<ENNReal.ofReal ε:=by
  obtain ⟨g,_,hg⟩:=actual_simple_dense_values_approx (Set.univ:Set E)
    (fun x e he=>⟨x,Set.mem_univ _,by simpa using he⟩) hf hε
  exact ⟨g,hg⟩

open scoped Classical in
def simpleUnitInverse (b:α→ₛ (E→L[ℂ]E)):α→ₛ (E→L[ℂ]E):=
  b.map (fun B=>if H:IsUnit B then (↑((Classical.choose H)⁻¹):E→L[ℂ]E) else 0)
lemma simpleUnitInverse_mul (b:α→ₛ (E→L[ℂ]E))(hb:∀x,IsUnit (b x))(x:α):
    simpleUnitInverse b x*b x=1:=by
  unfold simpleUnitInverse
  rw [SimpleFunc.map_apply,dif_pos (hb x)]
  let u:Units (E→L[ℂ]E):=Classical.choose (hb x)
  have hu:(u:E→L[ℂ]E)=b x:=Classical.choose_spec (hb x)
  change (↑u⁻¹:E→L[ℂ]E)*b x=1
  calc
    _=(↑u⁻¹:E→L[ℂ]E)*(u:E→L[ℂ]E):=congrArg (fun B=>(↑u⁻¹:E→L[ℂ]E)*B) hu.symm
    _=1:=by simp
lemma mul_simpleUnitInverse (b:α→ₛ (E→L[ℂ]E))(hb:∀x,IsUnit (b x))(x:α):
    b x*simpleUnitInverse b x=1:=by
  unfold simpleUnitInverse
  rw [SimpleFunc.map_apply,dif_pos (hb x)]
  let u:Units (E→L[ℂ]E):=Classical.choose (hb x)
  have hu:(u:E→L[ℂ]E)=b x:=Classical.choose_spec (hb x)
  change b x*(↑u⁻¹:E→L[ℂ]E)=1
  calc
    _=(u:E→L[ℂ]E)*(↑u⁻¹:E→L[ℂ]E):=congrArg (fun B=>B*(↑u⁻¹:E→L[ℂ]E)) hu.symm
    _=1:=by simp

/-- Erasing a bounded simple mask on a real small measurable set has
an exact norm budget independent of its number of values. -/
lemma simple_erase_cost (g:α→ₛ E)(S:Set α)(hS:MeasurableSet S):
    eLpNorm (⇑g-Sᶜ.indicator (⇑g)) 2 μ≤
      ENNReal.ofReal (simpleNormBound g)*(μ S)^((1:ℝ)/2):=by
  have hEq:⇑g-Sᶜ.indicator (⇑g)=S.indicator (⇑g):=by
    funext x
    by_cases h:x∈S
    · simp [Set.indicator_of_mem h,Set.indicator_of_notMem (show x∉Sᶜ from by simpa using h)]
    · simp [Set.indicator_of_notMem h,Set.indicator_of_mem (show x∈Sᶜ from h)]
  rw [hEq]
  have hCmp:eLpNorm (S.indicator (⇑g)) 2 μ≤eLpNorm (S.indicator (fun _=>simpleNormBound g)) 2 μ:=by
    apply eLpNorm_mono_ae (g.stronglyMeasurable.indicator hS).aestronglyMeasurable
    filter_upwards [] with x
    by_cases hx:x∈S
    · simpa [Set.indicator_of_mem hx,Real.norm_of_nonneg (simpleNormBound_nonneg g)] using simpleNormBound_bound g x
    · simp [Set.indicator_of_notMem hx]
  refine hCmp.trans_eq ?_
  rw [eLpNorm_indicator_const hS.nullMeasurableSet (by norm_num) (by simp),←ofReal_norm,
    Real.norm_of_nonneg (simpleNormBound_nonneg g)]
  norm_num

/-- Erasure is a simple function as well, so the resulting ordinary
matrix mask has actual measurability and pointwise norm bound. -/
def simpleErase (g:α→ₛ E)(S:Set α)(hS:MeasurableSet S):α→ₛ E:=
  SimpleFunc.piecewise S hS (SimpleFunc.const α 0) g
lemma simpleErase_apply (g:α→ₛ E)(S:Set α)(hS:MeasurableSet S)(x:α):
    simpleErase g S hS x=Sᶜ.indicator (⇑g) x:=by
  classical
  by_cases h:x∈S
  · simp [simpleErase,h,Set.indicator_of_notMem (show x∉Sᶜ from by simpa using h)]
  · simp [simpleErase,h,Set.indicator_of_mem (show x∈Sᶜ from h)]
lemma simpleErase_zero (g:α→ₛ E)(S:Set α)(hS:MeasurableSet S){x:α}(hx:x∈S):simpleErase g S hS x=0:=by
  rw [simpleErase_apply,Set.indicator_of_notMem (show x∉Sᶜ from by simpa using hx)]
end
end R157
