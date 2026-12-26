import R157.ActualTorusErgodicity
import R157.ErgodicMaskBlock
import R157.SymmetricMaskErasure
import Mathlib.MeasureTheory.Measure.Regular
namespace R157
open Set MeasureTheory Function Filter UnitAddTorus
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 1000000
variable {d:ℕ}

lemma torusVol_nullSingleton (d:ℕ):NullSingletonClass (torusVol (d+1)):=by
  letI:Infinite (Torus (d+1)):=Infinite.of_injective
    (fun u:UnitAddCircle=>fun _:Fin (d+1)=>u) (fun u v h=>congrFun h (0:Fin (d+1)))
  constructor
  intro x
  by_contra hx
  have H:(torusVol (d+1)) Set.univ=⊤:=
    (Set.infinite_univ: (Set.univ:Set (Torus (d+1))).Infinite).meas_eq_top
      ⟨torusVol (d+1) {x},hx,fun y _=>by
        rw [Measure.addHaar_singleton (torusVol (d+1)) x,Measure.addHaar_singleton (torusVol (d+1)) y]⟩
  exact measure_ne_top _ _ H
lemma torusVol_outerRegular (d:ℕ):Measure.OuterRegular (torusVol (d+1)):=by
  infer_instance

/-- Arbitrarily thin positive-Haar-measure set in the actual torus.
The singleton is null and outer regularity gives a small open
neighborhood, automatically positive by Haar positivity on opens. -/
theorem actual_torus_thin_positive {ε:ℝ≥0∞}(hε:0<ε):
    ∃C:Set (Torus (d+1)),MeasurableSet C∧0<torusVol (d+1) C∧torusVol (d+1) C<ε:=by
  letI:=torusVol_nullSingleton d
  letI:=torusVol_outerRegular d
  let μ:=torusVol (d+1)
  have h0:μ ({0}:Set (Torus (d+1)))<ε:=by rw [measure_singleton];exact hε
  obtain ⟨C,hCsub,hCopen,hCsmall⟩:=Set.exists_isOpen_lt_of_lt (μ:=μ) {0} ε h0
  exact ⟨C,hCopen.measurableSet,hCopen.measure_pos μ ⟨0,hCsub (Set.mem_singleton _)⟩,hCsmall⟩

/-- The actual expansive integer torus map has a genuinely measured
common erasure set and a finite consecutive orbit block, every orbit,
with arbitrary small Haar measure. -/
theorem actual_integer_torus_erasure (A:Aut (d+1))(M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ)
    (hA:IntegerCompatible A M)(hexp:Expansive A){l:ℕ}(hl:0<l){ε:ℝ≥0∞}(hε:0<ε):
    ∃q:ℕ,0<q∧∃E:Set (Torus (d+1)),MeasurableSet E∧torusVol (d+1) E<ε∧
      ∀x:Torus (d+1),∃s:ℕ,l≤s∧s<l+q∧
        ∀ i : ℕ, s - l + 1 ≤ i → i ≤ s → ((torusMatrix M.transpose)^[i]) x∈E:=by
  have hBudget:0<ε/(2*(l:ℝ≥0∞)):=ENNReal.div_pos hε.ne' (by finiteness)
  obtain ⟨C,hCM,hCP,hCsmall⟩:=actual_torus_thin_positive (d:=d) hBudget
  exact ergodic_mask_block (actual_integer_torus_ergodic A M hA hexp) hCM hl hε hCP hCsmall
def torusNegHom (d:ℕ):Torus d→+Torus d where
  toFun x:=-x
  map_zero':=neg_zero
  map_add' x y:=neg_add x y
lemma torus_neg_preserving (d:ℕ):MeasurePreserving (fun x:Torus d=>-x) (torusVol d) (torusVol d):=by
  have hMe:Continuous (torusNegHom d):=continuous_neg
  have hS:Function.Surjective (torusNegHom d):=fun x=>⟨-x,neg_neg x⟩
  letI:Measure.IsAddHaarMeasure ((torusVol d).map (torusNegHom d)):=
    Measure.isAddHaarMeasure_map_of_isFiniteMeasure (torusVol d) (torusNegHom d) hMe hS
  refine ⟨hMe.measurable,?_⟩
  change (torusVol d).map (torusNegHom d)=torusVol d
  exact Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _

/-- Genuine symmetric erasure at arbitrarily small budget. The
positive-frequency orbit-block condition survives symmetrization. -/
theorem actual_integer_torus_symmetric_erasure (A:Aut (d+1))(M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ)
    (hA:IntegerCompatible A M)(hexp:Expansive A){l:ℕ}(hl:0<l){ε:ℝ≥0∞}(hε:0<ε):
    ∃q:ℕ,0<q∧∃E:Set (Torus (d+1)),MeasurableSet E∧torusVol (d+1) E<ε∧
      (∀x,-x∈E↔x∈E)∧∀x:Torus (d+1),∃s:ℕ,l≤s∧s<l+q∧
        ∀ i : ℕ, s - l + 1 ≤ i → i ≤ s → ((torusMatrix M.transpose)^[i]) x∈E:=by
  have he:0<ε/2:=ENNReal.div_pos hε.ne' (by norm_num)
  have hBudget:0<(ε/2)/(2*(l:ℝ≥0∞)):=ENNReal.div_pos he.ne' (by finiteness)
  obtain ⟨C,hCM,hCP,hCsmall⟩:=actual_torus_thin_positive (d:=d) hBudget
  exact symmetric_ergodic_mask_block (actual_integer_torus_ergodic A M hA hexp) (torus_neg_preserving (d+1))
    neg_neg hCM hl hε hCP hCsmall
end
end R157
