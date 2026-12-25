import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Genuine Vitali weak bound for finite families of metric closed balls
and a given doubling constant. Countable receipt follows by monotone
exhaustion and is not assumed as a maximal operator norm. -/
namespace R466
open Set MeasureTheory Metric
open scoped BigOperators ENNReal
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

theorem actual_finite_ball_weak_cover {X ι:Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ:Measure X) (C:ℝ≥0∞)
    (hC:∀ x r,0≤r→μ (closedBall x (4*r))≤C*μ (closedBall x r))
    (T:Finset ι) (c:ι→X) (r:ι→ℝ) (hr:∀ i∈T,0≤r i)
    (f:X→ℝ≥0∞) (l:ℝ≥0∞)
    (hAvg:∀ i∈T,l*μ (closedBall (c i) (r i))≤∫⁻ x in closedBall (c i) (r i), f x ∂μ) :
    l*μ (⋃ i∈T,closedBall (c i) (r i))≤C*∫⁻ x,f x ∂μ := by
  classical
  by_cases he:T.Nonempty
  · let R:=T.sup' he r
    have hrR:∀ i∈(T:Set ι),r i≤R:=fun i hi=>Finset.le_sup' r hi
    obtain ⟨S,hST,hdis,hcover⟩:=Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
      (T:Set ι) c r R hrR 4 (by norm_num)
    have hSf:S.Finite:=T.finite_toSet.subset hST
    let U:=hSf.toFinset
    have hU:∀ i∈U,i∈T:=fun i hi=>hST (hSf.mem_toFinset.mp hi)
    have hdisU:(U:Set ι).PairwiseDisjoint (fun i=>closedBall (c i) (r i)):=by
      rw [show (U:Set ι)=S from hSf.coe_toFinset];exact hdis
    have hcov:(⋃ i∈T,closedBall (c i) (r i))⊆⋃ i∈U,closedBall (c i) (4*r i) := by
      rintro x hx
      obtain ⟨i,hi,hx⟩:=mem_iUnion₂.mp hx
      obtain ⟨j,hj,hs⟩:=hcover i hi
      exact mem_iUnion₂.mpr ⟨j,hSf.mem_toFinset.mpr hj,hs hx⟩
    have hsum : ∑ i∈U,l*μ (closedBall (c i) (r i))≤∫⁻ x,f x ∂μ := by
      calc
        _ ≤∑ i∈U,(∫⁻ x in closedBall (c i) (r i),f x ∂μ):=Finset.sum_le_sum (fun i hi=>hAvg i (hU i hi))
        _ =∫⁻ x in (⋃ i∈U,closedBall (c i) (r i)),f x ∂μ:=by rw [lintegral_biUnion_finset hdisU (fun _ _=>measurableSet_closedBall)]
        _ ≤ _:=lintegral_mono' Measure.restrict_le_self le_rfl
    calc
      _≤l*μ (⋃ i∈U,closedBall (c i) (4*r i)):=mul_le_mul_left' (measure_mono hcov) l
      _≤l*∑ i∈U,μ (closedBall (c i) (4*r i)):=mul_le_mul_left' (measure_biUnion_finset_le _ _) l
      _≤l*∑ i∈U,C*μ (closedBall (c i) (r i)):=mul_le_mul_left' (Finset.sum_le_sum (fun i hi=>hC _ _ (hr i (hU i hi)))) l
      _=C*(∑ i∈U,l*μ (closedBall (c i) (r i))):=by simp only [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;ac_rfl
      _≤_:=mul_le_mul_left' hsum C
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]

theorem actual_countable_ball_weak_cover {X:Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ:Measure X) (C:ℝ≥0∞)
    (hC:∀ x r,0≤r→μ (closedBall x (4*r))≤C*μ (closedBall x r))
    (c:ℕ→X) (r:ℕ→ℝ) (hr:∀ i,0≤r i)
    (f:X→ℝ≥0∞) (l:ℝ≥0∞)
    (hAvg:∀ i,l*μ (closedBall (c i) (r i))≤∫⁻ x in closedBall (c i) (r i), f x ∂μ) :
    l*μ (⋃ i,closedBall (c i) (r i))≤C*∫⁻ x,f x ∂μ := by
  rw [measure_iUnion_eq_iSup_accumulate,ENNReal.mul_iSup]
  apply iSup_le
  intro i
  have he: Accumulate (fun i=>closedBall (c i) (r i)) i =⋃ j∈Finset.range (i+1),closedBall (c j) (r j):=by
    ext x
    simp [Accumulate,Finset.mem_range,Nat.lt_succ_iff]
  rw [he]
  exact actual_finite_ball_weak_cover μ C hC _ c r (fun i _=>hr i) f l (fun i _=>hAvg i)

end
end R466
