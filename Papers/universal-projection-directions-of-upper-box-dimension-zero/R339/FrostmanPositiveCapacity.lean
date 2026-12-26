import R339.FrostmanBinaryCoding
import R339.FrostmanAnalyticCompact
namespace R339.Frostman
open R339.Actual MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

def frostWeight (t:NNReal):ℝ≥0∞:=(ENNReal.ofReal ((2:ℝ)⁻¹))^(t:ℝ)
lemma frostWeight_pos (t:NNReal):0<frostWeight t:=
  ENNReal.rpow_pos (by norm_num) (by simp)
lemma frostWeight_lt_one {t:NNReal}(ht:0<t):frostWeight t<1:=by
  unfold frostWeight
  calc
    _ < (ENNReal.ofReal ((2:ℝ)⁻¹))^(0:ℝ):=ENNReal.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) (by exact_mod_cast ht)
    _=1:=ENNReal.rpow_zero
lemma weight_uniform_le {D:ℕ}{t:NNReal}(ht:(t:ℝ≥0∞)≤D):uniformWeight D≤frostWeight t:=by
  have htR:(t:ℝ)≤(D:ℝ):=by exact_mod_cast ht
  have H:uniformWeight D=(ENNReal.ofReal ((2:ℝ)⁻¹))^(D:ℝ):=by
    rw [uniformWeight,ENNReal.rpow_natCast,ENNReal.inv_pow]
    congr 1
    rw [ENNReal.ofReal_inv_of_pos (by norm_num :0<(2:ℝ))]
    norm_num
  rw [H,frostWeight]
  exact ENNReal.rpow_le_rpow_of_exponent_ge (by norm_num) htR
lemma frostWeight_pow (t:NNReal)(n:ℕ):frostWeight t^n=(ENNReal.ofReal (dyScale n))^(t:ℝ):=(dyScale_rpow n _).symm

/-- Positive Hausdorff dimension above t forces positive actual
binary tree content, including arbitrary nonmeasurable sets. No
analytic compact approximation invoked in this step. -/
theorem binary_preimage_capacity_pos {D:ℕ}{E:Set (Param D)}(hE:E⊆unitCube D)
    {t:NNReal}(ht:0<t)(hDim:(t:ℝ≥0∞)<dimH E):
    0<capacity (frostWeight t) (binaryPoint ⁻¹' E):=by
  let q:=frostWeight t
  have hq0:0<q:=frostWeight_pos t
  have hq1:q<1:=frostWeight_lt_one ht
  have htR:0<(t:ℝ):=by exact_mod_cast ht
  by_contra! h
  have h0:capacity q (binaryPoint ⁻¹' E)=0:=le_antisymm h (zero_le _)
  have hChoose:∀n:ℕ,∃T:Set (Node D),binaryPoint ⁻¹' E⊆coverSet T∧coverCost q T<q^n:=by
    intro n
    exact capacity_exists_cover q (by rw [h0];exact ENNReal.pow_pos hq0 _)
  choose T hCov hCost using hChoose
  let I:=fun n:ℕ=>↥(T n)
  let S:∀n:ℕ,I n→Set (Param D):=fun _ v=>binaryPoint '' nodeCylinder v.val
  let rad:ℕ→ℝ≥0∞:=fun n=>ENNReal.ofReal (dyScale n)
  have hDepth:∀n:ℕ,∀v∈T n,n≤v.1:=by
    intro n v hv
    have H:q^v.1≤coverCost q (T n):=by
      have H:=ENNReal.le_tsum v (f:=fun w:Node D=>if w∈T n then q^w.1 else 0)
      simpa [coverCost,hv] using H
    apply le_of_not_gt
    intro hn
    have hPow:q^n≤q^v.1:=by
      rw [←ENNReal.rpow_natCast,←ENNReal.rpow_natCast]
      exact ENNReal.rpow_le_rpow_of_exponent_ge hq1.le (by exact_mod_cast hn.le)
    exact (hCost n).not_le (hPow.trans H)
  have hTend:Tendsto rad atTop (𝓝 0):=by
    have H:Tendsto dyScale atTop (𝓝 0):=tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [rad] using ENNReal.tendsto_ofReal H
  have hDiam:∀ᶠ n in atTop,∀v:I n,EMetric.diam (S n v)≤rad n:=Eventually.of_forall fun n v=>
    (binaryCylinder_diam v.val).trans (ENNReal.ofReal_le_ofReal (dyScale_le n v.val.1 (hDepth n _ v.property)))
  have hCover:∀ᶠ n in atTop,E⊆⋃v:I n,S n v:=Eventually.of_forall fun n x hx=>by
    obtain ⟨ω,hω⟩:=binaryPoint_surj (hE hx)
    have hωE:ω∈binaryPoint ⁻¹' E:=by change binaryPoint ω∈E; rwa [hω]
    obtain ⟨v,hv⟩:=mem_iUnion.mp (hCov n hωE)
    obtain ⟨hvT,hvω⟩:=mem_iUnion.mp hv
    exact mem_iUnion.mpr ⟨⟨v,hvT⟩,⟨ω,hvω,hω⟩⟩
  have hHaus:=Measure.hausdorffMeasure_le_liminf_tsum (t:ℝ) E rad hTend S hDiam hCover
  have hBudget:∀n:ℕ,(∑'v:I n,(EMetric.diam (S n v))^(t:ℝ))≤q^n:=by
    intro n
    calc
      _≤∑'v:I n,q^v.val.1:=ENNReal.tsum_le_tsum fun v=>by
        rw [frostWeight_pow]
        exact ENNReal.rpow_le_rpow (binaryCylinder_diam v.val) htR.le
      _=coverCost q (T n):=by
        unfold coverCost
        change (∑'v:↥(T n),q^(v.val:Node D).1)=_
        rw [_root_.tsum_subtype (T n) (fun v:Node D=>q^v.1)]
        rfl
      _≤q^n:=(hCost n).le
  have hLim:=liminf_le_liminf (f:=atTop) (Eventually.of_forall hBudget)
  rw [(ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq1).liminf_eq] at hLim
  have hZero:μH[(t:ℝ)] E=0:=le_antisymm (hHaus.trans hLim) (zero_le _)
  rw [hausdorffMeasure_of_lt_dimH hDim] at hZero
  exact ENNReal.top_ne_zero hZero
end
end R339.Frostman
