import Caloric.ActualKernelJensen
import Caloric.ActualLabeledRefinementEnergy
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.Floor

/-! Positive countable grid table and exact time-bin Hölder receiver for
(source eq:boxes). No geometric coverage, independence, or summability
premise is inferred: the following actual hit-label decomposition must
produce these masses and their true group-time marginals.
-/
noncomputable section
open scoped ENNReal NNReal MeasureTheory Topology BigOperators
namespace Caloric.Actual
open Set Filter MeasureTheory Real Finset Function

lemma actual_finite_label_jensen {E:Type*}[Countable E][MeasurableSpace E][MeasurableSingletonClass E]
    (S:Finset E)(a:E→ℝ≥0∞){q:ℝ}(hq:1<q):
    (∑ e∈S,a e)^q≤(S.card:ℝ≥0∞)^(q-1)*∑ e∈S,(a e)^q := by
  classical
  let μ:Measure E:=Measure.count.restrict (S:Set E)
  have hm:Measurable a:=measurable_of_countable a
  have hS:MeasurableSet (S:Set E):=S.measurableSet
  have h:=actual_weighted_Jensen hq μ (k:=fun _=>1) (f:=a) measurable_const hm
  -- All three integrals use the same finite counting measure, with
  -- the constant input 1 giving the literal cardinality of S.
  have he (g:E→ℝ≥0∞):(∫⁻x,g x∂μ)=∑ e∈S,g e:=by
    unfold μ
    simpa using (lintegral_finset (μ:=Measure.count) S g)
  simpa only [one_mul,he,Finset.sum_const,nsmul_eq_mul,mul_one] using h

/-- Exactly the actual time bin, whose volume is R². -/
def selectionTimeBin (R:ℝ)(k:ℤ):Set ℝ := Ico ((k:ℝ)*R^2) (((k:ℝ)+1)*R^2)

lemma selectionTimeBin_measurable (R:ℝ)(k:ℤ):MeasurableSet (selectionTimeBin R k):=measurableSet_Ico

lemma selectionTimeBin_volume (R:ℝ)(k:ℤ):volume (selectionTimeBin R k)=ENNReal.ofReal (R^2) := by
  unfold selectionTimeBin
  rw [Real.volume_Ico,show ((k:ℝ)+1)*R^2-(k:ℝ)*R^2=R^2 by ring]

lemma selectionTimeBin_mem {R:ℝ}(hR:0<R)(t:ℝ)(k:ℤ):
    t∈selectionTimeBin R k↔⌊t/R^2⌋=k := by
  unfold selectionTimeBin
  rw [Int.floor_eq_iff]
  constructor
  · rintro ⟨h1,h2⟩
    exact ⟨(le_div_iff₀ (sq_pos_of_pos hR)).mpr h1,
      (div_lt_iff₀ (sq_pos_of_pos hR)).mpr h2⟩
  · rintro ⟨h1,h2⟩
    exact ⟨(le_div_iff₀ (sq_pos_of_pos hR)).mp h1,
      (div_lt_iff₀ (sq_pos_of_pos hR)).mp h2⟩

lemma selectionTimeBin_disjoint {R:ℝ}(hR:0<R):
    Pairwise (Disjoint on selectionTimeBin R):=by
  intro k j hkj
  change Disjoint (selectionTimeBin R k) (selectionTimeBin R j)
  rw [Set.disjoint_left]
  intro t ht1 ht2
  exact hkj (((selectionTimeBin_mem hR t k).mp ht1).symm.trans ((selectionTimeBin_mem hR t j).mp ht2))

lemma selectionTimeBin_cover {R:ℝ}(hR:0<R):⋃k:ℤ,selectionTimeBin R k=univ := by
  ext t
  simp only [mem_iUnion,mem_univ,iff_true]
  exact ⟨⌊t/R^2⌋,(selectionTimeBin_mem hR t _).mpr rfl⟩

lemma actual_selection_time_holder {R:ℝ}(hR:0<R)(k:ℤ){f:ℝ→ℝ≥0∞}(hf:Measurable f)
    {q:ℝ}(hq:1<q):
    (∫⁻t in selectionTimeBin R k,f t)^q≤
      (ENNReal.ofReal (R^2))^(q-1)*(∫⁻t in selectionTimeBin R k,(f t)^q):=by
  have h:=actual_weighted_Jensen hq (volume.restrict (selectionTimeBin R k))
    (k:=fun _=>1) (f:=f) measurable_const hf
  simpa only [one_mul,lintegral_const,Measure.restrict_apply_univ,selectionTimeBin_volume] using h

/-- Countable spatial/time bins: each actual mass decomposes into at
most M nonzero labels. Spatial splitting does not increase the sum of
q powers, and the time-bin Hölder factor is exactly R^(2(q−1)). -/
theorem actual_selection_box_table {E:Type*}[Fintype E][MeasurableSpace E][MeasurableSingletonClass E]
    (a:ℤ→ℤ→E→ℝ≥0∞)(m:ℤ→ℤ→ℝ≥0∞)(S:ℤ→Finset E)(M:ℕ)
    (hCard:∀u,(S u).card≤M)(hm:∀u k,m u k=∑e∈S u,a u k e)
    (f:E→ℝ→ℝ≥0∞)(hf:∀e,Measurable (f e))
    {R:ℝ}(hR:0<R)(hMarg:∀k e,(∑'u,a u k e)≤∫⁻t in selectionTimeBin R k,f e t)
    {q:ℝ}(hq:1<q):
    (∑'i:ℤ×ℤ,(m i.1 i.2)^q)≤
      (M:ℝ≥0∞)^(q-1)*(ENNReal.ofReal (R^2))^(q-1)*(∑e,(∫⁻t,(f e t)^q)) := by
  classical
  have h1:∀u k,(m u k)^q≤(M:ℝ≥0∞)^(q-1)*∑e,(a u k e)^q:=by
    intro u k
    rw [hm]
    apply (actual_finite_label_jensen (S u) (a u k) hq).trans
    apply mul_le_mul
    · exact ENNReal.rpow_le_rpow (by exact_mod_cast hCard u) (by linarith)
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>zero_le)
    · exact zero_le
    · exact zero_le
  have h2:∀k e,(∑'u,(a u k e)^q)≤
      (ENNReal.ofReal (R^2))^(q-1)*(∫⁻t in selectionTimeBin R k,(f e t)^q):=by
    intro k e
    exact (actual_tsum_rpow_le_rpow_tsum (fun u=>a u k e) hq.le).trans
      ((ENNReal.rpow_le_rpow (hMarg k e) (by linarith)).trans (actual_selection_time_holder hR k (hf e) hq))
  let C:ℝ≥0∞:=(M:ℝ≥0∞)^(q-1)
  let D:ℝ≥0∞:=(ENNReal.ofReal (R^2))^(q-1)
  calc
    _≤∑'i:ℤ×ℤ,C*∑e,(a i.1 i.2 e)^q:=tsum_le_tsum (fun i=>h1 i.1 i.2)
    _=C*(∑e,∑'k,∑'u,(a u k e)^q):=by
      rw [ENNReal.tsum_mul_left,ENNReal.tsum_prod']
      congr 1
      calc
        (∑'u:ℤ,∑'k:ℤ,∑e,(a u k e)^q)=(∑'u:ℤ,∑'k:ℤ,∑'e,(a u k e)^q):=by simp only [tsum_fintype]
        _=(∑'k:ℤ,∑'u:ℤ,∑'e,(a u k e)^q):=ENNReal.tsum_comm
        _=(∑'k:ℤ,∑'e,∑'u:ℤ,(a u k e)^q):=by congr 1;funext k;exact ENNReal.tsum_comm
        _=(∑'e,∑'k:ℤ,∑'u:ℤ,(a u k e)^q):=ENNReal.tsum_comm
        _=_:=tsum_fintype _
    _≤C*(∑e,∑'k,D*(∫⁻t in selectionTimeBin R k,(f e t)^q)):=by
      gcongr with e k
      exact h2 k e
    _=C*D*(∑e,(∫⁻t,(f e t)^q)):=by
      rw [mul_assoc]
      congr 1
      simp_rw [ENNReal.tsum_mul_left,←Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro e he
      rw [←lintegral_iUnion (selectionTimeBin_measurable R) (selectionTimeBin_disjoint hR),selectionTimeBin_cover hR,Measure.restrict_univ]

end Caloric.Actual
