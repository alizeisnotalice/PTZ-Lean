import Caloric.ActualSelectionGauge
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Data.Int.Interval

/-! The actual source grid of spatial width R and ordinary time length
R²; a parabolic 3R-ball meets at most 9×21 translates of its grid box.
The doubled bound 378 is still below the source constant 385 and
avoids any loss from an approximate neighbor counting or assumed
correlation. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Finset

abbrev SelectionGridIndex:=ℤ×ℤ

def actualSelectionGridIndex (R:ℝ)(z:SpaceTime 1):SelectionGridIndex:=
  (⌊z.1 0/R⌋,⌊timeValue z.2/R^2⌋)

def selectionGridBox (R:ℝ)(i:SelectionGridIndex):Set (SpaceTime 1):=
  {z|actualSelectionGridIndex R z=i}

def selectionGridOffsets:Finset SelectionGridIndex:=
  (Finset.Icc (-4:ℤ) 4).product (Finset.Icc (-10:ℤ) 10)

lemma selectionGridOffsets_card:selectionGridOffsets.card=189:=by
  change ((Finset.Icc (-4:ℤ) 4) ×ˢ (Finset.Icc (-10:ℤ) 10)).card=189
  rw [Finset.card_product,Int.card_Icc,Int.card_Icc]
  norm_num

lemma selectionGridIndex_measurable (R:ℝ):Measurable (actualSelectionGridIndex R):=by
  have hx:Measurable (fun z:SpaceTime 1=>z.1 0/R):=
    ((PiLp.continuous_apply 2 (fun _:Fin 1=>ℝ) 0).measurable.comp measurable_fst).div_const R
  have ht:Measurable (fun z:SpaceTime 1=>timeValue z.2/R^2):=
    (continuous_timeValue.measurable.comp measurable_snd).div_const (R^2)
  exact (Int.measurable_floor.comp hx).prodMk (Int.measurable_floor.comp ht)

lemma selectionGridBox_measurable (R:ℝ)(i:SelectionGridIndex):MeasurableSet (selectionGridBox R i):=
  measurableSet_eq_fun (selectionGridIndex_measurable R) measurable_const

lemma selectionGrid_floor_difference {u v K:ℝ}{m:ℤ}(h:|u-v|<K)(hK:K≤(m:ℝ)-1):
    -m≤⌊u⌋-⌊v⌋ ∧ ⌊u⌋-⌊v⌋≤m := by
  have hu0:=Int.floor_le u
  have hu1:=Int.lt_floor_add_one u
  have hv0:=Int.floor_le v
  have hv1:=Int.lt_floor_add_one v
  have hab:=abs_lt.mp h
  constructor
  · have hh:(-(m:ℝ))≤((⌊u⌋:ℤ):ℝ)-((⌊v⌋:ℤ):ℝ):=by linarith
    exact_mod_cast hh
  · have hh:((⌊u⌋:ℤ):ℝ)-((⌊v⌋:ℤ):ℝ)≤(m:ℝ):=by linarith
    exact_mod_cast hh

lemma selectionGrid_neighbor {R:ℝ}(hR:0<R){z y:SpaceTime 1}(hy:y∈ball z (3*R)):
    actualSelectionGridIndex R y-actualSelectionGridIndex R z∈selectionGridOffsets := by
  change dist y z<3*R at hy
  rw [parabolic_dist,max_lt_iff] at hy
  have hx:|y.1 0-z.1 0|≤‖y.1-z.1‖:=by
    simpa only [Real.norm_eq_abs,PiLp.sub_apply] using PiLp.norm_apply_le (y.1-z.1) 0
  have ht : |timeValue y.2-timeValue z.2|<(3*R)^2:=(sqrt_abs_lt_iff (by positivity)).mp hy.2
  have hX:|y.1 0/R-z.1 0/R|<3:=by
    rw [←sub_div,abs_div,abs_of_pos hR]
    exact (div_lt_iff₀ hR).2 (hx.trans_lt hy.1)
  have hT:|timeValue y.2/R^2-timeValue z.2/R^2|<9:=by
    rw [←sub_div,abs_div,abs_of_pos (sq_pos_of_pos hR)]
    apply (div_lt_iff₀ (sq_pos_of_pos hR)).2
    nlinarith
  have h1:=selectionGrid_floor_difference (m:=4) hX (by norm_num)
  have h2:=selectionGrid_floor_difference (m:=10) hT (by norm_num)
  unfold actualSelectionGridIndex selectionGridOffsets
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr h1,Finset.mem_Icc.mpr h2⟩

def selectionGridMass (ν:Measure (SpaceTime 1))(R:ℝ)(i:SelectionGridIndex):ℝ≥0∞:=ν (selectionGridBox R i)

def selectionGridNeighborSum (m:SelectionGridIndex→ℝ≥0∞)(i:SelectionGridIndex):ℝ≥0∞:=
  ∑ δ∈selectionGridOffsets,m (i+δ)

lemma selectionGrid_ball_mass (ν:Measure (SpaceTime 1)){R:ℝ}(hR:0<R)(z:SpaceTime 1):
    ν (ball z (3*R))≤selectionGridNeighborSum (selectionGridMass ν R) (actualSelectionGridIndex R z) := by
  have hIn:ball z (3*R)⊆⋃δ∈selectionGridOffsets,selectionGridBox R (actualSelectionGridIndex R z+δ):=by
    intro y hy
    refine mem_iUnion.mpr ⟨actualSelectionGridIndex R y-actualSelectionGridIndex R z,mem_iUnion.mpr ⟨selectionGrid_neighbor hR hy,?_⟩⟩
    unfold selectionGridBox
    simp only [mem_setOf_eq]
    abel
  exact (measure_mono hIn).trans (measure_biUnion_finset_le selectionGridOffsets _)

lemma selection_sum_power {ι:Type*}(S:Finset ι)(m:ι→ℝ≥0∞){θ:ℝ}(hθ:0<θ)(hθ1:θ≤1):
    (∑i∈S,m i)^θ≤∑i∈S,(m i)^θ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos hθ]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (ENNReal.rpow_add_le_add_rpow _ _ hθ.le hθ1).trans (add_le_add le_rfl ih)

lemma selection_pair_power {a b:ℝ≥0∞}{θ:ℝ}(hθ:0<θ):
    a*b^θ≤a^(1+θ)+b^(1+θ) := by
  rcases le_total a b with h|h
  · calc
      _≤b*b^θ := mul_le_mul_left h _
      _=b^(1+θ) := by rw [ENNReal.rpow_add_of_nonneg _ _ (by norm_num) hθ.le,ENNReal.rpow_one]
      _≤_ := le_add_self
  · calc
      _≤a*a^θ := mul_le_mul_right (ENNReal.rpow_le_rpow h hθ.le) _
      _=a^(1+θ) := by rw [ENNReal.rpow_add_of_nonneg _ _ (by norm_num) hθ.le,ENNReal.rpow_one]
      _≤_ := le_self_add

/-- Numeric constant 378≤385 from actual translation-neighbor graph,
for arbitrary countably supported masses including extended values. -/
theorem actual_selection_neighbor_energy (m:SelectionGridIndex→ℝ≥0∞){θ:ℝ}(hθ:0<θ)(hθ1:θ≤1):
    (∑'i,m i*(selectionGridNeighborSum m i)^θ)≤385*(∑'i,(m i)^(1+θ)) := by
  let E:=∑'i,(m i)^(1+θ)
  calc
    _≤∑'i,∑δ∈selectionGridOffsets,((m i)^(1+θ)+(m (i+δ))^(1+θ)) := by
      apply tsum_le_tsum
      intro i
      unfold selectionGridNeighborSum
      apply (mul_le_mul_right (selection_sum_power selectionGridOffsets (fun δ=>m (i+δ)) hθ hθ1) _).trans
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun δ _=>selection_pair_power hθ
    _=∑δ∈selectionGridOffsets,∑'i,((m i)^(1+θ)+(m (i+δ))^(1+θ)) := by
      first | exact Summable.tsum_finsetSum (fun _ _=>CompleteLattice.summable) | exact (Summable.tsum_finsetSum (fun _ _=>CompleteLattice.summable)).symm
    _=∑δ∈selectionGridOffsets,(E+E) := by
      apply Finset.sum_congr rfl
      intro δ hδ
      rw [ENNReal.tsum_add]
      have hShift:(∑'a:SelectionGridIndex,(m (a+δ))^(1+θ))=E:=
        (Equiv.addRight δ).tsum_eq (fun i=>(m i)^(1+θ))
      rw [hShift]
    _≤_ := by
      rw [Finset.sum_const,nsmul_eq_mul,selectionGridOffsets_card]
      change (189:ℝ≥0∞)*(E+E)≤385*E
      rw [←two_mul,←mul_assoc]
      exact mul_le_mul_left (by norm_num : (189:ℝ≥0∞)*2≤385) _

/-- Actual finite-stage bad-ball mass, multiplied by the threshold
power. This is the source Markov neighbor estimate without assuming
independence of geometric cells or a finite grid. -/
theorem actual_selection_grid_bad_mass (ν:Measure (SpaceTime 1)){R:ℝ}(hR:0<R)
    (A:ℝ≥0∞){θ:ℝ}(hθ:0<θ)(hθ1:θ≤1):
    ν {z|A<ν (ball z (3*R))}*A^θ≤
      385*(∑'i,(selectionGridMass ν R i)^(1+θ)) := by
  let B:Set (SpaceTime 1):={z|A<ν (ball z (3*R))}
  let m:=selectionGridMass ν R
  have hCover:B⊆⋃i:SelectionGridIndex,B∩selectionGridBox R i:=by
    intro z hz
    exact mem_iUnion.mpr ⟨actualSelectionGridIndex R z,hz,rfl⟩
  have hMass:ν B≤∑'i:SelectionGridIndex,ν (B∩selectionGridBox R i):=
    (measure_mono (μ:=ν) hCover).trans (measure_iUnion_le _)
  change ν B*A^θ≤_
  calc
    _≤(∑'i:SelectionGridIndex,ν (B∩selectionGridBox R i))*A^θ := mul_le_mul_left hMass _
    _=∑'i:SelectionGridIndex,ν (B∩selectionGridBox R i)*A^θ := by rw [ENNReal.tsum_mul_right]
    _≤∑'i:SelectionGridIndex,m i*(selectionGridNeighborSum m i)^θ := by
      apply tsum_le_tsum
      intro i
      by_cases h:(B∩selectionGridBox R i).Nonempty
      · obtain ⟨z,hz⟩:=h
        have hBall:=selectionGrid_ball_mass ν hR z
        have hI:actualSelectionGridIndex R z=i:=hz.2
        rw [hI] at hBall
        have hA:A≤selectionGridNeighborSum m i:=(le_of_lt hz.1).trans hBall
        have hB:ν (B∩selectionGridBox R i)≤m i:=measure_mono inter_subset_right
        exact mul_le_mul hB (ENNReal.rpow_le_rpow hA hθ.le) zero_le zero_le
      · change ν (B∩selectionGridBox R i)*A^θ≤_
        rw [Set.not_nonempty_iff_eq_empty.mp h,measure_empty,zero_mul]
        exact zero_le
    _≤_ := actual_selection_neighbor_energy m hθ hθ1

end Caloric.Actual
