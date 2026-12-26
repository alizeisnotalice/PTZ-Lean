import GridSqrt.GridGeometry

/-! Auxiliary fidelity receiver: the nonnegative extended formulation
of the finite-grid supremum in the proof is actually finite in each
positive dimension, bounded by a concrete finite real box. Draft. -/
noncomputable section
open scoped Classical
namespace GridSqrt
open MeasureTheory Set Finset Real
open scoped ENNReal BigOperators

def gridBoundingBox (n m : ℕ) : Set (Point n) :=
  Set.univ.pi (fun _ : Fin n=>Icc (-1:ℝ) (2*(m:ℝ)))

theorem gridBoundingBox_volume (n m : ℕ) :
    volume (gridBoundingBox n m)=ENNReal.ofReal ((2*(m:ℝ)+1)^n) := by
  unfold gridBoundingBox
  rw [volume_pi_pi]
  simp only [Real.volume_Icc,sub_neg_eq_add,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ←ENNReal.ofReal_pow (by positivity : 0≤2*(m:ℝ)+1)]

theorem gridLevel_subset_bounding {n m : ℕ} (hn : 0<n) (hm : 4≤m)
    {d : Point n} (hd : validSpacing m d) :
    gridLevel m d⊆gridBoundingBox n m := by
  intro x hx
  obtain ⟨j,hj,hjLevel⟩ := hx
  have hw : 0<weight n m := by unfold weight;exact ENNReal.ofReal_pos.mpr (by positivity)
  have hpos : 0<measureAverage (gridMeasure m d) (side n j) x := hw.trans_le hjLevel
  have hcap : (capturedLabels (m:=m) d (side n j) x).Nonempty := by
    apply Finset.card_pos.mp
    by_contra! hzero
    have hc : (capturedLabels (m:=m) d (side n j) x).card=0 := by omega
    unfold measureAverage at hpos
    rw [gridMeasure_cube,←capturedLabels_card d (side n j) x,hc,Nat.cast_zero,
      mul_zero,ENNReal.zero_div] at hpos
    exact (lt_irrefl 0 hpos).elim
  obtain ⟨k,hk⟩ := hcap
  have hb : side n j<2 := side_lt_two hn hm hj
  have hd2 (i : Fin n) : d i<2 := (hd i).2.trans_lt (by
    calc
      (2:ℝ)^(P m) < (2:ℝ)^(1:ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) (P_lt_one hm)
      _ = 2 := Real.rpow_one _)
  have hkMem (i : Fin n) : ((k i).val:ℝ)*d i∈Icc (x i-side n j/2) (x i+side n j/2) :=
    mem_sites.mp ((mem_capturedLabels k).mp hk i)
  intro i _
  have hdi := (hd i).1
  have hk0 : 0≤((k i).val:ℝ) := by positivity
  have hkm : ((k i).val:ℝ)≤(m:ℝ)-1 := by
    have h : (k i).val+1≤m := (k i).isLt
    have h' : ((k i).val:ℝ)+1≤m := by exact_mod_cast h
    linarith
  have hprod0 : 0≤((k i).val:ℝ)*d i := mul_nonneg hk0 (by linarith)
  have hprod : ((k i).val:ℝ)*d i≤2*(m:ℝ)-2 := by
    have h₁ := mul_le_mul_of_nonneg_left (hd2 i).le hk0
    linarith
  have hxy := hkMem i
  exact ⟨by linarith [hxy.2],by linarith [hxy.1]⟩

theorem gridBest_upper_finite {n m : ℕ} (hn : 0<n) (hm : 4≤m) :
    gridBest n m≤weight n m*ENNReal.ofReal ((2*(m:ℝ)+1)^n) := by
  unfold gridBest
  apply iSup_le
  intro d
  apply iSup_le
  intro hd
  rw [←gridBoundingBox_volume n m]
  exact mul_le_mul_right (measure_mono (gridLevel_subset_bounding hn hm hd)) _

theorem gridBest_finite {n m : ℕ} (hn : 0<n) (hm : 4≤m) :
    gridBest n m≠∞ := by
  exact ne_top_of_le_ne_top (by unfold weight;finiteness) (gridBest_upper_finite hn hm)

end GridSqrt
