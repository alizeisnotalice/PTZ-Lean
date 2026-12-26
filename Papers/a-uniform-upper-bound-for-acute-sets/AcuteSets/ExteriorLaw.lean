import AcuteSets.OuterGrowth

noncomputable section
namespace AcuteSets
open Set MeasureTheory Metric Filter
open scoped InnerProductSpace Pointwise ENNReal Topology BigOperators
variable {n : ℕ}

/-- True sublevel set of exterior distance is exactly the outer
parallel body, by compact nearest-point attainment. -/
theorem outerParallel_eq_distance {C : Set (Point (n+1))} (hC : IsCompact C) (hne : C.Nonempty) {s : ℝ} (hs : 0≤s) :
    outerParallel C s={x | infDist x C≤s} := by
  ext x;constructor
  · rintro ⟨y,hy,z,⟨w,hw,rfl⟩,rfl⟩
    have hwn : ‖w‖≤1 := by simpa only [mem_closedBall,dist_zero_right] using hw
    apply (infDist_le_dist_of_mem hy).trans
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs]
    simpa only [mul_one] using (mul_le_mul_of_nonneg_left hwn hs)
  · intro hx
    obtain ⟨y,hy,he⟩ := hC.exists_infDist_eq_dist hne x
    rcases eq_or_lt_of_le hs with h|h
    · rw [←h,outerParallel_zero]
      have hdist : dist x y≤0 := by rw [←he,h];exact hx
      have heq := dist_le_zero.mp hdist
      rwa [heq]
    · have hdist : ‖x-y‖≤s := by rw [←dist_eq_norm,←he];exact hx
      refine ⟨y,hy,s • (s⁻¹ • (x-y)),⟨s⁻¹ • (x-y),?_,rfl⟩,?_⟩
      · rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hs),←div_eq_inv_mul]
        exact (div_le_one h).mpr hdist
      · rw [smul_smul,mul_inv_cancel₀ h.ne',one_smul]; change y+(x-y)=x; rw [add_comm y (x-y),sub_add_cancel]

/-- True normalized exterior-distance pushforward, with the whole
unbounded exterior, not a probability or truncated substitute. -/
def exteriorDistanceLaw (C : Set (Point (n+1))) : Measure ℝ :=
  Measure.map (fun x=>infDist x C) ((volume C)⁻¹ • volume.restrict Cᶜ)

theorem exteriorDistanceLaw_cdf {C : Set (Point (n+1))} (hC : IsCompact C) (hpos : 0<volume.real C) (s : ℝ) :
    exteriorDistanceLaw C (Iic s)=ENNReal.ofReal (exteriorFraction C (max s 0)-1) := by
  have hne : C.Nonempty := nonempty_of_measure_ne_zero ((ENNReal.toReal_pos_iff.mp hpos).1.ne')
  have hm := (continuous_infDist_pt C).measurable
  rw [exteriorDistanceLaw,Measure.map_apply hm measurableSet_Iic,Measure.smul_apply,smul_eq_mul,
    Measure.restrict_apply (hm measurableSet_Iic)]
  by_cases hs : 0≤s
  · rw [max_eq_left hs]
    have he : (fun x=>infDist x C) ⁻¹' Iic s∩Cᶜ=outerParallel C s\C := by
      rw [outerParallel_eq_distance hC hne hs];rfl
    rw [he]
    have hP := outerParallel_compact hC s
    have hPfin : volume (outerParallel C s\C)≠∞ := measure_ne_top_of_subset diff_subset hP.measure_ne_top
    have hμfin := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.toReal_pos_iff.mp hpos).1.ne') hPfin
    rw [←ENNReal.ofReal_toReal hμfin,ENNReal.toReal_mul,ENNReal.toReal_inv,←measureReal_def,←measureReal_def,
      measureReal_diff (body_subset_outerParallel C s) hC.measurableSet hP.measure_ne_top,exteriorFraction]
    congr 1
    field_simp [hpos.ne']
  · have hs' := le_of_not_ge hs
    rw [max_eq_right hs',exteriorFraction_zero C hpos,sub_self,ENNReal.ofReal_zero]
    have he : (fun x=>infDist x C) ⁻¹' Iic s=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hs (infDist_nonneg.trans hx)
    rw [he,empty_inter,measure_empty,mul_zero]

theorem exteriorDistanceLaw_interval {C : Set (Point (n+1))} (hC : IsCompact C) (hpos : 0<volume.real C)
    {a b : ℝ} (hab : a<b) :
    exteriorDistanceLaw C (Ioc a b)=ENNReal.ofReal (exteriorFraction C (max b 0)-exteriorFraction C (max a 0)) := by
  rw [←Iic_diff_Iic,measure_diff (Iic_subset_Iic.mpr hab.le) measurableSet_Iic.nullMeasurableSet
    (by rw [exteriorDistanceLaw_cdf hC hpos];exact ENNReal.ofReal_ne_top),
    exteriorDistanceLaw_cdf hC hpos,exteriorDistanceLaw_cdf hC hpos]
  rw [←ENNReal.ofReal_sub _ (sub_nonneg.mpr (exteriorFraction_ge_one hC hpos (le_max_right _ _)))]
  congr 1
  ring

end AcuteSets
