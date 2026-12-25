import R136.BVActualDiffuse
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

/-- For any finite actual Borel measure, there is a measurable countable
finite-Hausdorff-measure core that captures all mass on such sets. -/
theorem finiteMeasure_Hcore_exists {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (n:ℕ):
    ∃ A:ℕ→Set (BVSpace d), (∀ k,MeasurableSet (A k) ∧ μH[(n:ℝ)] (A k)<⊤) ∧
      ∀ S:Set (BVSpace d),μH[(n:ℝ)] S<⊤→μ (S\⋃k,A k)=0:=by
  let Z:Set ℝ:={z|∃ A:Set (BVSpace d),MeasurableSet A ∧ μH[(n:ℝ)] A<⊤ ∧ z=(μ A).toReal}
  have hZne:Z.Nonempty:=⟨0,∅,MeasurableSet.empty,by simp,by simp⟩
  have hZbd:BddAbove Z:=by
    refine ⟨(μ univ).toReal,?_⟩
    rintro z ⟨A,hAm,hAH,hz⟩
    rw [hz]
    exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (subset_univ _))
  let L:=sSup Z
  have H(k:ℕ):∃ A:Set (BVSpace d),MeasurableSet A ∧ μH[(n:ℝ)] A<⊤ ∧ L-1/((k:ℝ)+1)<(μ A).toReal:=by
    obtain ⟨z,hz,hL⟩:=exists_lt_of_lt_csSup hZne (sub_lt_self L (by positivity:0<1/((k:ℝ)+1)))
    obtain ⟨A,hAm,hAH,he⟩:=hz
    exact ⟨A,hAm,hAH,he ▸ hL⟩
  choose A hAm hAH hAμ using H
  let B:=⋃k,A k
  have hBm:MeasurableSet B:=MeasurableSet.iUnion hAm
  have hNull(S:Set (BVSpace d)) (hSm:MeasurableSet S) (hSH:μH[(n:ℝ)] S<⊤):μ (S\B)=0:=by
    have Hk(k:ℕ):(μ (S\B)).toReal≤1/((k:ℝ)+1):=by
      have hU:MeasurableSet (A k∪S):=(hAm k).union hSm
      have hUH:μH[(n:ℝ)] (A k∪S)<⊤:=(measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hAH k,hSH⟩)
      have hL:(μ (A k∪S)).toReal≤L:=le_csSup hZbd ⟨_,hU,hUH,rfl⟩
      have hDisj:Disjoint (A k) (S\B):=by
        rw [Set.disjoint_left]
        intro x hx hy
        exact hy.2 (mem_iUnion.mpr ⟨k,hx⟩)
      have H:μ (A k)+μ (S\B)≤μ (A k∪S):=by
        rw [←measure_union hDisj (hSm.diff hBm)]
        exact measure_mono (union_subset_union le_rfl (diff_subset))
      have H':=(ENNReal.toReal_mono (measure_ne_top μ _) H)
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at H'
      linarith [hAμ k]
    have h0:(μ (S\B)).toReal≤0:=ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat Hk
    by_contra h
    exact (ENNReal.toReal_ne_zero.mpr ⟨h,measure_ne_top μ _⟩) (le_antisymm h0 ENNReal.toReal_nonneg)
  refine ⟨A,fun k=>⟨hAm k,hAH k⟩,?_⟩
  intro S hS
  let T:=toMeasurable (μH[(n:ℝ)]) S
  have hTm:MeasurableSet T:=measurableSet_toMeasurable _ _
  have hTH:μH[(n:ℝ)] T<⊤:=by simpa [T,measure_toMeasurable] using hS
  exact measure_mono_null (Set.diff_subset_diff_left (subset_toMeasurable _ _)) (hNull T hTm hTH)

def HcorePieces {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (n:ℕ):ℕ→Set (BVSpace d):=
  Classical.choose (finiteMeasure_Hcore_exists μ n)
lemma HcorePieces_spec {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (n:ℕ):
    (∀ k,MeasurableSet (HcorePieces μ n k) ∧ μH[(n:ℝ)] (HcorePieces μ n k)<⊤) ∧
      ∀ S:Set (BVSpace d),μH[(n:ℝ)] S<⊤→μ (S\⋃k,HcorePieces μ n k)=0:=
  Classical.choose_spec (finiteMeasure_Hcore_exists μ n)

def Hcore {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (n:ℕ):Set (BVSpace d):=
  ⋃ k,HcorePieces μ n k
lemma Hcore_measurable {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (n:ℕ):MeasurableSet (Hcore μ n):=
  MeasurableSet.iUnion (fun k=>(HcorePieces_spec μ n).1 k |>.1)

def HdiffusePart {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (n:ℕ):Measure (BVSpace d):=
  μ.restrict (Hcore μ n)ᶜ
lemma HdiffusePart_le {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (n:ℕ):HdiffusePart μ n≤μ:=
  Measure.restrict_le_self
lemma HdiffusePart_null {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (n:ℕ)
    (S:Set (BVSpace d)) (hS:μH[(n:ℝ)] S<⊤):HdiffusePart μ n S=0:=by
  rw [HdiffusePart,Measure.restrict_apply' (Hcore_measurable μ n).compl]
  exact (HcorePieces_spec μ n).2 S hS
lemma HdiffusePart_maximal {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (n:ℕ)
    (ν:Measure (BVSpace d)) (hν:ν≤μ)
    (hH:∀ A:Set (BVSpace d),μH[(n:ℝ)] A<⊤→ν A=0):
    ν≤HdiffusePart μ n:=by
  have hB:ν (Hcore μ n)=0:=measure_iUnion_null (fun k=>hH _ ((HcorePieces_spec μ n).1 k).2)
  have hEq:ν.restrict (Hcore μ n)ᶜ=ν:=Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff];simpa using hB)
  rw [←hEq]
  exact Measure.restrict_mono (le_refl _) hν

end
end R136
