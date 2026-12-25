import R411.ThinWeakTransfer
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 500000

def actualThinAll {k m : ℕ} (W : ActualGrassmannian k m) (f : DInput m) (x : DVec m) : ℝ≥0∞ :=
  ⨆ r : {r : ℝ // 0<r}, actualThinAverage W r.val f x

lemma actualThinAll_level_eq_rat_union {k m : ℕ} (W : ActualGrassmannian k m) (f : DInput m)
    (a : ℝ) (ha : 0<a) :
    {x | ENNReal.ofReal a<actualThinAll W f x} =
      ⋃ j : ℕ,{x | ENNReal.ofReal a<actualRatThinMaxBounded W ((j:ℝ)+1) f x} := by
  ext x
  constructor
  · intro hx
    change ENNReal.ofReal a < ⨆ r : {r : ℝ // 0<r},actualThinAverage W r.val f x at hx
    rcases lt_iSup_iff.mp hx with ⟨r,hr⟩
    have hrpos : 0<r.val := r.property
    let I := ∫⁻ t in ball (0:DVec k) r.val, ‖f (x+actualPlaneFrame W t)‖ₑ
    have hI : ENNReal.ofReal a*volume (ball (0:DVec k) r.val)<I :=
      (positiveBall_threshold (k:=k) ha hrpos I).mp hr
    let G : ℝ→ℝ≥0∞ := fun q=>ENNReal.ofReal a*(ENNReal.ofReal (q^k)*volume (ball (0:DVec k) 1))
    have hG : Continuous G := by
      unfold G
      exact (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp
        ((ENNReal.continuous_mul_const (measure_ball_lt_top.ne : volume (ball (0:DVec k) 1)≠⊤)).comp
          (ENNReal.continuous_ofReal.comp (continuous_id.pow k)))
    have hGr : G r.val<I := by
      dsimp [G]
      rw [← actualThin_volume_normalizer hrpos]
      exact hI
    have hN : {q | G q<I}∈nhds r.val :=
      (hG.tendsto r.val).eventually (Iio_mem_nhds hGr)
    rcases Metric.mem_nhds_iff.mp hN with ⟨ε,hε,hεsub⟩
    obtain ⟨q,hqr,hqε⟩ := exists_rat_btwn (show r.val < r.val+ε by linarith)
    have hqpos : 0<(q:ℝ) := hrpos.trans hqr
    have hqm : (q:ℝ)∈ball r.val ε := by
      rw [mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hqr)]
      linarith
    have hqG : G (q:ℝ)<I := hεsub hqm
    have hqV : ENNReal.ofReal a*volume (ball (0:DVec k) (q:ℝ))<I := by
      rw [actualThin_volume_normalizer hqpos]
      exact hqG
    have hI' : I ≤ ∫⁻ t in ball (0:DVec k) (q:ℝ), ‖f (x+actualPlaneFrame W t)‖ₑ :=
      lintegral_mono_set (ball_subset_ball hqr.le)
    have hq : ENNReal.ofReal a<actualThinAverage W q f x :=
      (positiveBall_threshold (k:=k) ha hqpos _).mpr (hqV.trans_le hI')
    obtain ⟨j,hj⟩ := exists_nat_gt (q:ℝ)
    have hqj : (q:ℝ)≤(j:ℝ)+1 := by linarith
    apply mem_iUnion.mpr
    refine ⟨j,?_⟩
    change ENNReal.ofReal a < ⨆ q : {q : ℚ // 0 < (q:ℝ) ∧ (q:ℝ)≤(j:ℝ)+1},actualThinAverage W q.val f x
    exact lt_iSup_iff.mpr ⟨⟨q,⟨hqpos,hqj⟩⟩,hq⟩
  · intro hx
    rcases mem_iUnion.mp hx with ⟨j,hj⟩
    change ENNReal.ofReal a < ⨆ q : {q : ℚ // 0 < (q:ℝ) ∧ (q:ℝ)≤(j:ℝ)+1},actualThinAverage W q.val f x at hj
    rcases lt_iSup_iff.mp hj with ⟨q,hq⟩
    change ENNReal.ofReal a < ⨆ r : {r : ℝ // 0<r},actualThinAverage W r.val f x
    exact lt_iSup_iff.mpr ⟨⟨q.val,q.property.1⟩,hq⟩

lemma actualRatThinMaxBounded_monotone {k m : ℕ} (W : ActualGrassmannian k m) (f : DInput m) (x : DVec m) :
    Monotone (fun R=>actualRatThinMaxBounded W R f x) := by
  intro R S hRS
  apply iSup_le
  intro q
  exact le_iSup (fun q : {q : ℚ // 0 < (q:ℝ) ∧ (q:ℝ)≤S}=>actualThinAverage W q.val f x)
    ⟨q.val,⟨q.property.1,q.property.2.trans hRS⟩⟩

theorem actualThinAll_weak1 {k m : ℕ} (hk : 0<k) (W : ActualGrassmannian k m)
    {f : DInput m} (hf : Measurable f) (a : ℝ) (ha : 0<a) :
    ENNReal.ofReal a*volume {x | ENNReal.ofReal a<actualThinAll W f x} ≤(10:ℝ≥0∞)^k*∫⁻ x,‖f x‖ₑ := by
  let E : ℕ→Set (DVec m) := fun j=>{x | ENNReal.ofReal a<actualRatThinMaxBounded W ((j:ℝ)+1) f x}
  have hm : Monotone E := by
    intro i j hij
    intro x hx
    exact hx.trans_le (actualRatThinMaxBounded_monotone W f x (by exact_mod_cast Nat.add_le_add_right hij 1))
  rw [actualThinAll_level_eq_rat_union W f a ha]
  change ENNReal.ofReal a*volume (⋃ j,E j)≤_
  rw [hm.measure_iUnion,ENNReal.mul_iSup]
  apply iSup_le
  intro j
  exact actualRatThinMaxBounded_weak1 hk W _ (by positivity) hf a ha

/-- Actual weak upper half of Theorem 1.3 uniformly over every scale set.
Every positive k and all m, arbitrary finite actual Grassmannian input. -/
theorem paper_thin_weak_upper : ∀ k m N : ℕ, 0<k → ∀ V : Finset (ActualGrassmannian k m),
    V.card≤N → ∀ S : Set ℝ, S⊆Ioi 0 → ∀ f : DInput m, Measurable f →
      actualWeakL1 (actualThinMax V S f) ≤
        ENNReal.ofReal ((10:ℝ)^k*N)*actualInputLp 1 f := by
  intro k m N hk V hV S hS f hf
  unfold actualWeakL1
  apply iSup_le
  intro a
  have H : actualThinMax V S f ≤ fun x=>⨆ W : {W // W∈V},actualThinAll W.val f x := by
    intro x
    apply iSup_le
    intro W
    apply iSup_le
    intro r
    exact (le_iSup (fun r : {r : ℝ // 0<r}=>actualThinAverage W.val r.val f x) ⟨r.val,hS r.property⟩).trans
      (le_iSup (fun W : {W // W∈V}=>actualThinAll W.val f x) W)
  have hU := weak_finite_union_bound
    (fun W : {W // W∈V}=>actualThinAll W.val f) a.property
    ((10:ℝ≥0∞)^k*∫⁻ x,‖f x‖ₑ) (fun W=>actualThinAll_weak1 hk W.val hf a.val a.property)
  have hlev : {x | ENNReal.ofReal a.val<actualThinMax V S f x}⊆
      {x | ENNReal.ofReal a.val<⨆ W : {W // W∈V},actualThinAll W.val f x} :=
    fun x hx=>hx.trans_le (H x)
  refine (mul_le_mul_left' (measure_mono hlev) _).trans (hU.trans ?_)
  rw [show Fintype.card {W // W∈V}=V.card by simp,nsmul_eq_mul]
  have hcard : (V.card:ℝ≥0∞)≤N := by exact_mod_cast hV
  refine (mul_le_mul_right' hcard _).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤10)]
  simp [actualInputLp,actualOutputLp]
  ac_rfl

end
end R411
