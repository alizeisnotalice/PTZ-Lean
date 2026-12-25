import R411.PositiveWeakTransfer
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 500000

/-- True strict level set equality: arbitrary real radii can be replaced by
positive rational radii because the interval mass is monotone and the
normalizing denominator can be increased arbitrarily little. -/
theorem actualLineMax_level_eq_rat_union {n : ℕ} (v : DVec n) (f : DInput n)
    (a : ℝ) (ha : 0<a) :
    {x | ENNReal.ofReal a<actualLineMax v f x} =
      ⋃ j : ℕ,{x | ENNReal.ofReal a<actualRatLineMaxBounded v ((j:ℝ)+1) f x} := by
  ext x
  constructor
  · intro hx
    change ENNReal.ofReal a < ⨆ r : {r : ℝ // 0<r},actualLineAverage v r.val f x at hx
    rcases lt_iSup_iff.mp hx with ⟨r,hr⟩
    have hrpos : 0<r.val := r.property
    have hI := (positiveAverage_threshold ha hrpos _).mp hr
    obtain ⟨b,hb,hbr,hbI⟩ := ENNReal.lt_iff_exists_real_btwn.mp hI
    have hbpos : 0<b := ENNReal.ofReal_pos.mp ((zero_le _).trans_lt hbr)
    have hbr' : 2*r.val*a<b := (ENNReal.ofReal_lt_ofReal_iff hbpos).mp hbr
    have hrb : r.val < b/(2*a) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
    obtain ⟨q,hqr,hqb⟩ := exists_rat_btwn hrb
    have hqpos : 0<(q:ℝ) := hrpos.trans hqr
    have hqb' : 2*(q:ℝ)*a<b := by
      have H := (lt_div_iff₀ (by positivity : 0<2*a)).mp hqb
      linarith
    have hI' : (∫⁻ t in Icc (-r.val) r.val, ‖f (x-t•v)‖ₑ) ≤
        ∫⁻ t in Icc (-(q:ℝ)) (q:ℝ), ‖f (x-t•v)‖ₑ :=
      lintegral_mono_set (Icc_subset_Icc (by linarith) hqr.le)
    have hq : ENNReal.ofReal a<actualLineAverage v q f x :=
      (positiveAverage_threshold ha hqpos _).mpr
        (((ENNReal.ofReal_lt_ofReal_iff hbpos).mpr hqb').trans (hbI.trans_le hI'))
    obtain ⟨j,hj⟩ := exists_nat_gt (q:ℝ)
    have hqj : (q:ℝ)≤(j:ℝ)+1 := by linarith
    apply mem_iUnion.mpr
    refine ⟨j,?_⟩
    change ENNReal.ofReal a < ⨆ q : {q : ℚ // 0 < (q:ℝ) ∧ (q:ℝ)≤(j:ℝ)+1},actualLineAverage v q.val f x
    exact lt_iSup_iff.mpr ⟨⟨q,⟨hqpos,hqj⟩⟩,hq⟩
  · intro hx
    rcases mem_iUnion.mp hx with ⟨j,hj⟩
    change ENNReal.ofReal a < ⨆ q : {q : ℚ // 0 < (q:ℝ) ∧ (q:ℝ)≤(j:ℝ)+1},actualLineAverage v q.val f x at hj
    rcases lt_iSup_iff.mp hj with ⟨q,hq⟩
    change ENNReal.ofReal a < ⨆ r : {r : ℝ // 0<r},actualLineAverage v r.val f x
    exact lt_iSup_iff.mpr ⟨⟨q.val,q.property.1⟩,hq⟩

lemma actualRatLineMaxBounded_monotone {n : ℕ} (v : DVec n) (f : DInput n) (x : DVec n) :
    Monotone (fun R=>actualRatLineMaxBounded v R f x) := by
  intro R S hRS
  apply iSup_le
  intro q
  exact le_iSup (fun q : {q : ℚ // 0 < (q:ℝ) ∧ (q:ℝ)≤S}=>actualLineAverage v q.val f x)
    ⟨q.val,⟨q.property.1,q.property.2.trans hRS⟩⟩

/-- Every real radius, all dimensions and arbitrary measurable input;
uniform weak (1,1) constant 10 for each actual centered line maximal. -/
theorem actualLineMax_weak1 {n : ℕ} (v : DVec n) {f : DInput n} (hf : Measurable f)
    (a : ℝ) (ha : 0<a) :
    ENNReal.ofReal a*volume {x | ENNReal.ofReal a<actualLineMax v f x} ≤10*∫⁻ x,‖f x‖ₑ := by
  let E : ℕ→Set (DVec n) := fun j=>{x | ENNReal.ofReal a<actualRatLineMaxBounded v ((j:ℝ)+1) f x}
  have hm : Monotone E := by
    intro i j hij
    intro x hx
    exact hx.trans_le (actualRatLineMaxBounded_monotone v f x (by exact_mod_cast Nat.add_le_add_right hij 1))
  rw [actualLineMax_level_eq_rat_union v f a ha]
  change ENNReal.ofReal a*volume (⋃ j,E j)≤_
  rw [hm.measure_iUnion,ENNReal.mul_iSup]
  apply iSup_le
  intro j
  exact actualRatLineMaxBounded_weak1 v _ (by positivity) hf a ha

/-- Actual weak upper half of Theorem 1.1 for its positive line operator,
all N, all n (indeed no lower dimension threshold is needed for weak upper). -/
theorem paper_line_positive_weak_upper : ∀ n N : ℕ, ∀ V : Finset (DVec n),
    AdmissibleDirections V N → ∀ f : DInput n, Measurable f →
    actualWeakL1 (actualFiniteMax DirectionalKind.positive V f) ≤
      ENNReal.ofReal (10*N)*actualInputLp 1 f := by
  intro n N V hV f hf
  unfold actualWeakL1
  apply iSup_le
  intro a
  have H := weak_finite_union_bound
    (fun v : {v // v∈V}=>actualLineMax v.val f) a.property
    (10*∫⁻ x,‖f x‖ₑ) (fun v=>actualLineMax_weak1 v.val hf a.val a.property)
  change ENNReal.ofReal a.val*volume {x | ENNReal.ofReal a.val<⨆ v : {v // v∈V},actualLineMax v.val f x}≤_
  apply H.trans
  rw [show Fintype.card {v // v∈V}=V.card by simp,nsmul_eq_mul]
  have hcard : (V.card:ℝ≥0∞)≤N := by exact_mod_cast hV.1
  have Hcard := mul_le_mul_right' hcard (10*∫⁻ x,‖f x‖ₑ)
  refine Hcard.trans_eq ?_
  simp [actualInputLp,actualOutputLp,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤10)]
  ring

end
end R411
