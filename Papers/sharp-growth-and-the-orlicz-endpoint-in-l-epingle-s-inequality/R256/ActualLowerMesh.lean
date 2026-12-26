import R256.ActualGoodMesh

namespace R256.Actual
open Set MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal BigOperators

theorem good_pair_increment_power {J : ℕ} {u r : ℝ} {x : GSpace (2^J)}
    (hu : 0 ≤ u) (hr : 2 ≤ r) {a : ℕ×ℕ} (ha : a ∈ goodPairs J u x) :
    u ^ r * ((a.2-a.1 : ℕ) : ℝ) ≤ ‖gPartial (2^J) a.2 x - gPartial (2^J) a.1 x‖ ^ r := by
  obtain ⟨i,k,hk,rfl,hgood⟩ := goodPair_data ha
  have hsq : 0 < Real.sqrt ((2:ℝ)^k) := Real.sqrt_pos.mpr (by positivity)
  have hstep : u * Real.sqrt ((2:ℝ)^k) ≤
      |∑ j ∈ dyadBlock J i k, x j| := by
    unfold blockZ at hgood
    rw [abs_div, abs_of_pos hsq] at hgood
    exact (lt_div_iff₀ hsq).mp hgood |>.le
  have hs1 : 1 ≤ Real.sqrt ((2:ℝ)^k) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (one_le_pow₀ (by norm_num))
  have hpow : (2:ℝ)^k ≤ (Real.sqrt ((2:ℝ)^k))^r := by
    calc (2:ℝ)^k = (Real.sqrt ((2:ℝ)^k))^((2:ℕ):ℝ) := by
          rw [Real.rpow_natCast,Real.sq_sqrt (by positivity)]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hs1 (by exact_mod_cast hr)
  rw [show (dyadEnd i.val k-dyadStart i.val k) = 2^k by simp [dyadEnd],
    Nat.cast_pow, Nat.cast_ofNat, meshSpan_increment (2^J) _ _ x (by simp [dyadEnd]),
    show ‖(∑ j ∈ meshSpan (2^J) (dyadStart i.val k) (dyadEnd i.val k),x j)‖ =
      |∑ j ∈ dyadBlock J i k,x j| by rfl]
  calc u^r * (2:ℝ)^k ≤ u^r * (Real.sqrt ((2:ℝ)^k))^r :=
      mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hu _)
    _ = (u * Real.sqrt ((2:ℝ)^k))^r := (Real.mul_rpow hu hsq.le).symm
    _ ≤ _ := Real.rpow_le_rpow (mul_nonneg hu hsq.le) hstep (by linarith)

theorem lower_variation_from_goodCount (J : ℕ) (u r : ℝ) (x : GSpace (2^J))
    (hu : 0 ≤ u) (hr : 2 ≤ r) :
    ENNReal.ofReal (u * ((goodLeaves J u x).card : ℝ)^(1/r)) ≤
      variationR r (fun t => gPartial (2^J) t x) := by
  have hsum : u^r * ((goodLeaves J u x).card : ℝ) ≤
      ∑ a ∈ maximalGood J u x, ‖gPartial (2^J) a.2 x - gPartial (2^J) a.1 x‖ ^ r := by
    calc u^r * ((goodLeaves J u x).card : ℝ) ≤
        u^r * ((∑ a ∈ maximalGood J u x, (a.2-a.1)) : ℕ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast goodLeaves_card_le J u x) (Real.rpow_nonneg hu _)
      _ = ∑ a ∈ maximalGood J u x, u^r * ((a.2-a.1 : ℕ) : ℝ) := by push_cast; rw [Finset.mul_sum]
      _ ≤ _ := Finset.sum_le_sum (fun a ha =>
        good_pair_increment_power hu hr (Finset.mem_filter.mp ha).1)
  have hr0 : 0 < r := by linarith
  have hpow := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hu _) (by positivity)) hsum (one_div_pos.mpr hr0).le
  rw [Real.mul_rpow (Real.rpow_nonneg hu _) (by positivity), ← Real.rpow_mul hu,
    show r*(1/r)=1 by field_simp [ne_of_gt hr0], Real.rpow_one] at hpow
  refine (ENNReal.ofReal_le_ofReal hpow).trans ?_
  exact interval_packing_variation r hr0 (fun t => gPartial (2^J) t x) _
    (fun a ha => (goodPair_bounds (Finset.mem_filter.mp ha).1).1)
    (maximal_good_disjoint J u x)

def badLeaf (J : ℕ) (i : Fin (2^J)) (u : ℝ) : Set (GSpace (2^J)) :=
  {x | ∀ k ≤ J, |blockZ J i k x| ≤ u}

theorem measurable_badLeaf (J : ℕ) (i : Fin (2^J)) (u : ℝ) :
    MeasurableSet (badLeaf J i u) := by
  have heq : badLeaf J i u = ⋂ k : Fin (J+1), {x | |blockZ J i k.val x| ≤ u} := by
    ext x
    constructor
    · intro hx
      exact mem_iInter.mpr fun k => hx k.val (by omega)
    · intro hx k hk
      exact mem_iInter.mp hx ⟨k,by omega⟩
  rw [heq]
  apply MeasurableSet.iInter
  intro k
  have h : Measurable (blockZ J i k.val) := by unfold blockZ; fun_prop
  exact measurableSet_le h.abs measurable_const

noncomputable def badCount (J : ℕ) (u : ℝ) (x : GSpace (2^J)) : ℝ≥0∞ :=
  ∑ i : Fin (2^J), (badLeaf J i u).indicator (fun _ => 1) x

theorem measurable_badCount (J : ℕ) (u : ℝ) : Measurable (badCount J u) := by
  unfold badCount
  exact Finset.measurable_sum _ (fun i _ => measurable_const.indicator (measurable_badLeaf J i u))

theorem badCount_add_good (J : ℕ) (u : ℝ) (x : GSpace (2^J)) :
    badCount J u x + ((goodLeaves J u x).card : ℝ≥0∞) = ((2^J : ℕ) : ℝ≥0∞) := by
  classical
  have hg : ((goodLeaves J u x).card : ℝ≥0∞) =
      ∑ i : Fin (2^J), if x ∈ badLeaf J i u then 0 else 1 := by
    unfold goodLeaves
    rw [← Finset.sum_boole]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : x ∈ badLeaf J i u
    · rw [if_pos h,if_neg]
      intro h'
      obtain ⟨k,hk⟩ := h'
      exact not_lt_of_ge (h k.val (by omega)) hk
    · rw [if_neg h,if_pos]
      unfold badLeaf at h
      simp only [mem_setOf_eq, not_forall] at h
      obtain ⟨k,hk⟩ := h
      push_neg at hk
      exact ⟨⟨k,Nat.lt_succ_of_le hk.1⟩,hk.2⟩
  rw [hg,badCount,← Finset.sum_add_distrib]
  simp only [Set.indicator_apply]
  have hsum : ∑ i : Fin (2^J), ((if x ∈ badLeaf J i u then 1 else 0)+ (if x ∈ badLeaf J i u then 0 else 1) : ℝ≥0∞) =
      ∑ i : Fin (2^J), 1 := by
    apply Finset.sum_congr rfl
    intro i hi
    split_ifs <;> simp
  rw [hsum]
  simp

theorem badCount_integral_bound (J : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    ∫⁻ x, badCount J u x ∂gMeasure (2^J) 1 ≤
      ((2^J : ℕ) : ℝ≥0∞) *
        (gaussianReal 0 1 (Icc (-((1+Real.sqrt 2)*u)) ((1+Real.sqrt 2)*u))) ^ J := by
  unfold badCount
  rw [lintegral_finset_sum _ (fun i _ => measurable_const.indicator (measurable_badLeaf J i u))]
  calc (∑ i : Fin (2^J), ∫⁻ a, (badLeaf J i u).indicator (fun _ => 1) a ∂gMeasure (2^J) 1)
      = ∑ i : Fin (2^J), gMeasure (2^J) 1 (badLeaf J i u) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [lintegral_indicator (measurable_badLeaf J i u),lintegral_const,Measure.restrict_apply_univ,one_mul]
    _ ≤ ∑ _i : Fin (2^J), (gaussianReal 0 1 (Icc (-((1+Real.sqrt 2)*u)) ((1+Real.sqrt 2)*u))) ^ J :=
        Finset.sum_le_sum (fun i _ => gauss_tree_bad J i u hu)
    _ = _ := by simp [nsmul_eq_mul]

end R256.Actual
