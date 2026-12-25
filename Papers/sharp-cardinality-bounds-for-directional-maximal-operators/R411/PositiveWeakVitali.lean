import R411.HilbertMultiplierConsistency
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 500000
set_option diagnostics false

/-- True Lebesgue 1D Vitali mass bound, no measurability hypothesis on the
covered set. Witness balls are genuine intervals, radii uniformly bounded. -/
theorem realVitali_mass (g : ℝ→ℝ≥0∞) (E : Set ℝ) (a0 : ℝ≥0∞) (R : ℝ)
    (h : ∀ t∈E, ∃ r : ℝ, 0<r ∧ r≤R ∧
       a0*volume (closedBall t r)≤∫⁻ s in closedBall t r,g s) :
    a0*volume E≤5*∫⁻ t,g t := by
  classical
  let r : E→ℝ := fun t=>Classical.choose (h t.val t.property)
  have hr (t : E) : 0<r t ∧ r t≤R ∧
      a0*volume (closedBall (t:ℝ) (r t))≤∫⁻ s in closedBall (t:ℝ) (r t),g s :=
    Classical.choose_spec (h t.val t.property)
  obtain ⟨u,_,hd,hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    (univ:Set E) (fun t=> (t:ℝ)) r R (fun t _=>(hr t).2.1) 5 (by norm_num)
  have hcount : u.Countable := hd.countable_of_nonempty_interior (by
    intro t ht
    refine ⟨(t:ℝ),?_⟩
    exact interior_mono ball_subset_closedBall (by
      rw [isOpen_ball.interior_eq]
      exact mem_ball_self (hr t).1))
  letI : Countable u := hcount.to_subtype
  let B : u→Set ℝ := fun t=>closedBall (t.val:ℝ) (r t.val)
  let B5 : u→Set ℝ := fun t=>closedBall (t.val:ℝ) (5*r t.val)
  have hE : E⊆⋃ t : u,B5 t := by
    intro t ht
    let a : E := ⟨t,ht⟩
    obtain ⟨b,hb,hsub⟩ := hcov a (mem_univ _)
    exact mem_iUnion.mpr ⟨⟨b,hb⟩,hsub (mem_closedBall_self (hr a).1.le)⟩
  have hm : ∀ t : u, volume (B5 t)=5*volume (B t) := by
    intro t
    simp only [B,B5,Real.volume_closedBall]
    rw [show 2*(5*r t.val)=5*(2*r t.val) by ring,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤5)]
    norm_num
  have hdis : Pairwise (Function.onFun Disjoint B) := by
    intro a b hab
    exact hd a.property b.property (fun h=>hab (Subtype.ext h))
  have hA : a0*volume E ≤ a0*∑' t : u, volume (B5 t) :=
    mul_le_mul_left' ((measure_mono hE).trans (measure_iUnion_le B5)) a0
  have hB : a0*∑' t : u, volume (B5 t) = 5*∑' t : u, a0*volume (B t) := by
    simp_rw [hm,ENNReal.tsum_mul_left]
    ac_rfl
  have hC : (∑' t : u, a0*volume (B t)) ≤ ∑' t : u, ∫⁻ s in B t,g s :=
    ENNReal.tsum_le_tsum (fun t=>(hr t.val).2.2)
  have hD : (∑' t : u, ∫⁻ s in B t,g s) = ∫⁻ s in ⋃ t : u,B t,g s := by
    rw [lintegral_iUnion (fun _=>measurableSet_closedBall) hdis]
  have hE' : (∫⁻ s in ⋃ t : u,B t,g s) ≤ ∫⁻ s,g s := by
    conv_rhs => rw [← Measure.restrict_univ (μ:=(volume:Measure ℝ))]
    exact lintegral_mono_set (subset_univ _)
  exact hA.trans (hB.le.trans (mul_le_mul_left' (hC.trans (hD.le.trans hE')) 5))

lemma positiveAverage_threshold {a r : ℝ} (ha : 0<a) (hr : 0<r) (I : ℝ≥0∞) :
    ENNReal.ofReal a < ENNReal.ofReal (1/(2*r))*I ↔
      ENNReal.ofReal (2*r*a) < I := by
  rw [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_one,one_div,mul_comm,
    ← div_eq_mul_inv,ENNReal.lt_div_iff_mul_lt (Or.inl (by positivity)) (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul ha.le,mul_comm a]

/-- One-dimensional true weak (1,1) for any bounded family of positive
radii: no countability or integrability of g is needed for the covering. -/
theorem realMax_weak1_bounded_radii (g : ℝ→ℝ≥0∞) (a R : ℝ) (ha : 0<a) :
    ENNReal.ofReal a * volume {x : ℝ | ∃ r : ℝ, 0<r ∧ r≤R ∧
      ENNReal.ofReal a < ENNReal.ofReal (1/(2*r))*∫⁻ t in closedBall x r,g t}
      ≤ 5*∫⁻ t,g t := by
  apply realVitali_mass g _ (ENNReal.ofReal a) R
  intro t ht
  rcases ht with ⟨r,hr,hrR,havg⟩
  refine ⟨r,hr,hrR,?_⟩
  rw [Real.volume_closedBall,← ENNReal.ofReal_mul ha.le,mul_comm a]
  exact (positiveAverage_threshold ha hr _).mp havg |>.le

end
end R411
