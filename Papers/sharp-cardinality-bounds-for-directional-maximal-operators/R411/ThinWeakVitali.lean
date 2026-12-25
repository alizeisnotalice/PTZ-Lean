import R411.PositiveWeakAll
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 500000
theorem euclidVitali_mass {k : ℕ} (hk : 0<k) (g : DVec k→ℝ≥0∞) (E : Set (DVec k)) (a0 : ℝ≥0∞) (R : ℝ)
    (h : ∀ t∈E, ∃ r : ℝ, 0<r ∧ r≤R ∧
       a0*volume (closedBall t r)≤∫⁻ s in closedBall t r,g s) :
    a0*volume E≤(5:ℝ≥0∞)^k*∫⁻ t,g t := by
  classical
  letI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  let r : E→ℝ := fun t=>Classical.choose (h t.val t.property)
  have hr (t : E) : 0<r t ∧ r t≤R ∧
      a0*volume (closedBall (t:DVec k) (r t))≤∫⁻ s in closedBall (t:DVec k) (r t),g s :=
    Classical.choose_spec (h t.val t.property)
  obtain ⟨u,_,hd,hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    (univ:Set E) (fun t=> (t:DVec k)) r R (fun t _=>(hr t).2.1) 5 (by norm_num)
  have hcount : u.Countable := hd.countable_of_nonempty_interior (by
    intro t ht
    refine ⟨(t:DVec k),?_⟩
    exact interior_mono ball_subset_closedBall (by
      rw [isOpen_ball.interior_eq]
      exact mem_ball_self (hr t).1))
  letI : Countable u := hcount.to_subtype
  let B : u→Set (DVec k) := fun t=>closedBall (t.val:DVec k) (r t.val)
  let B5 : u→Set (DVec k) := fun t=>closedBall (t.val:DVec k) (5*r t.val)
  have hE : E⊆⋃ t : u,B5 t := by
    intro t ht
    let a : E := ⟨t,ht⟩
    obtain ⟨b,hb,hsub⟩ := hcov a (mem_univ _)
    exact mem_iUnion.mpr ⟨⟨b,hb⟩,hsub (mem_closedBall_self (hr a).1.le)⟩
  have hm : ∀ t : u, volume (B5 t)=(5:ℝ≥0∞)^k*volume (B t) := by
    intro t
    simp only [B,B5,DVec,EuclideanSpace.volume_closedBall, Fintype.card_fin]
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤5), mul_pow, mul_assoc]
    norm_num
  have hdis : Pairwise (Function.onFun Disjoint B) := by
    intro a b hab
    exact hd a.property b.property (fun h=>hab (Subtype.ext h))
  have hA : a0*volume E ≤ a0*∑' t : u, volume (B5 t) :=
    mul_le_mul_left' ((measure_mono hE).trans (measure_iUnion_le B5)) a0
  have hB : a0*∑' t : u, volume (B5 t) = (5:ℝ≥0∞)^k*∑' t : u, a0*volume (B t) := by
    simp_rw [hm,ENNReal.tsum_mul_left]
    ac_rfl
  have hC : (∑' t : u, a0*volume (B t)) ≤ ∑' t : u, ∫⁻ s in B t,g s :=
    ENNReal.tsum_le_tsum (fun t=>(hr t.val).2.2)
  have hD : (∑' t : u, ∫⁻ s in B t,g s) = ∫⁻ s in ⋃ t : u,B t,g s := by
    rw [lintegral_iUnion (fun _=>measurableSet_closedBall) hdis]
  have hE' : (∫⁻ s in ⋃ t : u,B t,g s) ≤ ∫⁻ s,g s := by
    conv_rhs => rw [← Measure.restrict_univ (μ:=(volume:Measure (DVec k)))]
    exact lintegral_mono_set (subset_univ _)
  exact hA.trans (hB.le.trans (mul_le_mul_left' (hC.trans (hD.le.trans hE')) ((5:ℝ≥0∞)^k)))

lemma euclid_ball_volume_mul {k : ℕ} (hk : 0<k) (x : DVec k) {c r : ℝ} (hc : 0≤c) :
    volume (ball x (c*r))=ENNReal.ofReal c^k*volume (ball (0:DVec k) r) := by
  letI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  simp only [DVec,EuclideanSpace.volume_ball,Fintype.card_fin]
  rw [ENNReal.ofReal_mul hc,mul_pow,mul_assoc]

lemma euclid_ball_volume_center {k : ℕ} (hk : 0<k) (x : DVec k) (r : ℝ) :
    volume (ball x r)=volume (ball (0:DVec k) r) := by
  letI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  simp only [DVec,EuclideanSpace.volume_ball,Fintype.card_fin]

lemma euclid_closedBall_volume {k : ℕ} (hk : 0<k) (x : DVec k) (r : ℝ) :
    volume (closedBall x r)=volume (ball (0:DVec k) r) := by
  letI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  simp only [DVec,EuclideanSpace.volume_ball,EuclideanSpace.volume_closedBall,Fintype.card_fin]

end
end R411
