import R411.GeometryChanRaw
namespace R411
open Set Filter Metric
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 2200000

def geometryTestSign {d : ℕ} {Q : Type} (y : Q→DVec d) (ξ : DVec (d+1)) (a : Q) : ℝ :=
  if 0≤actualChartEval ξ (y a) then 1 else -1

def geometryTestNormal {d : ℕ} {Q : Type} (y : Q→DVec d) (ξ : DVec (d+1)) (a : Q) :=
  geometryTestSign y ξ a • actualChartDirection (y a)

def geometryTestSum {d : ℕ} {Q : Type} [Fintype Q] (y : Q→DVec d) (ξ : DVec (d+1)) :=
  ∑ a : Q,geometryTestNormal y ξ a

lemma geometryTestNormal_inner {d : ℕ} {Q : Type} (y : Q→DVec d) (ξ η : DVec (d+1)) (a : Q) :
    inner ℝ (geometryTestNormal y ξ a) η=geometryTestSign y ξ a * actualChartEval η (y a) := by
  rw [geometryTestNormal,real_inner_smul_left,real_inner_comm,← actualChartEval_eq_inner]

lemma geometryTestNormal_self {d : ℕ} {Q : Type} (y : Q→DVec d) (ξ : DVec (d+1)) (a : Q) :
    inner ℝ (geometryTestNormal y ξ a) ξ=|actualChartEval ξ (y a)| := by
  rw [geometryTestNormal_inner,geometryTestSign]
  split_ifs with h
  · rw [one_mul,abs_of_nonneg h]
  · rw [neg_one_mul,abs_of_neg (lt_of_not_ge h)]

def geometryTestSlice {d : ℕ} {Q : Type} [Fintype Q] (y : Q→DVec d) (ξ : DVec (d+1)) :
    Set (DVec (d+1)) :=
  {η | (∀ a,0 ≤ inner ℝ (geometryTestNormal y ξ a) η) ∧ inner ℝ (geometryTestSum y ξ) η=1}

lemma geometryTestSlice_bound {d : ℕ} {Q : Type} [Fintype Q] (y : Q→DVec d)
    (e : Fin (d+1) ↪ Q) (he : AffineIndependent ℝ (y ∘ e)) (ξ : DVec (d+1)) :
    ∃ R : ℝ,∀ η∈geometryTestSlice y ξ,‖η‖≤R := by
  let B := actualSimplexCoordinates (y ∘ e) he
  refine ⟨‖(B.symm : DVec (d+1)→L[ℝ]DVec (d+1))‖ * Real.sqrt (d+1:ℕ),?_⟩
  intro η hη
  have hSum : (∑ a : Q,inner ℝ (geometryTestNormal y ξ a) η)=1 := by
    rw [← sum_inner]
    exact hη.2
  have hBound (a : Q) : |actualChartEval η (y a)|≤1 := by
    have H := (Finset.single_le_sum (f:=fun a : Q=>inner ℝ (geometryTestNormal y ξ a) η)
      (fun b _=>hη.1 b) (Finset.mem_univ a))
    change inner ℝ (geometryTestNormal y ξ a) η≤_ at H
    rw [hSum,geometryTestNormal_inner] at H
    have h0 := hη.1 a
    rw [geometryTestNormal_inner] at h0
    unfold geometryTestSign at H h0
    split_ifs at H h0 with h
    · rw [abs_of_nonneg (by linarith : 0≤actualChartEval η (y a))]
      linarith
    · rw [abs_of_nonpos (by linarith : actualChartEval η (y a)≤0)]
      linarith
  have hB : ‖B η‖≤Real.sqrt (d+1:ℕ) := by
    rw [EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    have H (i : Fin (d+1)) : ‖B η i‖^2≤1 := by
      rw [Real.norm_eq_abs,actualSimplexCoordinates_apply]
      exact (pow_le_pow_left₀ (abs_nonneg _) (hBound (e i)) 2).trans_eq (by norm_num)
    exact (Finset.sum_le_sum (fun i _=>H i)).trans_eq (by simp)
  calc
    ‖η‖=‖B.symm (B η)‖ := by rw [B.symm_apply_apply]
    _ ≤ ‖(B.symm : DVec (d+1)→L[ℝ]DVec (d+1))‖*‖B η‖ := ContinuousLinearMap.le_opNorm (B.symm : DVec (d+1)→L[ℝ]DVec (d+1)) (B η)
    _ ≤ _ := mul_le_mul_of_nonneg_left hB (norm_nonneg _)

lemma geometryTestSlice_contains_scaled {d : ℕ} {Q : Type} [Fintype Q] (y : Q→DVec d)
    (e : Fin (d+1) ↪ Q) (he : AffineIndependent ℝ (y ∘ e))
    (ξ : DVec (d+1)) (hξ : ξ≠0) :
    ∃ r : ℝ,0<r ∧ r•ξ∈geometryTestSlice y ξ := by
  let t := inner ℝ (geometryTestSum y ξ) ξ
  have hs : t=∑ a : Q,|actualChartEval ξ (y a)| := by
    unfold t geometryTestSum
    rw [sum_inner]
    simp_rw [geometryTestNormal_self]
  have ht : 0<t := by
    rw [hs]
    apply lt_of_le_of_ne (Finset.sum_nonneg (fun a _=>abs_nonneg _))
    intro hh
    have H (a : Q) : actualChartEval ξ (y a)=0 := by
      have hh' := Finset.single_le_sum (f:=fun b : Q=>|actualChartEval ξ (y b)|)
        (fun b _=>abs_nonneg _) (Finset.mem_univ a)
      rw [← hh] at hh'
      exact abs_eq_zero.mp (le_antisymm hh' (abs_nonneg _))
    let B := actualSimplexCoordinates (y ∘ e) he
    apply hξ
    apply B.injective
    ext i
    rw [map_zero]
    exact (actualSimplexCoordinates_apply (y ∘ e) he ξ i).trans (H (e i))
  refine ⟨t⁻¹,inv_pos.mpr ht,?_⟩
  constructor
  · intro a
    rw [real_inner_smul_right,geometryTestNormal_self]
    exact mul_nonneg (inv_nonneg.mpr ht.le) (abs_nonneg _)
  · rw [real_inner_smul_right]
    exact inv_mul_cancel₀ ht.ne'

/-- Strict-sign crossing transfer for any sign-compatible convex
decomposition. If a test is tangent at the assigned boundary point,
that point is instead registered as a true hyperplane incidence. -/
theorem geometryTest_cross_or_incidence {d : ℕ} {Q I : Type} [Fintype Q] [Fintype I]
    (y : Q→DVec d) (ξ : DVec (d+1)) (r : ℝ) (hr : 0<r)
    (η : I→DVec (d+1)) (hη : ∀ i,η i∈geometryTestSlice y ξ)
    (lam : I→ℝ) (hL : ∀ i,0≤lam i) (hEq : r•ξ=∑ i,lam i•η i)
    (C : Set (DVec d)) (a : Q) (ha : y a∈closure (interior C))
    (hcross : ξ∈actualCrossMask C) :
    ∃ i,η i∈actualCrossMask C ∨ actualChartEval (η i) (y a)=0 := by
  have H (z : DVec d) : r*actualChartEval ξ z=∑ i,lam i*actualChartEval (η i) z := by
    have HH := congrArg (fun w : DVec (d+1)=>inner ℝ w (actualChartDirection z)) hEq
    simpa only [real_inner_smul_left,sum_inner,← actualChartEval_eq_inner] using HH
  obtain ⟨x,hx,z,hz,hneg,hpos⟩ := hcross
  by_cases h : 0≤actualChartEval ξ (y a)
  · have Hneg : ∑ i,lam i*actualChartEval (η i) x<0 := by rw [← H x]; exact mul_neg_of_pos_of_neg hr hneg
    obtain ⟨i,hi⟩ : ∃ i,actualChartEval (η i) x<0 := by
      by_contra! hn
      exact (not_lt_of_ge (Finset.sum_nonneg (fun i _=>mul_nonneg (hL i) (hn i)))) Hneg
    have hp := (hη i).1 a
    rw [geometryTestNormal_inner,geometryTestSign,if_pos h,one_mul] at hp
    rcases eq_or_lt_of_le hp with hp|hp
    · exact ⟨i,Or.inr hp.symm⟩
    · exact ⟨i,Or.inl (actualCrossMask_of_opposite_boundary (subset_closure hx) ha hi hp)⟩
  · have Hpos : 0<∑ i,lam i*actualChartEval (η i) z := by rw [← H z]; exact mul_pos hr hpos
    obtain ⟨i,hi⟩ : ∃ i,0 < actualChartEval (η i) z := by
      by_contra! hn
      have HH : (∑ i,lam i*actualChartEval (η i) z)≤0 := Finset.sum_nonpos (fun i _=>mul_nonpos_of_nonneg_of_nonpos (hL i) (hn i))
      exact (not_lt_of_ge HH) Hpos
    have hp := (hη i).1 a
    rw [geometryTestNormal_inner,geometryTestSign,if_neg h,neg_one_mul] at hp
    have hp' : actualChartEval (η i) (y a)≤0 := by linarith
    rcases eq_or_lt_of_le hp' with hp'|hp'
    · exact ⟨i,Or.inr hp'⟩
    · exact ⟨i,Or.inl (actualCrossMask_of_opposite_boundary ha (subset_closure hz) hp' hi)⟩

end
end R411
