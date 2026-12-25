import R506.Hessian
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section
namespace PTZ.R506
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {ι : Type*} [Fintype ι]

def smoothBody (L R h : ℝ) (u : ι → V) : Set V := {z | smoothDef L R h u z ≤ 0}
theorem smoothBody_closed (L R h : ℝ) (u : ι → V) : IsClosed (smoothBody L R h u) :=
  isClosed_le (smooth_diff L R h u).continuous continuous_const

theorem smoothBody_subset {L R h : ℝ} (hL : 0 < L) (hR : 0 < R) (u : ι → V) :
    smoothBody L R h u ⊆ cutBody R h u := by
  intro z hz
  change Real.exp _ + ∑ i, Real.exp (L*(⟪u i,z⟫_ℝ-(R-h))) - 1 ≤ 0 at hz
  have hsum : 0 ≤ ∑ i, Real.exp (L*(⟪u i,z⟫_ℝ-(R-h))) := Finset.sum_nonneg (fun i _ => (Real.exp_pos _).le)
  have hball : Real.exp (L*(‖z‖^2-R^2)) ≤ 1 := by linarith
  have hB := Real.exp_le_one_iff.mp hball
  constructor
  · rw [Metric.mem_closedBall,dist_zero_right]
    have hn := nonpos_of_mul_nonpos_right hB hL
    nlinarith [norm_nonneg z]
  · apply mem_iInter.mpr; intro i
    change ⟪u i,z⟫_ℝ ≤ R-h
    have hii := Finset.single_le_sum (f := fun i => Real.exp (L*(⟪u i,z⟫_ℝ-(R-h))))
      (fun i _ => (Real.exp_pos _).le) (Finset.mem_univ i)
    have hi : Real.exp (L*(⟪u i,z⟫_ℝ-(R-h))) ≤ 1 := by linarith [Real.exp_pos (L*(‖z‖^2-R^2))]
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right (Real.exp_le_one_iff.mp hi) hL)

private theorem exp_neg_limit {a : ℝ} (ha : a < 0) :
    Tendsto (fun n : ℕ => Real.exp ((n+1:ℝ)*a)) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := tendsto_atTop_mono (fun n : ℕ => show (n:ℝ) ≤ (n:ℝ)+1 by linarith) tendsto_natCast_atTop_atTop
  simpa [mul_comm,Function.comp_def] using Real.tendsto_exp_atBot.comp (hn.const_mul_atTop_of_neg ha)

theorem strict_interior (R h : ℝ) (hR : 0<R) (u : ι → V) (hu : ∀ i, ‖u i‖=1)
    {z : V} (hz : z ∈ interior (cutBody R h u)) :
    ‖z‖<R ∧ ∀ i, ⟪u i,z⟫_ℝ < R-h := by
  have hzb := interior_mono (s := cutBody R h u) (t := Metric.closedBall 0 R) Set.inter_subset_left hz
  rw [interior_closedBall _ hR.ne',Metric.mem_ball,dist_zero_right] at hzb
  refine ⟨hzb,?_⟩
  obtain ⟨δ,hδ,hδb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  intro i
  have hm : z+(δ/2) • u i ∈ Metric.ball z δ := by
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (half_pos hδ),hu i]
    linarith
  have hi := mem_iInter.mp (hδb hm).2 i
  change ⟪u i,z+(δ/2) • u i⟫_ℝ ≤ R-h at hi
  rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hu i] at hi
  linarith

theorem interior_eventually (R h : ℝ) (hR : 0<R) (u : ι → V) (hu : ∀ i, ‖u i‖=1)
    {z : V} (hz : z ∈ interior (cutBody R h u)) :
    ∀ᶠ n : ℕ in atTop, z ∈ smoothBody (n+1:ℝ) R h u := by
  obtain ⟨hb,hi⟩ := strict_interior R h hR u hu hz
  have h1 := exp_neg_limit (a := ‖z‖^2-R^2) (by nlinarith [mul_self_lt_mul_self (norm_nonneg z) hb])
  have h2 := tendsto_finset_sum Finset.univ (fun i _ => exp_neg_limit (a := ⟪u i,z⟫_ℝ-(R-h)) (sub_neg.mpr (hi i)))
  have hh := h1.add h2
  simp only [Finset.sum_const_zero,add_zero] at hh
  filter_upwards [hh.eventually_lt_const (by norm_num : (0:ℝ)<1)] with n hn
  change smoothDef _ _ _ _ _ ≤ 0
  unfold smoothDef; linarith

theorem eventual_innerBall {R h : ℝ} (hR : 1≤R) (hh : 0<h) (hhR : 4*h≤R)
    (u : ι → V) (hu : ∀ i, ‖u i‖=1) :
    ∀ᶠ n : ℕ in atTop, ∀ z ∈ Metric.closedBall (0:V) (R-2*h),
      smoothDef (n+1:ℝ) R h u z < 0 := by
  have lim := (exp_neg_limit (a := -h) (neg_neg_of_pos hh)).const_mul ((Fintype.card ι:ℝ)+1)
  rw [mul_zero] at lim
  filter_upwards [lim.eventually_lt_const (show (0:ℝ)<1 by norm_num)] with n hn z hz
  have hzN : ‖z‖ ≤ R-2*h := by simpa [Metric.mem_closedBall] using hz
  have hb : ‖z‖^2-R^2 ≤ -h := by
    nlinarith [mul_self_le_mul_self (norm_nonneg _) hzN, mul_nonneg hh.le (sub_nonneg.mpr hhR),mul_le_mul_of_nonneg_right hR hh.le]
  have hi (i : ι) : ⟪u i,z⟫_ℝ - (R-h) ≤ -h := by
    have hp := real_inner_le_norm (u i) z
    rw [hu i,one_mul] at hp; linarith
  have he {a : ℝ} (ha : a ≤ -h) : Real.exp ((n+1:ℝ)*a) ≤ Real.exp ((n+1:ℝ)*(-h)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ha (by positivity))
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => he (hi i))
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hsum
  unfold smoothDef; nlinarith [he hb]

end PTZ.R506
