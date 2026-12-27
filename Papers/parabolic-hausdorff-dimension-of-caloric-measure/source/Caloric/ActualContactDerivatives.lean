import Caloric.ActualContactSelect
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Actual one-sided time derivative and spatial second-directional
constraints at the true first contact. Draft; all derivatives are
derivatives of the ordinary smooth physical graph. -/
noncomputable section
open scoped Topology InnerProductSpace
namespace Caloric.Actual
open Set Filter Real Metric

/-- Second derivative at a global maximum is nonpositive, from the
strict first-derivative test on a right interval. -/
theorem globalMax_second_deriv_nonpos {f : ℝ→ℝ} (hf : Continuous f)
    (hmax : ∀ t,f t≤f 0) : deriv (deriv f) 0≤0 := by
  by_contra! hp
  have hm : IsLocalMax f 0 := Eventually.of_forall hmax
  have hzero := hm.deriv_eq_zero
  have he := deriv_pos_right_of_sign_deriv
    (nhdsWithin_le_nhds (eventually_nhdsWithin_sign_eq_of_deriv_pos hp hzero))
  obtain ⟨b,hb,hSub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  have hm' := strictMonoOn_of_deriv_pos (convex_Icc 0 b)
    hf.continuousOn (fun x hx=>by
      rw [interior_Icc] at hx
      exact hSub hx)
  exact (not_lt_of_ge (hmax b)) (hm' ⟨le_rfl,hb.le⟩ ⟨hb.le,le_rfl⟩ hb)

/-- The time derivative at the true first contact has the required
one-sided sign. This uses a left tangent vector belonging to the
interval cone, not a two-sided critical-point condition. -/
theorem firstContact_timeDerivative {n : ℕ} {v : OrdinaryST n→ℝ}
    {a t0 b : ℝ} (ha : 0<a) {y : Spatial n} {z : OrdinaryST n}
    (h : FirstContact v a t0 y b z)
    (hv : DifferentiableAt ℝ (fun t=>v (z.1,t)) z.2) :
    0≤1+deriv (fun t=>v (z.1,t)) z.2/a := by
  let f (t : ℝ) := t+v (z.1,t)/a-‖z.1-y‖^2/2
  have hmax : IsMaxOn f (Icc t0 z.2) z.2 := by
    intro t ht
    change contactHeight v a y (z.1,t)≤contactHeight v a y z
    rw [h.equality]
    rcases eq_or_lt_of_le ht.2 with he|hlt
    · rw [he]
      exact (by simpa using h.spatialMax z.1)
    · exact (h.earlier z.1 t ht.1 hlt).le
  have hd : HasDerivAt f (1+deriv (fun t=>v (z.1,t)) z.2/a) z.2 := by
    exact ((hasDerivAt_id z.2).add (hv.hasDerivAt.div_const a)).sub_const _
  have hcone : t0-z.2∈posTangentConeAt (Icc t0 z.2) z.2 := by
    apply sub_mem_posTangentConeAt_of_segment_subset
    rw [segment_symm,segment_eq_Icc h.timeLower.le]
  have hF := hmax.isLocalMaxOn.hasFDerivWithinAt_nonpos
    hd.hasFDerivAt.hasFDerivWithinAt hcone
  change (t0-z.2)*(1+deriv (fun t=>v (z.1,t)) z.2/a)≤0 at hF
  by_contra! hn
  exact (not_lt_of_ge hF) (mul_pos_of_neg_of_neg (sub_neg.mpr h.timeLower) hn)

/-- Polynomial expansion of the actual E-norm along a real line. -/
theorem norm_line_sq {n : ℕ} (x e : Spatial n) (r : ℝ) :
    ‖x+r • e‖^2=‖x‖^2+2*r*⟪x,e⟫_ℝ+r^2*‖e‖^2 := by
  rw [norm_add_sq_real,norm_smul,Real.norm_eq_abs,real_inner_smul_right]
  rw [mul_pow,sq_abs]
  ring

def directionalSecond {n : ℕ} (v : OrdinaryST n→ℝ) (z : OrdinaryST n)
    (e : Spatial n) : ℝ :=
  deriv (deriv (fun r : ℝ=>v (z.1+r • e,z.2))) 0

/-- For the real spatial Hessian, every direction has the actual
second derivative bounded above by a||e||². The assumptions are the
literal differentiability conditions along the given physical line. -/
theorem firstContact_directionalSecond_le {n : ℕ} {v : OrdinaryST n→ℝ}
    {a t0 b : ℝ} (ha : 0<a) {y : Spatial n} {z : OrdinaryST n}
    (h : FirstContact v a t0 y b z) (e : Spatial n)
    (hv : ∀ r : ℝ,DifferentiableAt ℝ (fun u : ℝ=>v (z.1+u • e,z.2)) r)
    (hv' : DifferentiableAt ℝ (deriv (fun u : ℝ=>v (z.1+u • e,z.2))) 0) :
    directionalSecond v z e≤a*‖e‖^2 := by
  let f (r : ℝ) := v (z.1+r • e,z.2)
  let g (r : ℝ) := contactHeight v a y (z.1+r • e,z.2)
  have hgmax : ∀ r,g r≤g 0 := by
    intro r
    unfold g
    have hz := h.spatialMax (z.1+r • e)
    simpa [h.equality] using hz
  have hgpoly (r : ℝ) : g r =
      z.2+f r/a-(‖z.1-y‖^2/2+r*⟪z.1-y,e⟫_ℝ+r^2*‖e‖^2/2) := by
    unfold g contactHeight f
    rw [show z.1+r • e-y=z.1-y+r • e by abel,norm_line_sq]
    ring
  have hgc : Continuous g := by
    have hc : Continuous f := continuous_iff_continuousAt.mpr (fun r=>(hv r).continuousAt)
    have he : g=(fun r=>z.2+f r/a-(‖z.1-y‖^2/2+r*⟪z.1-y,e⟫_ℝ+r^2*‖e‖^2/2)) :=
      funext hgpoly
    rw [he]
    fun_prop
  have hd (r : ℝ) : deriv g r=deriv f r/a-⟪z.1-y,e⟫_ℝ-r*‖e‖^2 := by
    have hf := (hv r).hasDerivAt
    have hpoly : HasDerivAt
        (fun r : ℝ=>‖z.1-y‖^2/2+r*⟪z.1-y,e⟫_ℝ+r^2*‖e‖^2/2)
        (⟪z.1-y,e⟫_ℝ+r*‖e‖^2) r := by
      convert (((hasDerivAt_id r).mul_const ⟪z.1-y,e⟫_ℝ).const_add (‖z.1-y‖^2/2)).add
        ((((hasDerivAt_id r).pow 2).mul_const (‖e‖^2)).div_const 2) using 1
      · funext t
        simp only [Pi.add_apply,Pi.pow_apply,id_eq]
        try ring
      · simp only [id_eq];ring
    have hh := ((hf.div_const a).const_add z.2).sub hpoly
    have hG : HasDerivAt g (deriv f r/a-⟪z.1-y,e⟫_ℝ-r*‖e‖^2) r := by
      convert hh using 1
      · ext t
        exact hgpoly t
      · ring
    exact hG.deriv
  have hd2 : deriv (deriv g) 0=deriv (deriv f) 0/a-‖e‖^2 := by
    rw [funext hd]
    have hf := hv'.hasDerivAt
    have hh := ((hf.div_const a).sub_const ⟪z.1-y,e⟫_ℝ).sub
      ((hasDerivAt_id 0).mul_const (‖e‖^2))
    have hdv : HasDerivAt (fun x=>deriv f x/a-⟪z.1-y,e⟫_ℝ-x*‖e‖^2)
      (deriv (deriv f) 0/a-‖e‖^2) 0 := by
      convert hh using 1
      · rfl
      · simp [f]
    exact hdv.deriv
  have hnonpos := globalMax_second_deriv_nonpos hgc hgmax
  rw [hd2] at hnonpos
  unfold directionalSecond
  change deriv (deriv f) 0≤_
  rw [mul_comm a]
  apply (div_le_iff₀ ha).mp
  linarith

end Caloric.Actual
