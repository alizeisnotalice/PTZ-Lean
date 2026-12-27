import Caloric.ActualOrdinaryDifferential
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.DenselyOrdered

/-! Actual first-contact point of a bounded positive smooth graph.
The construction takes a minimum over a compact physical contact set,
rather than assuming an extremizer, a continuous max function or a
covering. Draft for Lemma 3. -/
noncomputable section
open scoped Topology InnerProductSpace
namespace Caloric.Actual
open Set Metric Real Filter

def contactHeight {n : ℕ} (v : OrdinaryST n→ℝ) (a : ℝ) (y : Spatial n)
    (z : OrdinaryST n) : ℝ := z.2+v z/a-‖z.1-y‖^2/2

def contactRadius (B a : ℝ) : ℝ := √(2*B/a)+1

theorem contactRadius_pos (B a : ℝ) : 0<contactRadius B a := by
  unfold contactRadius
  positivity

theorem contactRadius_sq_gt {B a : ℝ} (hB : 0≤B) (ha : 0<a) :
    B/a<(contactRadius B a)^2/2 := by
  have hu : 0≤2*B/a := by positivity
  have hs := Real.sq_sqrt hu
  unfold contactRadius
  have he : 2*B/a=2*(B/a) := by ring
  rw [he] at hs ⊢
  nlinarith [Real.sqrt_nonneg (2*(B/a))]

/-- Literal first-contact data. Both the first-in-time condition and
the global spatial comparison are proved, not imposed on v. -/
structure FirstContact {n : ℕ} (v : OrdinaryST n→ℝ) (a t0 : ℝ)
    (y : Spatial n) (b : ℝ) (z : OrdinaryST n) : Prop where
  timeLower : t0<z.2
  timeUpper : z.2≤b
  equality : contactHeight v a y z=b
  earlier : ∀ x : Spatial n,∀ t, t0≤t→t<z.2→contactHeight v a y (x,t)<b
  spatialMax : ∀ x : Spatial n,contactHeight v a y (x,z.2)≤b

/-- True compact minimization yields the first contact. Positivity and
the upper bound are only required on t≥t0. -/
theorem exists_firstContact {n : ℕ} (v : OrdinaryST n→ℝ)
    (hv : Continuous v) {a B t0 b : ℝ} (ha : 0<a) (hB : 0<B)
    (hgap : t0+B/a<b) (hbounded : ∀ z,t0≤z.2→0<v z ∧ v z≤B)
    (y : Spatial n) :
    ∃ z : OrdinaryST n,FirstContact v a t0 y b z := by
  let R := contactRadius B a
  let K : Set (OrdinaryST n) := closedBall y R ×ˢ Icc t0 b
  let C : Set (OrdinaryST n) := K∩{z | b≤contactHeight v a y z}
  have hcH : Continuous (contactHeight v a y) := by unfold contactHeight; fun_prop
  have hK : IsCompact K := (isCompact_closedBall y R).prod isCompact_Icc
  have hC : IsCompact C := hK.inter_right (isClosed_le continuous_const hcH)
  have hb : t0<b := lt_of_le_of_lt (by linarith [div_nonneg hB.le ha.le]) hgap
  have hR : 0<R := contactRadius_pos _ _
  have hex : C.Nonempty := by
    refine ⟨⟨y,b⟩,⟨⟨mem_closedBall_self hR.le,hb.le,le_rfl⟩,?_⟩⟩
    have h := (hbounded (y,b) hb.le).1
    simp [contactHeight]
    positivity
  obtain ⟨z,hz,hmin⟩ := hC.exists_isMinOn hex continuous_snd.continuousOn
  have hzK := hz.1
  have hzt0 : t0≤z.2 := hzK.2.1
  have hztb : z.2≤b := hzK.2.2
  have hgt : t0<z.2 := by
    by_contra! hh
    have he : z.2=t0 := le_antisymm hh hzt0
    have hvz := (hbounded z hzt0).2
    have hheight : b≤contactHeight v a y z := hz.2
    unfold contactHeight at hheight
    rw [he] at hheight
    have hbnd := div_le_div_of_nonneg_right hvz ha.le
    nlinarith [sq_nonneg ‖z.1-y‖]
  have earlier (x : Spatial n) (t : ℝ) (ht : t0≤t) (hzt : t<z.2) :
      contactHeight v a y (x,t)<b := by
    by_contra! hh
    have hx : x∈closedBall y R := by
      by_contra! hn
      have hn' : R<‖x-y‖ := by simpa [mem_closedBall,dist_eq_norm] using hn
      have hR2 : B/a<R^2/2 := contactRadius_sq_gt hB.le ha
      have hx2 : R^2<‖x-y‖^2 := by nlinarith [norm_nonneg (x-y)]
      have hvx := (hbounded (x,t) ht).2
      have hh' := div_le_div_of_nonneg_right hvx ha.le
      unfold contactHeight at hh
      nlinarith
    have hC' : (x,t)∈C := ⟨⟨hx,ht,hzt.le.trans hztb⟩,hh⟩
    exact (not_le_of_gt hzt) (hmin hC')
  have hmax (x : Spatial n) : contactHeight v a y (x,z.2)≤b := by
    let F (t : ℝ) := contactHeight v a y (x,t)
    have hFc : Continuous F := hcH.comp (continuous_const.prodMk continuous_id)
    have hclosed : IsClosed {t : ℝ | F t≤b} := isClosed_le hFc continuous_const
    have hsub : Ioo t0 z.2⊆{t : ℝ | F t≤b} := by
      intro t ht
      exact (earlier x t ht.1.le ht.2).le
    have hzclosure : z.2∈closure (Ioo t0 z.2) := by
      rw [closure_Ioo hgt.ne];exact ⟨hgt.le,le_rfl⟩
    exact closure_minimal hsub hclosed hzclosure
  have heq : contactHeight v a y z=b := le_antisymm
    (by simpa using hmax z.1) hz.2
  exact ⟨z,⟨hgt,hztb,heq,earlier,hmax⟩⟩

/-- Time and displacement bounds, uniform in the positive graph and
opening once it shares the actual bound B. -/
theorem firstContact_bounds {n : ℕ} {v : OrdinaryST n→ℝ}
    {a B t0 b : ℝ} (ha : 0<a) {y : Spatial n} {z : OrdinaryST n}
    (h : FirstContact v a t0 y b z)
    (hbounded : ∀ w,t0≤w.2→0<v w ∧ v w≤B) :
    0≤b-z.2 ∧ b-z.2≤B/a ∧ ‖z.1-y‖^2≤2*v z/a := by
  have hvz := hbounded z h.timeLower.le
  have hvy := (hbounded (y,z.2) h.timeLower.le).1
  have hcomp := h.spatialMax y
  have hheight := h.equality
  unfold contactHeight at hcomp hheight
  simp at hcomp
  have hz : 0≤b-z.2 := sub_nonneg.mpr h.timeUpper
  have hv := div_le_div_of_nonneg_right hvz.2 ha.le
  refine ⟨hz,?_,?_⟩
  · nlinarith [sq_nonneg ‖z.1-y‖]
  · have hp := div_pos hvy ha
    rw [show 2*v z/a=2*(v z/a) by ring]
    linarith

/-- Actual spatial derivative, as a genuine Riesz gradient. The
condition is differentiability of the given smooth graph at the
selected contact, not an assumed extremal identity. -/
def spatialGradient {n : ℕ} (v : OrdinaryST n→ℝ) (z : OrdinaryST n) : Spatial n :=
  gradient (fun x=>v (x,z.2)) z.1

def contactMap {n : ℕ} (v : OrdinaryST n→ℝ) (a : ℝ) (z : OrdinaryST n) : OrdinaryST n :=
  (z.1-a⁻¹ • spatialGradient v z,
    z.2+v z/a-‖spatialGradient v z‖^2/(2*a^2))

theorem firstContact_gradient {n : ℕ} {v : OrdinaryST n→ℝ}
    {a t0 b : ℝ} (ha : 0<a) {y : Spatial n} {z : OrdinaryST n}
    (h : FirstContact v a t0 y b z)
    (hv : DifferentiableAt ℝ (fun x=>v (x,z.2)) z.1) :
    spatialGradient v z=a • (z.1-y) := by
  let g : Spatial n→ℝ := fun x=>contactHeight v a y (x,z.2)
  have hmax : IsLocalMax g z.1 := Eventually.of_forall
    (fun x=>by unfold g; rw [h.equality];exact h.spatialMax x)
  have hV : HasFDerivAt (fun x=>v (x,z.2))
      (innerSL ℝ (spatialGradient v z)) z.1 := by
    have hg := hv.hasGradientAt
    exact hg.hasFDerivAt
  have hnorm : HasFDerivAt (fun x : Spatial n=>‖x-y‖^2)
      (2 • innerSL ℝ (z.1-y)) z.1 := by
    simpa using ((hasFDerivAt_id z.1).sub_const y).norm_sq
  have hgrad : HasFDerivAt g
      (a⁻¹ • innerSL ℝ (spatialGradient v z)-innerSL ℝ (z.1-y)) z.1 := by
    have hh := ((hV.const_mul a⁻¹).const_add z.2).sub (hnorm.const_mul (2:ℝ)⁻¹)
    convert hh using 1
    · ext x;unfold g contactHeight; simp only [Pi.sub_apply];ring
    · ext w
      simp
  have hz := hmax.hasFDerivAt_eq_zero hgrad
  have hz' : innerSL ℝ (spatialGradient v z-a • (z.1-y))=0 := by
    ext w
    have hzw := congrArg (fun L : Spatial n→L[ℝ] ℝ=>L w) hz
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.zero_apply,smul_eq_mul] at hzw
    simp
    simp only [innerSL_apply_apply] at hzw
    field_simp [ha.ne'] at hzw
    simp only [inner_sub_left,real_inner_smul_left] at hzw
    linarith
  have hn := congrArg norm hz'
  rw [innerSL_apply_norm,norm_zero] at hn
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

theorem firstContact_map_eq {n : ℕ} {v : OrdinaryST n→ℝ}
    {a t0 b : ℝ} (ha : 0<a) {y : Spatial n} {z : OrdinaryST n}
    (h : FirstContact v a t0 y b z)
    (hv : DifferentiableAt ℝ (fun x=>v (x,z.2)) z.1) :
    contactMap v a z=(y,b) := by
  have hg := firstContact_gradient ha h hv
  unfold contactMap
  rw [hg]
  apply Prod.ext
  · rw [smul_smul,inv_mul_cancel₀ ha.ne',one_smul]
    abel
  · simp only [norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    have he : (a*‖z.1-y‖)^2/(2*a^2)=‖z.1-y‖^2/2 := by
      field_simp [ha.ne']
    rw [he]
    exact h.equality

end Caloric.Actual
