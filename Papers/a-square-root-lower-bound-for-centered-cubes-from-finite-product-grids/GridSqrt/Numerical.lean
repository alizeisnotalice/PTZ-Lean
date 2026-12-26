import GridSqrt.Scalar
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Exact antiderivative and rational lower constants in the public paper.
Draft, not yet kernel replayed. All decimal bounds below are rationals. -/
noncomputable section
namespace GridSqrt
open Real Set MeasureTheory Filter
open scoped Topology

def primitive (p : ℝ) : ℝ :=
  (2-ell)*arcsin (√p)+ell*√(p*(1-p))

theorem primitive_deriv {p : ℝ} (hp : 0<p) (hp1 : p<1) :
    HasDerivAt primitive (integrand p) p := by
  have hs : 0<√p := Real.sqrt_pos.mpr hp
  have hs1 : √p<1 := (Real.sqrt_lt (by positivity : (0:ℝ)≤p) (by norm_num)).mpr (by simpa using hp1)
  have hs2 := Real.sq_sqrt hp.le
  have ht : 0<1-p := by linarith
  have hpt : 0<p*(1-p) := mul_pos hp ht
  have hA := (Real.hasDerivAt_arcsin (x:=√p) (by linarith : √p≠ -1) hs1.ne).comp p
    (Real.hasDerivAt_sqrt hp.ne')
  have hB := ((hasDerivAt_id p).mul ((hasDerivAt_const p (1:ℝ)).sub
    (hasDerivAt_id p))).sqrt hpt.ne'
  have h := (hA.const_mul (2-ell)).add (hB.const_mul ell)
  convert h using 1
  · ext x
    rfl
  · change integrand p=(2-ell)*(1/√(1-(√p)^2)*(1/(2*√p)))+
      ell*((1*(1-p)+p*(0-1))/(2*√(p*(1-p))))
    rw [hs2]
    unfold integrand
    rw [Real.sqrt_mul hp.le]
    field_simp [hs.ne',(Real.sqrt_pos.mpr ht).ne'] <;> ring

theorem integrand_integrable {q : ℝ} (hq : 0≤q) (hq1 : q<1) :
    IntervalIntegrable integrand volume 0 q := by
  have h₀ : IntervalIntegrable (fun p:ℝ => p^(-1/2:ℝ)) volume 0 q :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h₁ : ContinuousOn (fun p:ℝ => (1-ell*p)/√(1-p)) (Set.uIcc 0 q) := by
    apply ContinuousOn.div
    · exact ((continuous_const : Continuous (fun _ : ℝ=>(1:ℝ))).sub
        ((continuous_const : Continuous (fun _ : ℝ=>ell)).mul continuous_id)).continuousOn
    · fun_prop
    · intro p hp
      rw [uIcc_of_le hq] at hp
      exact (Real.sqrt_pos.mpr (by linarith [hp.2])).ne'
  have hh := h₀.mul_continuousOn h₁
  have hmeas : Measurable integrand := by unfold integrand; fun_prop
  apply hh.mono_fun hmeas.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_uIoc] with p hp
  have hp' : p∈Ioc (0:ℝ) q := by simpa [uIoc_of_le hq] using hp
  have he : integrand p=p^(-1/2:ℝ)*((1-ell*p)/√(1-p)) := by
    unfold integrand
    rw [show (-1/2:ℝ)= -(1/2) by ring, Real.rpow_neg hp'.1.le,
      ←Real.sqrt_eq_rpow,Real.sqrt_mul hp'.1.le]
    ring
  rw [he]

theorem L_closed {q : ℝ} (hq : 0≤q) (hq1 : q<1) :
    L q = ((1-ell/2)*arcsin (√q)+(ell/2)*√(q*(1-q)))/√(2*π) := by
  have hc : ContinuousOn primitive (Icc 0 q) := by unfold primitive; fun_prop
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hq hc
    (fun p hp => primitive_deriv hp.1 (hp.2.trans hq1)) (integrand_integrable hq hq1)
  unfold L
  rw [hi]
  have h0 : primitive 0=0 := by simp [primitive]
  rw [h0,sub_zero]
  unfold primitive
  have hs : 0<√(2*π) := Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos)
  field_simp [hs.ne'] <;> ring

theorem L_mono {q r : ℝ} (hq : 0≤q) (hqr : q≤r) (hr : r<1) :
    L q≤L r := by
  have hp : MonotoneOn primitive (Icc 0 r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · unfold primitive; fun_prop
    · intro p hp
      rw [interior_Icc] at hp
      exact (primitive_deriv hp.1 (hp.2.trans hr)).differentiableAt.differentiableWithinAt
    · intro p hp
      rw [interior_Icc] at hp
      rw [(primitive_deriv hp.1 (hp.2.trans hr)).deriv]
      have hp1 := hp.2.trans hr
      unfold integrand
      apply div_nonneg
      · nlinarith [mul_le_of_le_one_left hp.1.le ell_lt_one.le]
      · positivity
  have hh := hp (show q∈Icc 0 r from ⟨hq,hqr⟩) ⟨hq.trans hqr,le_rfl⟩ hqr
  -- Reuse the exact fundamental theorem rather than comparing singular integrals.
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hq
    (show ContinuousOn primitive (Icc 0 q) from by unfold primitive;fun_prop)
    (fun p hp => primitive_deriv hp.1 (hp.2.trans (hqr.trans_lt hr))) (integrand_integrable hq (hqr.trans_lt hr))
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (hq.trans hqr)
    (show ContinuousOn primitive (Icc 0 r) from by unfold primitive;fun_prop)
    (fun p hp => primitive_deriv hp.1 (hp.2.trans hr)) (integrand_integrable (hq.trans hqr) hr)
  unfold L
  rw [h1,h2]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right hh _) (by positivity)

def arcPoly (x : ℝ) : ℝ := x+x^3/6+3*x^5/40+5*x^7/112
def arcPoly' (x : ℝ) : ℝ := 1+x^2/2+3*x^4/8+5*x^6/16

theorem arcPoly_deriv (x : ℝ) : HasDerivAt arcPoly (arcPoly' x) x := by
  have h := (((hasDerivAt_id x).add (((hasDerivAt_id x).pow 3).div_const 6)).add
    ((((hasDerivAt_id x).pow 5).const_mul 3).div_const 40)).add
    ((((hasDerivAt_id x).pow 7).const_mul 5).div_const 112)
  convert h using 1
  · funext t
    change arcPoly t=t+t^3/6+3*t^5/40+5*t^7/112
    rfl
  · simp [arcPoly'] <;> ring

theorem arcPoly'_le {x : ℝ} (hx : 0≤x) (hx1 : x<1) :
    arcPoly' x ≤ 1/√(1-x^2) := by
  have hpos : 0<1-x^2 := by nlinarith [mul_pos (sub_pos.mpr hx1) (show 0<1+x by linarith)]
  have hsq := Real.sq_sqrt hpos.le
  have hs : 0<√(1-x^2) := Real.sqrt_pos.mpr hpos
  have hp : 0≤arcPoly' x := by unfold arcPoly'; positivity
  have hpoly : (arcPoly' x)^2*(1-x^2)≤1 := by
    unfold arcPoly'
    have he : (1+x^2/2+3*x^4/8+5*x^6/16)^2*(1-x^2)=
      1-35/64*x^8-7/32*x^10-35/256*x^12-25/256*x^14 := by ring
    rw [he]
    have h₈ : 0≤x^8 := by positivity
    have h₁₀ : 0≤x^10 := by positivity
    have h₁₂ : 0≤x^12 := by positivity
    have h₁₄ : 0≤x^14 := by positivity
    linarith
  apply (le_div_iff₀ hs).mpr
  have hq : (arcPoly' x*√(1-x^2))^2≤1 := by rw [mul_pow,hsq];exact hpoly
  nlinarith only [hq,mul_nonneg hp hs.le]

theorem arcPoly_le_arcsin {x : ℝ} (hx : 0≤x) (hx1 : x<1) :
    arcPoly x≤arcsin x := by
  let g := fun t : ℝ => arcsin t-arcPoly t
  have hm : MonotoneOn g (Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · unfold g arcPoly; fun_prop
    · intro t ht
      rw [interior_Icc] at ht
      exact ((Real.hasDerivAt_arcsin (by linarith [ht.1] : t≠ -1)
        (by linarith [ht.2] : t≠1)).sub (arcPoly_deriv t)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [show deriv g t=1/√(1-t^2)-arcPoly' t from
        ((Real.hasDerivAt_arcsin (by linarith [ht.1] : t≠ -1)
          (by linarith [ht.2] : t≠1)).sub (arcPoly_deriv t)).deriv]
      exact sub_nonneg.mpr (arcPoly'_le ht.1.le (ht.2.trans hx1))
  have hh := hm (show (0:ℝ)∈Icc 0 x from ⟨le_rfl,hx⟩)
    ⟨hx,le_rfl⟩ hx
  change arcsin 0-arcPoly 0≤arcsin x-arcPoly x at hh
  simp [arcPoly] at hh ⊢
  linarith

/-- Stable half-angle identity used only to avoid slow Taylor
convergence when q is near 1/2. -/
theorem arcsin_sqrt_half {q : ℝ} (hq : 0≤q) (hq1 : q≤1) :
    arcsin (√q)=π/4+(arcsin (2*q-1))/2 := by
  let θ := arcsin (√q)
  have hsq0 := Real.sqrt_nonneg q
  have hsq1 : √q≤1 := Real.sqrt_le_iff.mpr ⟨by norm_num,by simpa using hq1⟩
  have hs0 : 0≤θ := by
    unfold θ
    exact Real.arcsin_nonneg.mpr hsq0
  have hs1 : θ≤π/2 := Real.arcsin_le_pi_div_two _
  have hrange : -(π/2)≤2*θ-π/2 ∧ 2*θ-π/2≤π/2 := ⟨by linarith,by linarith⟩
  have hs : Real.sin θ=√q := Real.sin_arcsin (by linarith) hsq1
  have he : Real.sin (2*θ-π/2)=2*q-1 := by
    rw [Real.sin_sub_pi_div_two,Real.cos_two_mul_eq_one_sub,hs,Real.sq_sqrt hq]
    ring
  have harc := Real.arcsin_sin hrange.1 hrange.2
  rw [he] at harc
  unfold θ at harc
  linarith

theorem sqrt_two_pi_upper : √(2*π)<(2.50662828:ℝ) := by
  apply (Real.sqrt_lt (by positivity) (by norm_num)).mpr
  linarith [Real.pi_lt_d20]

/-- A general exact lower receiver for L given certified rational lower
angle and radial square-root bounds. -/
theorem L_lower_from_rationals {q A B c : ℝ} (hq : 0≤q) (hq1 : q<1)
    (hA0 : 0≤A) (hB0 : 0≤B) (hc : 0<c)
    (hA : A≤arcsin (√q)) (hB : B≤√(q*(1-q)))
    (hcert : c*2.50662828 < (1-0.69314719/2)*A+(0.69314718/2)*B) :
    c<L q := by
  rw [L_closed hq hq1]
  apply (lt_div_iff₀ (Real.sqrt_pos.mpr (by positivity))).mpr
  have h₁ := mul_lt_mul_of_pos_left sqrt_two_pi_upper hc
  refine (h₁.trans hcert).trans_le ?_
  have hC : 0≤1-ell/2 := by linarith [ell_lt_one]
  have hD : 0≤ell/2 := by linarith [ell_pos]
  exact add_le_add
    (mul_le_mul (by linarith [ell_bounds.2]) hA hA0 hC)
    (mul_le_mul (by linarith [ell_bounds.1]) hB hB0 hD)

theorem L_q1_gt : (0.09515:ℝ)<L 0.05730495 := by
  let q : ℝ := 0.05730495
  let A : ℝ := arcPoly 0.23938452
  let B : ℝ := 0.23242438
  have hx : (0.23938452:ℝ)≤√q := (Real.le_sqrt (by norm_num) (by norm_num [q])).mpr (by norm_num [q])
  have hb : B≤√(q*(1-q)) := (Real.le_sqrt (by norm_num [B]) (by norm_num [q])).mpr (by norm_num [B,q])
  have ha : A≤arcsin (√q) := (arcPoly_le_arcsin (by norm_num) (by norm_num)).trans (Real.arcsin_le_arcsin hx)
  exact L_lower_from_rationals (by norm_num [q]) (by norm_num [q])
    (by norm_num [A,arcPoly]) (by norm_num [B]) (by norm_num) ha hb
    (by norm_num [A,B,arcPoly])

theorem L_q2_gt : (0.28838:ℝ)<L 0.55730495 := by
  let q : ℝ := 0.55730495
  let A : ℝ := 3.14159265/4 + arcPoly 0.11460990 / 2
  let B : ℝ := 0.49670528
  have hb : B≤√(q*(1-q)) := (Real.le_sqrt (by norm_num [B]) (by norm_num [q])).mpr (by norm_num [B,q])
  have ha : A≤arcsin (√q) := by
    rw [arcsin_sqrt_half (by norm_num [q]) (by norm_num [q]),
      show 2*q-1=0.11460990 by norm_num [q]]
    unfold A
    linarith [Real.pi_gt_d20, arcPoly_le_arcsin (x:=0.11460990) (by norm_num) (by norm_num)]
  exact L_lower_from_rationals (by norm_num [q]) (by norm_num [q])
    (by norm_num [A,arcPoly]) (by norm_num [B]) (by norm_num) ha hb
    (by norm_num [A,B,arcPoly])

theorem L_P4_gt : (0.09515:ℝ)<L (P 4) :=
  L_q1_gt.trans_le (L_mono (by norm_num) P4_gt_rational.le (P_lt_one (by norm_num)))

theorem L_limitP_gt : (0.28838:ℝ)<L limitP :=
  L_q2_gt.trans_le (L_mono (by norm_num) limitP_gt_rational.le limitP_lt_one)

end GridSqrt
