import AcuteSets.ProjectionVariance
import Mathlib.Analysis.SpecialFunctions.Integrals

noncomputable section
namespace AcuteSets
open Set MeasureTheory Filter
open scoped ENNReal

/-- An even real integrable density or moment has twice its positive
half-line integral. -/
theorem even_integral_twice {g : ℝ→ℝ} (heven : ∀ x,g (-x)=g x)
    (hi : Integrable g volume) : ∫ x,g x=2*(∫ x in Ioi 0,g x) := by
  have hh := integral_comp_neg_Iic 0 g
  simp_rw [heven,neg_zero] at hh
  have hc := integral_add_compl (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ))) hi
  rw [compl_Ioi,hh] at hc
  linarith

/-- Finite second moment implies absolute first moment, for the actual
nonnegative real density. -/
theorem density_abs_integrable {g : ℝ→ℝ} (hg : ∀ x,0≤g x)
    (hi : Integrable g volume) (hi2 : Integrable (fun x=>x^2*g x) volume) :
    Integrable (fun x=>|x| *g x) volume := by
  apply (hi.add hi2).mono'
  · exact continuous_abs.aestronglyMeasurable.mul hi.aestronglyMeasurable
  apply ae_of_all
  intro x
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg x) (hg x))]
  change |x| *g x≤g x+x^2*g x
  have hx : |x| ≤1+x^2 := by nlinarith [sq_abs x,sq_nonneg (|x|-1)]
  linarith only [mul_le_mul_of_nonneg_right hx (hg x)]

theorem density_linear_integrable {g : ℝ→ℝ} (hg : ∀ x,0≤g x)
    (hi : Integrable g volume) (hi2 : Integrable (fun x=>x^2*g x) volume) :
    Integrable (fun x=>x*g x) volume := by
  apply (density_abs_integrable hg hi hi2).mono'
  · exact continuous_id.aestronglyMeasurable.mul hi.aestronglyMeasurable
  exact ae_of_all _ (fun x=>by rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hg x)])

/-- Compare a decreasing density with the constant density on [0,r].
The sign of the difference changes exactly once inside the interval;
no continuity or strict monotonicity is required. -/
theorem decreasing_uniform_cut {g : ℝ→ℝ} (hmono : AntitoneOn g (Ici 0))
    {r q : ℝ} (hr : 0<r) : ∃ c, 0≤c ∧ c≤r ∧
      (∀ x,0<x → x<c → q≤g x) ∧ (∀ x,c<x → x≤r → g x≤q) := by
  let A : Set ℝ := {x | 0≤x ∧ x≤r ∧ q≤g x} ∪ {0}
  have hne : A.Nonempty := ⟨0,Or.inr (mem_singleton 0)⟩
  have hub : r∈upperBounds A := by
    rintro x (⟨_,hx,_⟩|hx)
    · exact hx
    · rw [mem_singleton_iff.mp hx]; exact hr.le
  have hb : BddAbove A := ⟨r,hub⟩
  let c := sSup A
  have hc0 : 0≤c := le_csSup hb (Or.inr (mem_singleton 0))
  have hcr : c≤r := csSup_le hne hub
  refine ⟨c,hc0,hcr,?_,?_⟩
  · intro x hx hxc
    by_contra! hg
    have hxub : x∈upperBounds A := by
      rintro y (⟨hy0,_,hyq⟩|hy)
      · by_contra! hyx
        exact (not_le_of_gt hg) (hyq.trans (hmono hx.le hy0 hyx.le))
      · rw [mem_singleton_iff.mp hy]; exact hx.le
    exact (not_le_of_gt hxc) (csSup_le hne hxub)
  · intro x hxc hxr
    have hx0 := hc0.trans hxc.le
    by_contra! hg
    exact (not_le_of_gt hxc) (le_csSup hb (Or.inl ⟨hx0,hxr,hg.le⟩))

/-- Integrated quadratic test against the uniform half-density. -/
theorem uniform_quad_integral {r c : ℝ} (hr : 0<r) :
    (∫ x in Ioc 0 r, (1/(2*r))*(x^2-(c+r)*x+c*r)) =
       r^2/6-(c+r)*r/4+c*r/2 := by
  have h2 : IntervalIntegrable (fun x : ℝ=>x^2) volume 0 r := (continuous_id.pow 2).intervalIntegrable _ _
  have h1 : IntervalIntegrable (fun x : ℝ=>(c+r)*x) volume 0 r := (continuous_const.mul continuous_id).intervalIntegrable _ _
  have hc : IntervalIntegrable (fun _ : ℝ=>c*r) volume 0 r := continuous_const.intervalIntegrable _ _
  rw [←intervalIntegral.integral_of_le hr.le,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (h2.sub h1) hc,intervalIntegral.integral_sub h2 h1,
      intervalIntegral.integral_const_mul,integral_pow,integral_id,intervalIntegral.integral_const]
  simp [smul_eq_mul]
  field_simp [hr.ne'] <;> ring

/-- Sharp bound E|Y|≤√3/2 for the true symmetric decreasing
unit-variance density. The proof uses quadratic comparison with the
uniform density, rather than postulating the layer-cake mixture. -/
theorem symmetric_density_abs_bound {g : ℝ→ℝ} (hg : ∀ x,0≤g x)
    (heven : ∀ x,g (-x)=g x) (hmono : AntitoneOn g (Ici 0))
    (hi : Integrable g volume) (hi2 : Integrable (fun x=>x^2*g x) volume)
    (hint : ∫ x,g x=1) (hvar : ∫ x,x^2*g x=1) :
    ∫ x,|x| *g x≤Real.sqrt 3/2 := by
  let r := Real.sqrt 3
  have hr : 0<r := Real.sqrt_pos.mpr (by norm_num)
  have hrs : r^2=3 := Real.sq_sqrt (by norm_num)
  let q := 1/(2*r)
  obtain ⟨c,hc,hcr,hl,hh⟩ := decreasing_uniform_cut hmono (q:=q) hr
  let P := fun x : ℝ=>x^2-(c+r)*x+c*r
  have hP (x : ℝ) : P x=(x-c)*(x-r) := by dsimp [P]; ring
  have hix := density_linear_integrable hg hi hi2
  have hia := density_abs_integrable hg hi hi2
  have h0 := even_integral_twice heven hi
  have h2 := even_integral_twice (g:=fun x=>x^2*g x) (by intro x; change (-x)^2*g (-x)=x^2*g x; rw [heven]; ring) hi2
  have ha := even_integral_twice (g:=fun x=>|x| *g x) (by intro x; change |(-x)| *g (-x)=|x| *g x; rw [abs_neg,heven]) hia
  rw [hint] at h0
  rw [hvar] at h2
  have hax : (∫ x in Ioi 0,|x| *g x)=∫ x in Ioi 0,x*g x := by
    apply integral_congr_ae
    change ∀ᵐ x ∂(volume : Measure ℝ).restrict (Ioi 0), |x| *g x=x*g x
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ (fun x hx=>by rw [abs_of_nonneg hx.le])
  rw [hax] at ha
  have hPi : Integrable (fun x=>P x*g x) volume := by
    have h := (hi2.sub (hix.const_mul (c+r))).add (hi.const_mul (c*r))
    have he : (fun x=>P x*g x)=((fun x=>x^2*g x)-(fun x=>(c+r)*(x*g x)))+(fun x=>c*r*g x) := by
      funext x; simp [P]; ring
    rw [he]; exact h
  have hPint : (∫ x in Ioi 0,P x*g x)=1/2-(c+r)*(∫ x in Ioi 0,x*g x)+c*r/2 := by
    have he : (fun x=>P x*g x) = fun x=>(x^2*g x-(c+r)*(x*g x))+c*r*g x := by
      funext x; dsimp [P]; ring
    have hs : IntegrableOn (fun x=>x^2*g x-(c+r)*(x*g x)) (Ioi 0) volume :=
      hi2.integrableOn.sub (hix.const_mul _).integrableOn
    rw [he,integral_add hs (hi.const_mul _).integrableOn,
      integral_sub hi2.integrableOn (hix.const_mul _).integrableOn,integral_const_mul,integral_const_mul]
    rw [show (∫ x in Ioi 0,x^2*g x)=1/2 by linarith,show (∫ x in Ioi 0,g x)=1/2 by linarith]
    ring
  let K := (Ioc (0:ℝ) r).indicator (fun x=>q*P x)
  have hKi : IntegrableOn K (Ioi 0) volume := by
    unfold K IntegrableOn
    rw [integrable_indicator_iff measurableSet_Ioc]
    change Integrable (fun x=>q*P x) (((volume : Measure ℝ).restrict (Ioi 0)).restrict (Ioc 0 r))
    rw [Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr Ioc_subset_Ioi_self]
    exact ((continuous_const.mul (((continuous_id.pow 2).sub (continuous_const.mul continuous_id)).add continuous_const)).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hle : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Ioi 0), K x≤P x*g x := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    apply ae_of_all
    intro x hx
    by_cases hxr : x≤r
    · have hm : x∈Ioc (0:ℝ) r := ⟨hx,hxr⟩
      change (Ioc (0:ℝ) r).indicator (fun x=>q*P x) x≤P x*g x
      rw [indicator_of_mem hm,mul_comm q]
      rcases lt_trichotomy x c with hxc|he|hcx
      · exact mul_le_mul_of_nonneg_left (hl x hx hxc) (by rw [hP]; exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxc.le) (sub_nonpos.mpr hxr))
      · rw [he,hP,sub_self,zero_mul,zero_mul,zero_mul]
      · exact mul_le_mul_of_nonpos_left (hh x hcx hxr) (by rw [hP]; exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hcx.le) (sub_nonpos.mpr hxr))
    · have hxc := hcr.trans (le_of_lt (lt_of_not_ge hxr))
      change (Ioc (0:ℝ) r).indicator (fun x=>q*P x) x≤P x*g x
      rw [indicator_of_notMem (fun h=>hxr h.2)]
      exact mul_nonneg (by rw [hP]; exact mul_nonneg (sub_nonneg.mpr hxc) (sub_nonneg.mpr (le_of_lt (lt_of_not_ge hxr)))) (hg x)
  have hcmp := integral_mono_ae hKi hPi.integrableOn hle
  have hKint : (∫ x in Ioi 0,K x)=r^2/6-(c+r)*r/4+c*r/2 := by
    unfold K
    rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr Ioc_subset_Ioi_self]
    exact uniform_quad_integral (c:=c) hr
  rw [hKint,hPint,hrs] at hcmp
  have hcrpos : 0<c+r := add_pos_of_nonneg_of_pos hc hr
  have hp : (∫ x in Ioi 0,x*g x)≤r/4 := by
    apply (mul_le_mul_left hcrpos).mp
    linarith
  change (∫ x,|x| *g x)≤r/2
  linarith

end AcuteSets
