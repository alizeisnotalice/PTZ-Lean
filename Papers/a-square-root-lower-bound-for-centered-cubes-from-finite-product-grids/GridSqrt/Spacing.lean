import GridSqrt.Scalar
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Exact mixed law and spacing identity (2.1) of public paper.
Draft proof source to be compiled when serial compiler is available. -/
noncomputable section
namespace GridSqrt
open Real MeasureTheory Set
open scoped ENNReal

theorem spacing_mass {m : ℕ} (hm : 4≤m) :
    spacingLaw m Set.univ=1 := by
  have ha : 0<a m := by linarith [a_ge hm]
  have hell := ell_pos
  have hp : 0<P m := P_pos hm
  unfold spacingLaw
  rw [FunLike.coe_add,Pi.add_apply]
  simp only [Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),
    Measure.restrict_apply MeasurableSet.univ,univ_inter,smul_eq_mul,mul_one,
    Real.volume_Ioo,sub_zero]
  rw [←ENNReal.ofReal_mul (by positivity : 0≤1/(2*a m)),←ENNReal.ofReal_add
    (by positivity : 0≤1/(2*a m*ell)) (by positivity : 0≤1/(2*a m)*P m)]
  have he : 1/(2*a m*ell)+(1/(2*a m))*P m=1 := by
    unfold P
    field_simp [ha.ne',ell_pos.ne']
    ring
  rw [he,ENNReal.ofReal_one]

theorem spacing_probability {m : ℕ} (hm : 4≤m) :
    IsProbabilityMeasure (spacingLaw m) :=
  ⟨spacing_mass hm⟩

theorem noise_mass {b : ℝ} (hb : 0<b) :
    noiseLaw b Set.univ=1 := by
  unfold noiseLaw
  rw [Measure.smul_apply,Measure.restrict_apply MeasurableSet.univ,univ_inter,
    Real.volume_Icc]
  rw [show b/2-(-b/2)=b by ring,smul_eq_mul,
    ←ENNReal.ofReal_mul (inv_nonneg.mpr hb.le),inv_mul_cancel₀ hb.ne',ENNReal.ofReal_one]

theorem site_mass {m : ℕ} (hm : 0<m) :
    siteLaw m Set.univ=1 := by
  classical
  have hmr : (0:ℝ)<m := by exact_mod_cast hm
  unfold siteLaw
  rw [FunLike.coe_sum,Finset.sum_apply]
  simp only [Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul,mul_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity : (0:ℝ)≤m),
    mul_inv_cancel₀ hmr.ne',ENNReal.ofReal_one]

def overlapTerm (p s : ℝ) : ℝ := max (1-(2:ℝ)^(s-p)) 0

theorem overlapTerm_cont (p : ℝ) : Continuous (overlapTerm p) := by
  unfold overlapTerm
  have hc : Continuous (fun s:ℝ => (2:ℝ)^(s-p)) := by
    simp_rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    fun_prop
  fun_prop

theorem overlapTerm_below {p s : ℝ} (hs : s≤p) :
    overlapTerm p s=1-Real.exp (ell*(s-p)) := by
  have h : (2:ℝ)^(s-p)≤1 := by
    rw [←Real.rpow_zero (2:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (sub_nonpos.mpr hs)
  unfold overlapTerm ell
  rw [max_eq_left (sub_nonneg.mpr h),Real.rpow_def_of_pos (by norm_num)]

theorem overlapTerm_above {p s : ℝ} (hs : p≤s) : overlapTerm p s=0 := by
  have h : (1:ℝ)≤(2:ℝ)^(s-p) := by
    rw [←Real.rpow_zero (2:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (sub_nonneg.mpr hs)
  exact max_eq_right (sub_nonpos.mpr h)

theorem overlapTerm_restrict {p q : ℝ} (hp : 0≤p) (hpq : p≤q) :
    (∫ s in Ioo 0 q, overlapTerm p s ∂volume) =
      ∫ s in (0:ℝ)..p, (1-Real.exp (ell*(s-p))) := by
  have he : Set.EqOn (overlapTerm p)
      ((Ioo 0 p).indicator (fun s:ℝ => 1-Real.exp (ell*(s-p)))) (Ioo 0 q) := by
    intro s hs
    by_cases hsp : s<p
    · rw [overlapTerm_below hsp.le,Set.indicator_of_mem (show s∈Ioo 0 p from ⟨hs.1,hsp⟩)]
    · rw [overlapTerm_above (le_of_not_gt hsp),Set.indicator_of_notMem (show s∉Ioo 0 p from fun h=>hsp h.2)]
  rw [setIntegral_congr_fun measurableSet_Ioo he,
    setIntegral_indicator measurableSet_Ioo,
    inter_eq_right.mpr (Ioo_subset_Ioo_right hpq)]
  rw [intervalIntegral.integral_of_le hp,integral_Ioc_eq_integral_Ioo]

theorem overlapTerm_segment {p : ℝ} (hp : 0≤p) :
    (∫ s in (0:ℝ)..p, (1-Real.exp (ell*(s-p)))) =
      p-(1-Real.exp (-ell*p))/ell := by
  let g : ℝ→ℝ := fun s=>s-Real.exp (ell*(s-p))/ell
  have hg (s : ℝ) : HasDerivAt g (1-Real.exp (ell*(s-p))) s := by
    have h := (hasDerivAt_id s).sub
      (((((hasDerivAt_id s).sub_const p).const_mul ell).exp).div_const ell)
    convert h using 1
    · ext x
      rfl
    · dsimp only [id_eq]
      field_simp [ell_pos.ne']
  have hc : ContinuousOn g (Icc 0 p) := fun s _=>(hg s).continuousAt.continuousWithinAt
  have hi : IntervalIntegrable (fun s:ℝ=>1-Real.exp (ell*(s-p))) volume 0 p := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hp hc (fun s _=>hg s) hi]
  unfold g
  rw [sub_self,mul_zero,Real.exp_zero,show ell*(0-p)= -ell*p by ring]
  simp only [zero_sub]
  ring

/-- Literal equation (2.1), against the actual mixed spacing probability. -/
theorem spacing_identity {m : ℕ} (hm : 4≤m) {p : ℝ}
    (hp : 0≤p) (hpP : p≤P m) :
    2*a m*(∫ s, overlapTerm p s ∂spacingLaw m)=p := by
  have ha : 0<a m := by linarith [a_ge hm]
  have hell := ell_pos
  have hμ : Integrable (overlapTerm p) (Measure.dirac (0:ℝ)) :=
    integrable_dirac (by finiteness)
  have hν : Integrable (overlapTerm p) (volume.restrict (Ioo 0 (P m))) :=
    ((overlapTerm_cont p).continuousOn (s:=Icc 0 (P m))).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  unfold spacingLaw
  rw [integral_add_measure (hμ.smul_measure ENNReal.ofReal_ne_top)
    (hν.smul_measure ENNReal.ofReal_ne_top)]
  simp only [integral_smul_measure,integral_dirac,smul_eq_mul,
    ENNReal.toReal_ofReal (by positivity : 0≤1/(2*a m*ell)),
    ENNReal.toReal_ofReal (by positivity : 0≤1/(2*a m))]
  rw [overlapTerm_below hp,overlapTerm_restrict hp hpP,overlapTerm_segment hp,
    zero_sub,show ell*(-p)= -ell*p by ring]
  field_simp [ha.ne',ell_pos.ne']
  ring

end GridSqrt
