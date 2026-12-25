import R411.ConjugatePoissonBridge
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000

def lineSlab {n : ℕ} (v : DVec n) (R : ℝ) : Set (DVec n) :=
  {x | |inner ℝ x v|≤R}

lemma lineSlab_measurable {n : ℕ} (v : DVec n) (R : ℝ) : MeasurableSet (lineSlab v R) :=
  measurableSet_le (by fun_prop) measurable_const

lemma lineSlab_time_measure {n : ℕ} (v : DVec n) (hv : v≠0) (R : ℝ) (y : DVec n) :
    (volume:Measure ℝ) {t | y+t•v∈lineSlab v R}≤ENNReal.ofReal (2*R/‖v‖^2) := by
  have hQ : 0<‖v‖^2 := by positivity
  have H : {t : ℝ | y+t•v∈lineSlab v R} =
      Icc ((-R-inner ℝ y v)/‖v‖^2) ((R-inner ℝ y v)/‖v‖^2) := by
    ext t
    simp only [mem_setOf_eq,lineSlab,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,abs_le,mem_Icc,
      div_le_iff₀ hQ,le_div_iff₀ hQ]
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  rw [H,Real.volume_Icc]
  apply le_of_eq
  congr 1
  ring

lemma lineFiber_slab_bound {n : ℕ} (v : DVec n) (hv : v≠0) (R : ℝ)
    {f : DInput n} (hf : Measurable f) :
    (∫⁻ x in lineSlab v R, ∫⁻ t : ℝ,‖f (x-t•v)‖ₑ^2) ≤
    ENNReal.ofReal (2*R/‖v‖^2)*(∫⁻ y,‖f y‖ₑ^2) := by
  classical
  let g : DVec n→ℝ≥0∞ := fun y=>‖f y‖ₑ^2
  let S := lineSlab v R
  have hS : MeasurableSet S := lineSlab_measurable v R
  have hg : Measurable g := hf.enorm.pow_const 2
  rw [show (∫⁻ x in S,∫⁻ t : ℝ, g (x-t•v)) = ∫⁻ t : ℝ,∫⁻ x in S,g (x-t•v) from
    (lintegral_lintegral_swap (by exact (hg.comp (by fun_prop : Measurable (fun z : DVec n×ℝ=>z.1-z.2•v))).aemeasurable))]
  have ht (t : ℝ) : (∫⁻ x in S,g (x-t•v))=∫⁻ y, (fun x=>S.indicator (fun x=>g (x-t•v)) x) (y+t•v) := by
    rw [← lintegral_indicator hS,lintegral_add_right_eq_self]
  simp_rw [ht]
  have H : (fun t : ℝ=>∫⁻ y,(fun x=>S.indicator (fun x=>g (x-t•v)) x) (y+t•v)) =
      fun t=>∫⁻ y,(fun z : DVec n×ℝ=> if z.1+z.2•v∈S then g z.1 else 0) (y,t) := by
    funext t
    apply lintegral_congr
    intro y
    by_cases h : y+t•v∈S
    · simp [indicator_of_mem h,h]
    · simp [indicator_of_notMem h,h]
  have hm : Measurable (fun z : DVec n×ℝ=> if z.1+z.2•v∈S then g z.1 else 0) :=
    (hg.comp measurable_fst).piecewise (hS.preimage (by fun_prop)) measurable_const
  rw [H,lintegral_lintegral_swap (f:=fun (t : ℝ) (y : DVec n)=>if y+t•v∈S then g y else 0) (hm.comp measurable_swap).aemeasurable]
  calc
    _ ≤ ∫⁻ y, ENNReal.ofReal (2*R/‖v‖^2)*g y := by
      apply lintegral_mono
      intro y
      let A : Set ℝ := {t | y+t•v∈S}
      have hA : MeasurableSet A := hS.preimage (by fun_prop)
      have HE : (fun t : ℝ=>if y+t•v∈S then g y else 0)=A.indicator (fun _=>g y) := by
        funext t; rfl
      change (∫⁻ t : ℝ, if y+t•v∈S then g y else 0)≤ENNReal.ofReal (2*R/‖v‖^2)*g y
      rw [HE,lintegral_indicator hA,lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,mul_comm]
      exact mul_le_mul_right' (lineSlab_time_measure v hv R y) _
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- A true arbitrary real-direction L² slice theorem with the actual global
Lebesgue representative; no unstated disintegration assumption. -/
theorem lineFiber_memLp_ae {n : ℕ} (v : DVec n) (hv : v≠0)
    {f : DInput n} (hf : Measurable f) (hL : MemLp f 2 volume) :
    ∀ᵐ x : DVec n ∂volume, MemLp (fun t : ℝ=> f (x-t•v)) 2 volume := by
  let F : DVec n→ℝ≥0∞ := fun x=>∫⁻ t : ℝ,‖f (x-t•v)‖ₑ^2
  have hF : Measurable F := (hf.enorm.pow_const 2 |>.comp (by fun_prop : Measurable (fun z : DVec n×ℝ=>z.1-z.2•v))).lintegral_prod_right'
  have hR (j : ℕ) : ∀ᵐ x ∂volume, x∈lineSlab v (j:ℝ) → F x<⊤ := by
    apply (ae_restrict_iff' (lineSlab_measurable v _)).mp
    apply ae_lt_top hF
    exact ((lineFiber_slab_bound v hv (j:ℝ) hf).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by rw [← eLpNorm_two_square_eq]; exact ENNReal.pow_lt_top hL.eLpNorm_lt_top))).ne
  filter_upwards [ae_all_iff.mpr hR] with x hx
  obtain ⟨j,hj⟩ := exists_nat_ge (|inner ℝ x v|)
  refine ⟨(hf.comp (by fun_prop)).aestronglyMeasurable,?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
  norm_num [ENNReal.rpow_ofNat]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hx j hj).ne

end
end R411
