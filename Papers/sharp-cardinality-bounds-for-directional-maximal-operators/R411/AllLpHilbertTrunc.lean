import R411.ActualInterpolation
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

lemma lineFiber_slab_bound_nonnegative {n : ℕ} (v : DVec n) (hv : v≠0) (R : ℝ)
    (g : DVec n→ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x in lineSlab v R, ∫⁻ t : ℝ,g (x-t•v)) ≤
    ENNReal.ofReal (2*R/‖v‖^2)*(∫⁻ y,g y) := by
  classical
  let S := lineSlab v R
  have hS : MeasurableSet S := lineSlab_measurable v R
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

/-- True nonzero-direction Fubini for an arbitrary finite nonnegative
input moment, not just L². -/
theorem lineFiber_mass_finite_ae {n : ℕ} (v : DVec n) (hv : v≠0)
    (g : DVec n→ℝ≥0∞) (hg : Measurable g) (hG : (∫⁻ y,g y)<⊤) :
    ∀ᵐ x : DVec n ∂volume,(∫⁻ t : ℝ,g (x-t•v))<⊤ := by
  let F : DVec n→ℝ≥0∞ := fun x=>∫⁻ t : ℝ,g (x-t•v)
  have hF : Measurable F := (hg.comp (by fun_prop : Measurable (fun z : DVec n×ℝ=>z.1-z.2•v))).lintegral_prod_right'
  have hR (j : ℕ) : ∀ᵐ x ∂volume, x∈lineSlab v (j:ℝ) → F x<⊤ := by
    apply (ae_restrict_iff' (lineSlab_measurable v _)).mp
    apply ae_lt_top hF
    exact ((lineFiber_slab_bound_nonnegative v hv (j:ℝ) g hg).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG)).ne
  filter_upwards [ae_all_iff.mpr hR] with x hx
  obtain ⟨j,hj⟩ := exists_nat_ge (|inner ℝ x v|)
  exact hx j hj

lemma lineFiber_integrable_ae {n : ℕ} (v : DVec n) (hv : v≠0) {f : DInput n}
    (hf : Measurable f) (hL : actualInputLp 1 f<⊤) :
    ∀ᵐ x : DVec n ∂volume, Integrable (fun t : ℝ=>f (x-t•v)) := by
  unfold actualInputLp actualOutputLp at hL
  norm_num at hL
  filter_upwards [lineFiber_mass_finite_ae v hv (fun y=>‖f y‖ₑ) hf.enorm hL] with x hx
  exact ⟨(hf.comp (by fun_prop)).aestronglyMeasurable,hx⟩

lemma sharpTailKernel_uniform_bound (r : ℝ) (hr : 0<r) (t : ℝ) :
    ‖sharpTailKernel r t‖≤(Real.pi*r)⁻¹ := by
  by_cases h : t∈symmetricTail r
  · rw [sharpTailKernel,indicator_of_mem h,norm_mul,norm_inv,norm_inv,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos Real.pi_pos,show (Real.pi*r)⁻¹=Real.pi⁻¹*r⁻¹ by field_simp]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact inv_anti₀ hr h.le
  · rw [sharpTailKernel,indicator_of_notMem h,norm_zero]
    positivity

/-- At a true line fiber every positive real sharp tail is Bochner
integrable, so totalized integrals cannot mask a divergent integral. -/
def ActualAllTails {n : ℕ} (v : DVec n) (f : DInput n) (x : DVec n) : Prop :=
  ∀ r : ℝ,0<r→Integrable (fun t : ℝ=>sharpTailKernel r t*f (x-t•v))

lemma actualAllTails_of_L1_fiber {n : ℕ} (v : DVec n) {f : DInput n} (x : DVec n)
    (h : Integrable (fun t : ℝ=>f (x-t•v))) : ActualAllTails v f x := by
  intro r hr
  exact h.bdd_mul (sharpTailKernel_measurable r).aestronglyMeasurable ⟨_,sharpTailKernel_uniform_bound r hr⟩

lemma actualAllTails_of_L2_fiber {n : ℕ} (v : DVec n) {f : DInput n} (x : DVec n)
    (h : MemLp (fun t : ℝ=>f (x-t•v)) 2 volume) : ActualAllTails v f x := by
  intro r hr
  exact (sharpTailKernel_memLp r hr).integrable_mul h

lemma actualAllTails_add {n : ℕ} (v : DVec n) {f g : DInput n} (x : DVec n)
    (hF : ActualAllTails v f x) (hG : ActualAllTails v g x) : ActualAllTails v (f+g) x := by
  intro r hr
  simpa only [Pi.add_apply,mul_add] using (hF r hr).add (hG r hr)

theorem actualAllTails_ae_all_p {n : ℕ} (v : DVec n) (hv : v≠0) {f : DInput n}
    (hf : Measurable f) {p : ℝ} (hp : 1≤p) (hp2 : p≤2) (hL : actualInputLp p f<⊤) :
    ∀ᵐ x : DVec n ∂volume,ActualAllTails v f x := by
  rcases hp.eq_or_lt with rfl|hp
  · filter_upwards [lineFiber_integrable_ae v hv hf hL] with x hx
    exact actualAllTails_of_L1_fiber v x hx
  rcases hp2.eq_or_lt with rfl|hp2
  · have hL' : MemLp f 2 volume := ⟨hf.aestronglyMeasurable,by rwa [← actualInputLp_two_eLpNorm]⟩
    filter_upwards [lineFiber_memLp_ae v hv hf hL'] with x hx
    exact actualAllTails_of_L2_fiber v x hx
  let u := actualSplitHigh f 1
  let w := actualSplitLow f 1
  have hu : actualInputLp 1 u<⊤ := actualSplitHigh_L1_finite f hp zero_lt_one hL
  have hw : actualInputLp 2 w<⊤ := actualSplitLow_L2_finite f (by linarith) hp2 zero_lt_one hL
  have hmw : Measurable w := actualSplitLow_measurable hf _
  have hw' : MemLp w 2 volume := ⟨hmw.aestronglyMeasurable,by rwa [← actualInputLp_two_eLpNorm]⟩
  filter_upwards [lineFiber_integrable_ae v hv (actualSplitHigh_measurable hf 1) hu,
    lineFiber_memLp_ae v hv hmw hw'] with x hx hy
  have H := actualAllTails_add v x (actualAllTails_of_L1_fiber v x hx) (actualAllTails_of_L2_fiber v x hy)
  change ActualAllTails v (actualSplitHigh f 1+actualSplitLow f 1) x at H
  rw [actualSplit_add] at H
  exact H

/-- Actual all-real-radius sharp tail is continuous at every positive r
under the weaker all-tail integrability, including all 1<=p<=2. -/
lemma actualHilbertTrunc_continuous_radius_all_tails {n : ℕ} (v : DVec n)
    {f : DInput n} (hf : Measurable f) (x : DVec n) (hx : ActualAllTails v f x)
    (r : ℝ) (hr : 0<r) : ContinuousAt (fun R=>actualHilbertTrunc v R f x) r := by
  simp_rw [actualHilbertTrunc_eq_conv,actualLineConv]
  apply tendsto_integral_filter_of_dominated_convergence (fun t=>‖sharpTailKernel (r/2) t*f (x-t•v)‖)
  · filter_upwards with R
    exact ((sharpTailKernel_measurable R).mul (hf.comp (by fun_prop))).aestronglyMeasurable
  · filter_upwards [Ioi_mem_nhds (show r/2<r by linarith)] with R hR
    filter_upwards with t
    rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right (sharpTailKernel_norm_antitone _ _ _ hR.le) (norm_nonneg _)
  · exact (hx (r/2) (by positivity)).norm
  · filter_upwards [ae_abs_ne r hr.le] with t ht
    exact (sharpTailKernel_continuous_radius r t ht).mul continuousAt_const

lemma actualHilbertMaxTrunc_eq_ratSup_all_tails {n : ℕ} (v : DVec n)
    {f : DInput n} (hf : Measurable f) (x : DVec n)
    (hx : ActualAllTails v f x) :
    actualHilbertMaxTrunc v f x=
      ⨆ q : {q : ℚ //0<q}, ‖actualHilbertTrunc v (q.val:ℝ) f x‖ₑ := by
  let B := ⨆ q : {q : ℚ //0<q}, ‖actualHilbertTrunc v (q.val:ℝ) f x‖ₑ
  apply le_antisymm
  · apply iSup_le
    intro r
    by_contra! hbad
    have hc := continuous_enorm.continuousAt.comp (actualHilbertTrunc_continuous_radius_all_tails v hf x hx r.val r.property)
    have hU : ∀ᶠ R in nhds (r.val), B<‖actualHilbertTrunc v R f x‖ₑ :=
      hc.eventually (Ioi_mem_nhds hbad)
    have hV := hU.and (Ioi_mem_nhds r.property)
    obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hV
    obtain ⟨q,hq⟩ := (Rat.denseRange_cast (𝕜:=ℝ)).exists_dist_lt r.val hδ
    have hh := hball (show (q:ℝ)∈Metric.ball r.val δ by simpa [Metric.mem_ball,dist_comm] using hq)
    have hq' : 0<q := by exact_mod_cast hh.2
    exact not_lt_of_ge (le_iSup (fun q : {q : ℚ //0<q}=>‖actualHilbertTrunc v (q.val:ℝ) f x‖ₑ) ⟨q,hq'⟩) hh.1
  · apply iSup_le
    intro q
    exact le_iSup (fun r : {r : ℝ //0<r}=>‖actualHilbertTrunc v r.val f x‖ₑ)
      ⟨(q.val:ℝ), by exact_mod_cast q.property⟩


theorem actualHilbertMaxTrunc_aemeasurable_all_p {n : ℕ} (v : DVec n) (hv : v≠0)
    {f : DInput n} (hf : Measurable f) {p : ℝ} (hp : 1≤p) (hp2 : p≤2) (hL : actualInputLp p f<⊤) :
    AEMeasurable (actualHilbertMaxTrunc v f) volume := by
  have HM : Measurable (fun x : DVec n=>⨆ q : {q : ℚ//0<q},‖actualHilbertTrunc v q.val f x‖ₑ) :=
    Measurable.iSup (fun q=>(actualHilbertTrunc_measurable v q.val hf).enorm)
  apply HM.aemeasurable.congr
  filter_upwards [actualAllTails_ae_all_p v hv hf hp hp2 hL] with x hx
  exact (actualHilbertMaxTrunc_eq_ratSup_all_tails v hf x hx).symm

lemma actualHilbertTrunc_add_all_tails {n : ℕ} (v : DVec n) {f g : DInput n} (x : DVec n)
    (hF : ActualAllTails v f x) (hG : ActualAllTails v g x) {r : ℝ} (hr : 0<r) :
    actualHilbertTrunc v r (f+g) x=actualHilbertTrunc v r f x+actualHilbertTrunc v r g x := by
  simp_rw [actualHilbertTrunc_eq_conv,actualLineConv,Pi.add_apply,mul_add]
  exact integral_add (hF r hr) (hG r hr)

lemma actualHilbertTrunc_sub_all_tails {n : ℕ} (v : DVec n) {f g : DInput n} (x : DVec n)
    (hF : ActualAllTails v f x) (hG : ActualAllTails v g x) {r : ℝ} (hr : 0<r) :
    actualHilbertTrunc v r (f-g) x=actualHilbertTrunc v r f x-actualHilbertTrunc v r g x := by
  simp_rw [actualHilbertTrunc_eq_conv,actualLineConv,Pi.sub_apply,mul_sub]
  exact integral_sub (hF r hr) (hG r hr)

lemma actualHilbertMaxTrunc_add_all_tails {n : ℕ} (v : DVec n) {f g : DInput n} (x : DVec n)
    (hF : ActualAllTails v f x) (hG : ActualAllTails v g x) :
    actualHilbertMaxTrunc v (f+g) x≤actualHilbertMaxTrunc v f x+actualHilbertMaxTrunc v g x := by
  apply iSup_le
  intro r
  rw [actualHilbertTrunc_add_all_tails v x hF hG r.property]
  exact (enorm_add_le _ _).trans (add_le_add
    (le_iSup (fun r : {r : ℝ//0<r}=>‖actualHilbertTrunc v r.val f x‖ₑ) r)
    (le_iSup (fun r : {r : ℝ//0<r}=>‖actualHilbertTrunc v r.val g x‖ₑ) r))

theorem actualFiniteHilbertStar_split_ae {n : ℕ} (V : Finset (DVec n)) (hV : ∀ v∈V,v≠0)
    {f : DInput n} (hf : Measurable f) {p b : ℝ} (hp : 1<p) (hp2 : p<2) (hb : 0<b)
    (hL : actualInputLp p f<⊤) :
    actualFiniteMax DirectionalKind.HilbertStar V f≤ᵐ[volume] fun x=>
      actualFiniteMax DirectionalKind.HilbertStar V (actualSplitHigh f b) x+
        actualFiniteMax DirectionalKind.HilbertStar V (actualSplitLow f b) x := by
  let u := actualSplitHigh f b
  let w := actualSplitLow f b
  have hu := actualSplitHigh_L1_finite f hp hb hL
  have hw := actualSplitLow_L2_finite f (by linarith) hp2 hb hL
  filter_upwards [ae_all_iff.mpr (fun v : {v//v∈V}=>actualAllTails_ae_all_p v.val (hV v.val v.property)
    (actualSplitHigh_measurable hf b) (p:=1) le_rfl (by norm_num) hu),
    ae_all_iff.mpr (fun v : {v//v∈V}=>actualAllTails_ae_all_p v.val (hV v.val v.property)
    (actualSplitLow_measurable hf b) (p:=2) (by norm_num) le_rfl hw)] with x hx hy
  apply iSup_le
  intro v
  have H := actualHilbertMaxTrunc_add_all_tails v.val x (hx v) (hy v)
  rw [actualSplit_add] at H
  exact H.trans (add_le_add
    (le_iSup (fun v : {v//v∈V}=>actualHilbertMaxTrunc v.val u x) v)
    (le_iSup (fun v : {v//v∈V}=>actualHilbertMaxTrunc v.val w x) v))

lemma actualFiniteHilbertStar_aemeasurable_all_p {n : ℕ} (V : Finset (DVec n)) (hV : ∀ v∈V,v≠0)
    {f : DInput n} (hf : Measurable f) {p : ℝ} (hp : 1≤p) (hp2 : p≤2) (hL : actualInputLp p f<⊤) :
    AEMeasurable (actualFiniteMax DirectionalKind.HilbertStar V f) volume :=
  AEMeasurable.iSup (fun v=>actualHilbertMaxTrunc_aemeasurable_all_p v.val (hV v.val v.property) hf hp hp2 hL)

lemma lineSlab_time_measure_exact {n : ℕ} (v : DVec n) (hv : v≠0) (R : ℝ) (y : DVec n) :
    (volume:Measure ℝ) {t | y+t•v∈lineSlab v R}=ENNReal.ofReal (2*R/‖v‖^2) := by
  have hQ : 0<‖v‖^2 := by positivity
  have H : {t : ℝ | y+t•v∈lineSlab v R} =
      Icc ((-R-inner ℝ y v)/‖v‖^2) ((R-inner ℝ y v)/‖v‖^2) := by
    ext t
    simp only [mem_setOf_eq,lineSlab,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,abs_le,mem_Icc,
      div_le_iff₀ hQ,le_div_iff₀ hQ]
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  rw [H,Real.volume_Icc]
  congr 1
  ring

lemma lineFiber_slab_mass_exact {n : ℕ} (v : DVec n) (hv : v≠0) (R : ℝ)
    (g : DVec n→ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x in lineSlab v R, ∫⁻ t : ℝ,g (x-t•v)) =
    ENNReal.ofReal (2*R/‖v‖^2)*(∫⁻ y,g y) := by
  classical
  let S := lineSlab v R
  have hS : MeasurableSet S := lineSlab_measurable v R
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
    _ = ∫⁻ y, ENNReal.ofReal (2*R/‖v‖^2)*g y := by
      apply lintegral_congr
      intro y
      let A : Set ℝ := {t | y+t•v∈S}
      have hA : MeasurableSet A := hS.preimage (by fun_prop)
      have HE : (fun t : ℝ=>if y+t•v∈S then g y else 0)=A.indicator (fun _=>g y) := by
        funext t; rfl
      change (∫⁻ t : ℝ, if y+t•v∈S then g y else 0)=ENNReal.ofReal (2*R/‖v‖^2)*g y
      rw [HE,lintegral_indicator hA,lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,mul_comm]
      rw [lineSlab_time_measure_exact v hv R y]
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top


/-- Classical scalar real-line sharp truncated Hilbert transform, with
the exact 1/π normalization. -/
def scalarHilbertStar (f : ℝ→ℂ) (x : ℝ) : ℝ≥0∞ :=
  ⨆ r : {r : ℝ//0<r}, ‖(∫ t : ℝ,sharpTailKernel r.val t*f (x-t))‖ₑ

/-- Explicit named external real-line weak (1,1) theorem. No hidden
multidirectional or dimensional estimate is assumed. -/
def ScalarHilbertWeakOne : Prop :=
  ∃ C : ℝ,0<C ∧ ∀ f : ℝ→ℂ,Measurable f→Integrable f→∀ a : ℝ,0<a→
    ENNReal.ofReal a*volume {x|ENNReal.ofReal a<scalarHilbertStar f x}≤
      ENNReal.ofReal C*∫⁻ x,‖f x‖ₑ

lemma scalarHilbertStar_line_eq {n : ℕ} (v : DVec n) (f : DInput n) (x : DVec n) (s : ℝ) :
    scalarHilbertStar (fun u : ℝ=>f (x+u•v)) s=actualHilbertMaxTrunc v f (x+s•v) := by
  unfold scalarHilbertStar actualHilbertMaxTrunc
  congr 1
  funext r
  rw [actualHilbertTrunc_eq_conv,actualLineConv]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  rw [sub_smul,← add_sub_assoc]

/-- Fubini transfers the scalar maximal-truncation weak endpoint to each
actual arbitrary Euclidean direction. The slab factor cancels exactly,
so there is no dependence on n, |v|, or an omitted radius. -/
theorem actualHilbertStar_weak1_from_scalar (hW : ScalarHilbertWeakOne) :
    ∃ C : ℝ,0<C ∧ ∀ n : ℕ,∀ v : DVec n,v≠0→∀ f : DInput n,Measurable f→actualInputLp 1 f<⊤→
      ∀ a : ℝ,0<a→ENNReal.ofReal a*volume {x|ENNReal.ofReal a<actualHilbertMaxTrunc v f x}≤
        ENNReal.ofReal C*∫⁻ x,‖f x‖ₑ := by
  obtain ⟨C,hC,hScalar⟩ := hW
  refine ⟨C,hC,?_⟩
  intro n v hv f hf hL a ha
  let g (x : DVec n) := ⨆ q : {q : ℚ//0<q},‖actualHilbertTrunc v q.val f x‖ₑ
  have hg : Measurable g := Measurable.iSup (fun q=>(actualHilbertTrunc_measurable v q.val hf).enorm)
  have hle (x : DVec n) : g x≤actualHilbertMaxTrunc v f x := by
    apply iSup_le
    intro q
    exact le_iSup (fun r : {r : ℝ//0<r}=>‖actualHilbertTrunc v r.val f x‖ₑ) ⟨(q.val:ℝ),by exact_mod_cast q.property⟩
  have he : g=ᵐ[volume]actualHilbertMaxTrunc v f := by
    filter_upwards [actualAllTails_ae_all_p v hv hf (p:=1) le_rfl (by norm_num) hL] with x hx
    exact (actualHilbertMaxTrunc_eq_ratSup_all_tails v hf x hx).symm
  let E := {x | ENNReal.ofReal a<g x}
  let G : DVec n→ℝ≥0∞ := E.indicator (fun _=>1)
  have hE : MeasurableSet E := measurableSet_lt measurable_const hg
  have hG : Measurable G := measurable_const.indicator hE
  have hPoint : ∀ᵐ x : DVec n ∂volume,
      ENNReal.ofReal a*(∫⁻ t : ℝ,G (x-t•v))≤ENNReal.ofReal C*(∫⁻ t : ℝ,‖f (x-t•v)‖ₑ) := by
    filter_upwards [lineFiber_integrable_ae v hv hf hL] with x hx
    let F (s : ℝ) := f (x+s•v)
    have hF : Measurable F := hf.comp (by fun_prop)
    have hInt : Integrable F := by
      have H := hx.comp_neg
      simpa [F,neg_smul,sub_eq_add_neg] using H
    have h0 := hScalar F hF hInt a ha
    have h1 : (∫⁻ t : ℝ,G (x-t•v))=∫⁻ t : ℝ,G (x+t•v) := by
      have H := (Measure.measurePreserving_neg (volume:Measure ℝ)).lintegral_comp_emb measurableEmbedding_neg (fun t : ℝ=>G (x+t•v))
      simpa [neg_smul,sub_eq_add_neg] using H
    have h2 : (∫⁻ t : ℝ,‖f (x-t•v)‖ₑ)=∫⁻ t : ℝ,‖F t‖ₑ := by
      have H := (Measure.measurePreserving_neg (volume:Measure ℝ)).lintegral_comp_emb measurableEmbedding_neg (fun t : ℝ=>‖F t‖ₑ)
      simpa [F,neg_smul,sub_eq_add_neg] using H
    rw [h1,h2]
    refine (mul_le_mul_left' (show (∫⁻ t : ℝ,G (x+t•v))≤volume {t|ENNReal.ofReal a<scalarHilbertStar F t} from ?_) _).trans h0
    let A := {t : ℝ|x+t•v∈E}
    have hA : MeasurableSet A := hE.preimage (by fun_prop)
    have HH : (fun t : ℝ=>G (x+t•v))=A.indicator (fun _=>1) := by funext t; rfl
    rw [HH]
    change (∫⁻ t : ℝ,A.indicator (1:ℝ→ℝ≥0∞) t)≤_
    rw [lintegral_indicator_one hA]
    apply measure_mono
    intro t ht
    change ENNReal.ofReal a<g (x+t•v) at ht
    change ENNReal.ofReal a<scalarHilbertStar F t
    rw [show scalarHilbertStar F t=actualHilbertMaxTrunc v f (x+t•v) from scalarHilbertStar_line_eq v f x t]
    exact ht.trans_le (hle _)
  have hI := lintegral_mono_ae (ae_restrict_of_ae (s:=lineSlab v 1) hPoint)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lineFiber_slab_mass_exact v hv 1 G hG,lineFiber_slab_mass_exact v hv 1 _ hf.enorm] at hI
  let c := ENNReal.ofReal (2*1/‖v‖^2)
  have hc : c≠0 := by unfold c; positivity
  have hc' : c≠⊤ := ENNReal.ofReal_ne_top
  have HH : c*(ENNReal.ofReal a*∫⁻ y,G y)≤c*(ENNReal.ofReal C*∫⁻ y,‖f y‖ₑ) := by
    simpa only [c,mul_left_comm] using hI
  have H := (ENNReal.mul_le_mul_left hc hc').mp HH
  unfold G at H
  change ENNReal.ofReal a*(∫⁻ y,E.indicator (1:DVec n→ℝ≥0∞) y)≤_ at H
  rw [lintegral_indicator_one hE] at H
  rw [← measure_congr (show E=ᵐ[volume]{x|ENNReal.ofReal a<actualHilbertMaxTrunc v f x} from by
    filter_upwards [he] with x hx
    change (ENNReal.ofReal a<g x)=(ENNReal.ofReal a<actualHilbertMaxTrunc v f x)
    rw [hx])]
  exact H

theorem paper_hilbertStar_weak_upper_from_scalar (hW : ScalarHilbertWeakOne) :
    ∃ C : ℝ,0<C ∧ ∀ n N : ℕ,∀ V : Finset (DVec n),AdmissibleDirections V N→
      ∀ f : DInput n,Measurable f→actualInputLp 1 f<⊤→
      actualWeakL1 (actualFiniteMax DirectionalKind.HilbertStar V f)≤
        ENNReal.ofReal (C*N)*actualInputLp 1 f := by
  obtain ⟨C,hC,hOne⟩ := actualHilbertStar_weak1_from_scalar hW
  refine ⟨C,hC,?_⟩
  intro n N V hV f hf hL
  unfold actualWeakL1
  apply iSup_le
  intro a
  have H := weak_finite_union_bound
    (fun v : {v//v∈V}=>actualHilbertMaxTrunc v.val f) a.property
    (ENNReal.ofReal C*∫⁻ x,‖f x‖ₑ)
    (fun v=>hOne n v.val (hV.2 v.val v.property) f hf hL a.val a.property)
  refine H.trans ?_
  rw [show Fintype.card {v//v∈V}=V.card by simp,nsmul_eq_mul]
  have hh : (V.card:ℝ≥0∞)≤N := by exact_mod_cast hV.1
  refine (mul_le_mul_right' hh _).trans_eq ?_
  simp [actualInputLp,actualOutputLp,ENNReal.ofReal_mul hC.le]
  ring

/-- The actual PV, when it exists, never exceeds the actual all-real
positive-radius sharp maximal truncation. Totalized undefined PV=0
satisfies the same inequality; existence is proved separately below. -/
lemma actualHilbertPV_le_star {n : ℕ} (v : DVec n) (f : DInput n) (x : DVec n) :
    ‖actualHilbertPV v f x‖ₑ≤actualHilbertMaxTrunc v f x := by
  unfold actualHilbertPV
  split
  · rename_i h
    have H := Classical.choose_spec h
    apply le_of_tendsto (continuous_enorm.continuousAt.tendsto.comp H)
    filter_upwards [self_mem_nhdsWithin (a:=0) (s:=Ioi (0:ℝ))] with r hr
    exact le_iSup (fun r : {r : ℝ//0<r}=>‖actualHilbertTrunc v r.val f x‖ₑ) ⟨r,hr⟩
  · simp

lemma actualFiniteHilbert_le_star {n : ℕ} (V : Finset (DVec n)) (f : DInput n) (x : DVec n) :
    actualFiniteMax DirectionalKind.Hilbert V f x≤actualFiniteMax DirectionalKind.HilbertStar V f x := by
  apply iSup_le
  intro v
  exact (actualHilbertPV_le_star v.val f x).trans (le_iSup (fun v : {v//v∈V}=>actualHilbertMaxTrunc v.val f x) v)

lemma actualOutputLp_mono {n : ℕ} {g h : DVec n→ℝ≥0∞} {p : ℝ} (hp : 0<p)
    (hLe : g≤h) : actualOutputLp p g≤actualOutputLp p h := by
  unfold actualOutputLp
  exact ENNReal.rpow_le_rpow (lintegral_mono (fun x=>ENNReal.rpow_le_rpow (hLe x) hp.le)) (by positivity)

lemma actualWeakL1_mono {n : ℕ} {g h : DVec n→ℝ≥0∞} (hLe : g≤h) :
    actualWeakL1 g≤actualWeakL1 h := by
  apply iSup_mono
  intro a
  exact mul_le_mul_left' (measure_mono (fun x hx=>hx.trans_le (hLe x))) _

/-- The precise original strong upper for all three line operators and
all 1<p<=2, conditional only on global p=2 and the classical scalar
sharp truncation weak endpoint. -/
theorem paper_all_lines_all_p_upper_from_L2_scalar (hL2 : PaperLineL2Upper) (hW : ScalarHilbertWeakOne) :
    ∀ n : ℕ,3≤n→∀ k : DirectionalKind,∀ p : ℝ,1<p→p≤2→∃ C : ℝ,0<C ∧ ∀ N : ℕ,1≤N→
      ∀ V : Finset (DVec n),AdmissibleDirections V N→∀ f : DInput n,Measurable f→actualInputLp p f<⊤→
        actualOutputLp p (actualFiniteMax k V f)≤ENNReal.ofReal (C*(N:ℝ)^(en n p))*actualInputLp p f := by
  intro n hn k p hp hp2
  obtain ⟨Cs,hCs,hStrong⟩ := hL2 n hn
  obtain ⟨Cw,hCw,hWeak⟩ := paper_hilbertStar_weak_upper_from_scalar hW
  cases k
  case positive =>exact paper_positive_all_p_upper_from_L2 hL2 n hn p hp hp2
  all_goals
    rcases hp2.eq_or_lt with rfl|hp2
    · exact ⟨Cs,hCs,by intro N hN V hV f hf hfl; rw [en_two]; exact hStrong N hN V hV f hf hfl _⟩
    let C := (p*(1/(p-1)+1/(2-p)))^(1/p)*(2*Cw)^(2/p-1)*(2*Cs)^(2-2/p)
    have h1 : 0<p-1 := by linarith
    have h2 : 0<2-p := by linarith
    refine ⟨C,by unfold C; positivity,?_⟩
    intro N hN V hV f hf hfl
    have hN' : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
    let T := actualFiniteMax DirectionalKind.HilbertStar V
    have H := actualOperator_interpolation T hp hp2 (A:=Cw*N) (B:=Cs*(N:ℝ)^(an n))
      (by positivity) (by positivity)
      (fun g hg r hr hr' hgl=>actualFiniteHilbertStar_aemeasurable_all_p V hV.2 hg hr hr' hgl)
      (fun g hg hgl=>hWeak n N V hV g hg hgl)
      (fun g hg hgl=>hStrong N hN V hV g hg hgl DirectionalKind.HilbertStar)
      (fun g hg hgl b hb=>actualFiniteHilbertStar_split_ae V hV.2 hg hp hp2 hb hgl)
      f hf hfl
    rw [actualInterpolation_Npower hn hp hp2 hN' hCw hCs] at H
    first | exact H | exact (actualOutputLp_mono (by linarith) (actualFiniteHilbert_le_star V f)).trans H

end
end R411
