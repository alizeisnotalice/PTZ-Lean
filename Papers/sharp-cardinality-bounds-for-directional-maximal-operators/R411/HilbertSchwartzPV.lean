import R411.AbelIntegral
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

def affineLine {n : ℕ} (x v : DVec n) (t : ℝ) := x+t•v

lemma affineLine_temperate {n : ℕ} (x v : DVec n) :
    Function.HasTemperateGrowth (affineLine x v) := by
  let L : ℝ→L[ℝ] DVec n := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hL : ∀ t : ℝ, HasFDerivAt (affineLine x v) L t := by
    intro t
    exact (L.hasFDerivAt (x:=t)).const_add x
  refine Function.HasTemperateGrowth.of_fderiv (C:=1+‖x‖+‖v‖) (k:=1) ?_ (fun t=>(hL t).differentiableAt) ?_
  · rw [show fderiv ℝ (affineLine x v)=fun _=>L from funext (fun t=>(hL t).fderiv)]
    exact Function.HasTemperateGrowth.const _
  · intro t
    rw [pow_one]
    apply (norm_add_le x _).trans
    rw [norm_smul]
    nlinarith [norm_nonneg t,norm_nonneg x,norm_nonneg v,mul_nonneg (norm_nonneg t) (norm_nonneg x)]

lemma affineLine_anti {n : ℕ} (x v : DVec n) (hv : v≠0) :
    AntilipschitzWith (‖v‖₊⁻¹) (affineLine x v) := by
  apply AntilipschitzWith.of_le_mul_dist
  intro s t
  rw [dist_eq_norm,dist_eq_norm]
  rw [show affineLine x v s-affineLine x v t=(s-t)•v by
    unfold affineLine; rw [sub_smul]; abel, norm_smul]
  change ‖s-t‖ ≤ ‖v‖⁻¹*(‖s-t‖*‖v‖)
  rw [← mul_assoc,mul_comm (‖v‖⁻¹) ‖s-t‖,mul_assoc,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv),mul_one]

def lineSchwartz {n : ℕ} (x v : DVec n) (hv : v≠0) (f : 𝓢(DVec n,ℂ)) : 𝓢(ℝ,ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ (affineLine_temperate x v) (affineLine_anti x v hv) f

@[simp] lemma lineSchwartz_apply {n : ℕ} (x v : DVec n) (hv : v≠0) (f : 𝓢(DVec n,ℂ)) (t : ℝ) :
    lineSchwartz x v hv f t=f (x+t•v) := rfl

lemma line_schwartz_integrable {n : ℕ} (x v : DVec n) (hv : v≠0) (f : 𝓢(DVec n,ℂ)) :
    Integrable (fun t : ℝ=>f (x+t•v)) := (lineSchwartz x v hv f).integrable

lemma schwartz_lipschitz {n : ℕ} (f : 𝓢(DVec n,ℂ)) :
    LipschitzWith ⟨SchwartzMap.seminorm ℝ 0 1 f,apply_nonneg _ _⟩ f := by
  apply lipschitzWith_of_nnnorm_fderiv_le f.differentiable
  intro x
  have H := f.le_seminorm ℝ 0 1 x
  simp only [pow_zero,one_mul] at H
  rw [show (1:ℕ)=0+1 by rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at H
  exact H

def oddLineQuotient {n : ℕ} (v : DVec n) (f : DInput n) (x : DVec n) (t : ℝ) : ℂ :=
  (t:ℂ)⁻¹*(f (x-t•v)-f (x+t•v))

lemma oddLineQuotient_measurable {n : ℕ} (v : DVec n) (f : 𝓢(DVec n,ℂ)) (x : DVec n) :
    Measurable (oddLineQuotient v f x) := by
  unfold oddLineQuotient
  exact (Complex.continuous_ofReal.measurable.inv).mul
    ((f.continuous.measurable.comp (by fun_prop)).sub (f.continuous.measurable.comp (by fun_prop)))

lemma oddLineQuotient_bound {n : ℕ} (v : DVec n) (f : 𝓢(DVec n,ℂ)) (x : DVec n) (t : ℝ) (ht : 0<t) :
    ‖oddLineQuotient v f x t‖≤ 2*‖v‖*SchwartzMap.seminorm ℝ 0 1 f := by
  have H := (schwartz_lipschitz f).norm_sub_le (x-t•v) (x+t•v)
  rw [show x-t•v-(x+t•v)=(-2*t)•v by
    calc _ = -(t•v)-t•v := by abel
         _ = ((-t)-t)•v := by rw [sub_smul,neg_smul]
         _ = _ := by congr 1; ring, norm_smul] at H
  simp only [Real.norm_eq_abs,abs_mul,abs_neg,show |(2:ℝ)|=2 by norm_num,abs_of_pos ht] at H
  unfold oddLineQuotient
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  apply (mul_le_mul_of_nonneg_left H (inv_nonneg.mpr ht.le)).trans
  change t⁻¹*(SchwartzMap.seminorm ℝ 0 1 f*(2*t*‖v‖)) ≤ _
  apply le_of_eq
  field_simp [ht.ne']
  ring

lemma lineTail_integrable {n : ℕ} (v : DVec n) (hv : v≠0)
    (f : 𝓢(DVec n,ℂ)) (x : DVec n) {r : ℝ} (hr : 0<r) :
    IntegrableOn (fun t : ℝ=>(t:ℂ)⁻¹*f (x-t•v)) (Ioi r) := by
  have H : Integrable (fun t : ℝ=>f (x-t•v)) := by
    simpa [sub_eq_add_neg,smul_neg] using line_schwartz_integrable x (-v) (neg_ne_zero.mpr hv) f
  apply (H.norm.const_mul r⁻¹).integrableOn.mono'
    (by exact (Complex.continuous_ofReal.measurable.inv.mul (f.continuous.measurable.comp (by fun_prop))).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
  have ht' : r<t := ht
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hr.trans ht')]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hr ht'.le) (norm_nonneg _)

lemma oddLineQuotient_integrable {n : ℕ} (v : DVec n) (hv : v≠0)
    (f : 𝓢(DVec n,ℂ)) (x : DVec n) :
    IntegrableOn (oddLineQuotient v f x) (Ioi 0) := by
  rw [show Ioi (0:ℝ)=Ioc 0 1 ∪ Ioi 1 by ext t; simp,integrableOn_union]
  constructor
  · have H : Integrable (fun _ : ℝ=>2*‖v‖*SchwartzMap.seminorm ℝ 0 1 f)
      (volume.restrict (Ioc 0 1)) := integrable_const _
    apply H.mono' (oddLineQuotient_measurable v f x).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
    exact oddLineQuotient_bound v f x t ht.1
  · have h1 := lineTail_integrable v hv f x (show 0<(1:ℝ) by norm_num)
    have h2 := lineTail_integrable (-v) (neg_ne_zero.mpr hv) f x (show 0<(1:ℝ) by norm_num)
    have H := h1.sub h2
    have he : oddLineQuotient v f x =
      (fun t : ℝ=>(t:ℂ)⁻¹*f (x-t•v))-(fun t : ℝ=>(t:ℂ)⁻¹*f (x-t•(-v))) := by
      funext t; simp [oddLineQuotient,smul_neg,mul_sub]
    rw [he]
    exact H

lemma lineHilbertTrunc_sym {n : ℕ} (v : DVec n) (hv : v≠0)
    (f : 𝓢(DVec n,ℂ)) (x : DVec n) {r : ℝ} (hr : 0<r) :
    actualHilbertTrunc v r f x = ((Real.pi:ℂ)⁻¹)*∫ t in Ioi r, oddLineQuotient v f x t := by
  have hp := lineTail_integrable v hv f x hr
  have hq := lineTail_integrable (-v) (neg_ne_zero.mpr hv) f x hr
  let g : ℝ→ℂ := fun t=>(t:ℂ)⁻¹*f (x-t•v)
  have hn : IntegrableOn (fun t=>g (-t)) (Ioi r) := by
    have he : (fun t : ℝ=>g (-t)) = -(fun t : ℝ=>(t:ℂ)⁻¹*f (x-t•(-v))) := by
      funext t; simp [g,smul_neg,neg_smul]
    rw [he]
    exact hq.neg
  have hneg : IntegrableOn g (Iio (-r)) := by
    have hn' : IntegrableOn (fun t : ℝ=>g (-t)) (Ioi (-(-r))) := by simpa using hn
    have H := hn'.comp_neg_Iio (c := -r)
    simpa only [neg_neg] using H
  have hset : {t : ℝ | r < |t|}=Ioi r∪Iio (-r) := by
    ext t; simp only [mem_setOf_eq,mem_union,mem_Ioi,mem_Iio,lt_abs]
    constructor <;> intro h <;> rcases h with h|h
    · exact Or.inl h
    · exact Or.inr (by linarith)
    · exact Or.inl h
    · exact Or.inr (by linarith)
  unfold actualHilbertTrunc
  change ((Real.pi:ℂ)⁻¹)*(∫ t in {t : ℝ | r < |t|},g t)=_
  rw [hset,setIntegral_union (by
    refine disjoint_left.2 ?_; intro t h1 h2
    exact not_lt_of_ge (by linarith [show r<t from h1]) (show t< -r from h2)) measurableSet_Iio hp hneg,
    ← integral_Iic_eq_integral_Iio, ← integral_comp_neg_Ioi,← integral_add hp hn]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  simp [g,oddLineQuotient,neg_smul,mul_sub]
  ring

def schwartzHilbertValue {n : ℕ} (v : DVec n) (f : DInput n) (x : DVec n) : ℂ :=
  ((Real.pi:ℂ)⁻¹)*∫ t in Ioi (0:ℝ), oddLineQuotient v f x t

/-- At every point, every nonzero direction and every genuine Schwartz input,
the original sharp principal value exists, using all positive real truncations. -/
theorem schwartz_actualHilbertPV_exists {n : ℕ} (v : DVec n) (hv : v≠0)
    (f : 𝓢(DVec n,ℂ)) (x : DVec n) :
    HasActualHilbertPV v f x (schwartzHilbertValue v f x) := by
  let μ := (volume:Measure ℝ).restrict (Ioi 0)
  let g := oddLineQuotient v f x
  have hg : Integrable g μ := oddLineQuotient_integrable v hv f x
  have H : Tendsto (fun r : ℝ=> ∫ t, (Ioi r).indicator g t ∂μ)
      (nhdsWithin (0:ℝ) (Ioi 0)) (nhds (∫ t, g t ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun t=>‖g t‖)
    · filter_upwards with r
      exact hg.aestronglyMeasurable.indicator measurableSet_Ioi
    · filter_upwards with r
      filter_upwards with t
      by_cases ht : t∈Ioi r <;> simp [Set.indicator,ht]
    · exact hg.norm
    · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
      have ht' : 0<t := ht
      have hT : ∀ᶠ r : ℝ in nhdsWithin 0 (Ioi 0), r<t :=
        (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds ht')
      exact tendsto_const_nhds.congr' (by filter_upwards [hT] with r hr; simp [Set.indicator,hr])
  have H' := H.const_mul ((Real.pi:ℂ)⁻¹)
  apply H'.congr'
  filter_upwards [eventually_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with r hr
  rw [lineHilbertTrunc_sym v hv f x hr,integral_indicator measurableSet_Ioi]
  change ((Real.pi:ℂ)⁻¹)*(∫ t in Ioi r, g t ∂volume.restrict (Ioi 0))=_
  rw [Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi hr.le)]

theorem schwartz_actualHilbertPV_eq {n : ℕ} (v : DVec n) (hv : v≠0)
    (f : 𝓢(DVec n,ℂ)) (x : DVec n) :
    actualHilbertPV v f x=schwartzHilbertValue v f x := by
  unfold actualHilbertPV
  have H := schwartz_actualHilbertPV_exists v hv f x
  have Hex : ∃ z, HasActualHilbertPV v f x z := ⟨_,H⟩
  rw [dif_pos Hex]
  exact tendsto_nhds_unique (Classical.choose_spec Hex) H

end
end R411
