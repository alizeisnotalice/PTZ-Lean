import R411.SmoothGeometryAndInduction
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 3000000

lemma interpolation_power_Ioo {p r : ℝ} (hp : 1<p) (hr : 0≤r) :
    (∫⁻ t in Ioo 0 r, ENNReal.ofReal (t^(p-2)))=ENNReal.ofReal (r^(p-1)/(p-1)) := by
  rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)))]
  have hI : IntervalIntegrable (fun t : ℝ=>t^(p-2)) volume 0 r :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  rw [← ofReal_integral_eq_lintegral_ofReal hI.1]
  · rw [← intervalIntegral.integral_of_le hr,integral_rpow (Or.inl (by linarith : -1<p-2))]
    simp [show p-2+1=p-1 by ring,Real.zero_rpow (by linarith : p-1≠0)]
  · filter_upwards [self_mem_ae_restrict (measurableSet_Ioc : MeasurableSet (Ioc 0 r))] with t ht
    exact Real.rpow_nonneg ht.1.le _

lemma interpolation_power_Ioi {p r : ℝ} (hp : p<2) (hr : 0<r) :
    (∫⁻ t in Ioi r, ENNReal.ofReal (t^(p-3)))=ENNReal.ofReal (r^(p-2)/(2-p)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt (by linarith : p-3< -1) hr)]
  · rw [integral_Ioi_rpow_of_lt (by linarith : p-3< -1) hr,show p-3+1=p-2 by ring]
    congr 1
    have hne : p-2≠0 := by linarith
    have hne' : 2-p≠0 := by linarith
    field_simp
    <;> ring
  · filter_upwards [self_mem_ae_restrict (measurableSet_Ioi : MeasurableSet (Ioi r))] with t ht
    exact Real.rpow_nonneg (hr.le.trans ht.le) _

lemma interpolation_high_scalar {p a b : ℝ} (hp : 1<p) (ha : 0<a) (hb : 0≤b) :
    (∫⁻ t in Ioi (0:ℝ), if a*t<b then ENNReal.ofReal (t^(p-2))*ENNReal.ofReal b else 0)=
      ENNReal.ofReal (a^(1-p)/(p-1))*ENNReal.ofReal (b^p) := by
  rcases hb.eq_or_lt with rfl|hb
  · simp [Real.zero_rpow (by linarith : p≠0)]
  have hE : (fun t : ℝ=>if a*t<b then ENNReal.ofReal (t^(p-2))*ENNReal.ofReal b else 0)=
      (Iio (b/a)).indicator (fun t=>ENNReal.ofReal (t^(p-2))*ENNReal.ofReal b) := by
    funext t
    simp only [indicator,mem_Iio,lt_div_iff₀ ha,mul_comm t a]
  rw [hE,lintegral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio]
  rw [show Iio (b/a)∩Ioi 0=Ioo 0 (b/a) by ext t; simp [and_comm]]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,interpolation_power_Ioo hp (by positivity)]
  have hp1 : 0<p-1 := by linarith
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.div_rpow hb.le ha.le,show 1-p= -(p-1) by ring,Real.rpow_neg ha.le]
  have H : b^(p-1)*b=b^p := by
    calc
      _ = b^(p-1)*b^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hb,show p-1+1=p by ring]
  calc
    _ = (a^(p-1))⁻¹/(p-1)*(b^(p-1)*b) := by ring
    _ = _ := by rw [H]

lemma interpolation_low_scalar {p a b : ℝ} (hp : p<2) (hp0 : 0<p) (ha : 0<a) (hb : 0≤b) :
    (∫⁻ t in Ioi (0:ℝ), if b≤a*t then ENNReal.ofReal (t^(p-3))*ENNReal.ofReal (b^2) else 0)=
      ENNReal.ofReal (a^(2-p)/(2-p))*ENNReal.ofReal (b^p) := by
  rcases hb.eq_or_lt with rfl|hb
  · simp [Real.zero_rpow hp0.ne']
  have hE : (fun t : ℝ=>if b≤a*t then ENNReal.ofReal (t^(p-3))*ENNReal.ofReal (b^2) else 0)=
      (Ici (b/a)).indicator (fun t=>ENNReal.ofReal (t^(p-3))*ENNReal.ofReal (b^2)) := by
    funext t
    simp only [indicator,mem_Ici,div_le_iff₀ ha,mul_comm t a]
  rw [hE,lintegral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici]
  rw [show Ici (b/a)∩Ioi 0=Ici (b/a) from inter_eq_left.mpr (by intro t ht; exact (div_pos hb ha).trans_le ht)]
  rw [← Measure.restrict_congr_set (Ioi_ae_eq_Ici (μ := (volume : Measure ℝ)))]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,interpolation_power_Ioi hp (by positivity)]
  have hp2 : 0<2-p := by linarith
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.div_rpow hb.le ha.le,show p-2= -(2-p) by ring,Real.rpow_neg ha.le,div_inv_eq_mul]
  have H : b^(-(2-p))*b^2=b^p := by
    rw [← Real.rpow_natCast b 2,← Real.rpow_add hb]
    congr 1
    push_cast
    ring
  calc
    _ = a^(2-p)/(2-p)*(b^(-(2-p))*b^2) := by ring
    _ = _ := by rw [H]

/-- Fubini evaluates the integrated high-input branch exactly; all
nonnegative Lebesgue integrals allow unbounded measured input. -/
theorem interpolation_high_integral {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (F : X→ℝ) (hf : Measurable F) (hF : ∀ x,0≤F x)
    {p a : ℝ} (hp : 1<p) (ha : 0<a) :
    (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t^(p-2))*
      ∫⁻ x, if a*t<F x then ENNReal.ofReal (F x) else 0 ∂μ)=
      ENNReal.ofReal (a^(1-p)/(p-1))*∫⁻ x,ENNReal.ofReal (F x^p) ∂μ := by
  have hmeas : Measurable (Function.uncurry (fun (t : ℝ) (x : X)=>
      if a*t<F x then ENNReal.ofReal (t^(p-2))*ENNReal.ofReal (F x) else 0)) := by
    apply Measurable.ite
    · exact measurableSet_lt (measurable_const.mul measurable_fst) (hf.comp measurable_snd)
    · fun_prop
    · exact measurable_const
  calc
    _ = ∫⁻ t in Ioi (0:ℝ), ∫⁻ x,
        if a*t<F x then ENNReal.ofReal (t^(p-2))*ENNReal.ofReal (F x) else 0 ∂μ := by
      apply lintegral_congr
      intro t
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr
      intro x
      split_ifs <;> simp
    _ = ∫⁻ x, (∫⁻ t in Ioi (0:ℝ),
        if a*t<F x then ENNReal.ofReal (t^(p-2))*ENNReal.ofReal (F x) else 0) ∂μ := by
      exact lintegral_lintegral_swap hmeas.aemeasurable
    _ = _ := by
      have H (x : X) := interpolation_high_scalar hp ha (hF x)
      simp_rw [H]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- The complementary low-input branch, including equality at the split. -/
theorem interpolation_low_integral {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (F : X→ℝ) (hf : Measurable F) (hF : ∀ x,0≤F x)
    {p a : ℝ} (hp : p<2) (hp0 : 0<p) (ha : 0<a) :
    (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t^(p-3))*
      ∫⁻ x, if F x≤a*t then ENNReal.ofReal (F x^2) else 0 ∂μ)=
      ENNReal.ofReal (a^(2-p)/(2-p))*∫⁻ x,ENNReal.ofReal (F x^p) ∂μ := by
  have hmeas : Measurable (Function.uncurry (fun (t : ℝ) (x : X)=>
      if F x≤a*t then ENNReal.ofReal (t^(p-3))*ENNReal.ofReal (F x^2) else 0)) := by
    apply Measurable.ite
    · exact measurableSet_le (hf.comp measurable_snd) (measurable_const.mul measurable_fst)
    · fun_prop
    · exact measurable_const
  calc
    _ = ∫⁻ t in Ioi (0:ℝ), ∫⁻ x,
        if F x≤a*t then ENNReal.ofReal (t^(p-3))*ENNReal.ofReal (F x^2) else 0 ∂μ := by
      apply lintegral_congr
      intro t
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr
      intro x
      split_ifs <;> simp
    _ = ∫⁻ x, (∫⁻ t in Ioi (0:ℝ),
        if F x≤a*t then ENNReal.ofReal (t^(p-3))*ENNReal.ofReal (F x^2) else 0) ∂μ := by
      exact lintegral_lintegral_swap hmeas.aemeasurable
    _ = _ := by
      have H (x : X) := interpolation_low_scalar hp hp0 ha (hF x)
      simp_rw [H]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- Extended-real truncations preserve the full moment, even if g=∞ on
a set of positive measure. -/
lemma interpolation_trunc_moment {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (g : X→ℝ≥0∞) (hg : Measurable g) {p : ℝ} (hp : 0<p) :
    (∫⁻ x,g x^p ∂μ)=⨆ j : ℕ,∫⁻ x,ENNReal.ofReal ((min (g x) j).toReal^p) ∂μ := by
  let h (j : ℕ) (x : X) : ℝ≥0∞ := (min (g x) (j:ℝ≥0∞))^p
  have he (j : ℕ) (x : X) : ENNReal.ofReal ((min (g x) j).toReal^p)=h j x := by
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le,ENNReal.ofReal_toReal]
    exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top j) (min_le_right _ _)
  simp_rw [he]
  have hm (j : ℕ) : Measurable (h j) := by
    have HH : (h j)=fun x=>ENNReal.ofReal ((min (g x) j).toReal^p) := funext (fun x=>(he j x).symm)
    rw [HH]
    exact ((hg.min measurable_const).ennreal_toReal.pow measurable_const).ennreal_ofReal
  rw [← lintegral_iSup hm (show Monotone h from by
    intro i j hij x
    exact ENNReal.rpow_le_rpow (min_le_min_left _ (by exact_mod_cast hij)) hp.le)]
  apply lintegral_congr
  intro x
  apply le_antisymm
  · by_cases ht : g x=⊤
    · rw [ht,ENNReal.top_rpow_of_pos hp]
      by_contra H
      have H' : (⨆ j : ℕ,h j x)≠⊤ := fun hEq=>H (by rw [hEq])
      set c := (⨆ j : ℕ,h j x)
      have hc : c^(1/p)≠⊤ := (ENNReal.rpow_lt_top_of_nonneg (by positivity) H').ne
      obtain ⟨j,hj⟩ := ENNReal.exists_nat_gt hc
      have HH := ENNReal.rpow_lt_rpow hj hp
      rw [← ENNReal.rpow_mul,show 1/p*p=1 by field_simp [hp.ne'],ENNReal.rpow_one] at HH
      have hle := le_iSup (fun j=>h j x) j
      change h j x≤c at hle
      rw [show h j x=(j:ℝ≥0∞)^p from by simp [h,ht]] at hle
      exact (not_lt_of_ge hle) HH
    · obtain ⟨j,hj⟩ := ENNReal.exists_nat_gt ht
      have H := le_iSup (fun j=>h j x) j
      simpa [h,min_eq_left hj.le] using H
  · apply iSup_le
    intro j
    exact ENNReal.rpow_le_rpow (min_le_left _ _) hp.le

/-- The honest layer-cake inequality, using an upper bound on the full
distribution function. Unlike conversion to toReal it loses no infinite
output values. -/
theorem interpolation_distribution_moment {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (g : X→ℝ≥0∞) (hg : Measurable g) (h : ℝ→ℝ≥0∞) {p : ℝ} (hp : 0<p)
    (hTail : ∀ t : ℝ,0<t→μ {x|ENNReal.ofReal t<g x}≤h t) :
    (∫⁻ x,g x^p ∂μ)≤ENNReal.ofReal p*∫⁻ t in Ioi 0,h t*ENNReal.ofReal (t^(p-1)) := by
  rw [interpolation_trunc_moment μ g hg hp]
  apply iSup_le
  intro j
  let u (x : X) : ℝ := (min (g x) j).toReal
  have hu : Measurable u := (hg.min measurable_const).ennreal_toReal
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul μ (f:=u) (Eventually.of_forall (fun _=>ENNReal.toReal_nonneg)) hu.aemeasurable hp]
  apply mul_le_mul_left'
  apply lintegral_mono_ae
  filter_upwards [self_mem_ae_restrict (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))] with t ht
  apply mul_le_mul_right'
  apply (measure_mono (show {x|t<u x}⊆{x|ENNReal.ofReal t<g x} from ?_)).trans
  · exact hTail t ht
  intro x hx
  have H := (ENNReal.ofReal_lt_ofReal_iff (show 0<u x from ht.trans hx)).mpr hx
  change ENNReal.ofReal t<ENNReal.ofReal ((min (g x) j).toReal) at H
  rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top j) (min_le_right _ _))] at H
  exact H.trans_le (min_le_left _ _)

/-- Marcinkiewicz tail integration at the exact adjustable split. The only
input is the two distribution inequalities (as supplied by weak(1,1),
strong(2,2), subadditivity and a genuine input truncation). -/
theorem interpolation_tail_integral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y) [SFinite ν]
    (F : X→ℝ) (hf : Measurable F) (hF : ∀ x,0≤F x)
    (g : Y→ℝ≥0∞) (hg : Measurable g)
    {p a A B : ℝ} (hp1 : 1<p) (hp2 : p<2) (ha : 0<a) (hA : 0≤A) (hB : 0≤B)
    (hTail : ∀ t : ℝ,0<t→ν {y|ENNReal.ofReal t<g y}≤
      ENNReal.ofReal (A/t)*(∫⁻ x, if a*t<F x then ENNReal.ofReal (F x) else 0 ∂μ)+
      ENNReal.ofReal (B^2/t^2)*(∫⁻ x, if F x≤a*t then ENNReal.ofReal (F x^2) else 0 ∂μ)) :
    (∫⁻ y,g y^p ∂ν)≤
      ENNReal.ofReal (p*(A*a^(1-p)/(p-1)+B^2*a^(2-p)/(2-p)))*
      ∫⁻ x,ENNReal.ofReal (F x^p) ∂μ := by
  have hp0 : 0<p := by linarith
  let L (t : ℝ) := ∫⁻ x,if a*t<F x then ENNReal.ofReal (F x) else 0 ∂μ
  let S (t : ℝ) := ∫⁻ x,if F x≤a*t then ENNReal.ofReal (F x^2) else 0 ∂μ
  let H (t : ℝ) := ENNReal.ofReal (A/t)*L t+ENNReal.ofReal (B^2/t^2)*S t
  refine (interpolation_distribution_moment ν g hg H hp0 hTail).trans ?_
  have hLe : Measurable L := by
    apply Measurable.lintegral_prod_right
    exact Measurable.ite (measurableSet_lt (measurable_const.mul measurable_fst) (hf.comp measurable_snd))
      (hf.comp measurable_snd).ennreal_ofReal measurable_const
  have hSe : Measurable S := by
    apply Measurable.lintegral_prod_right
    apply Measurable.ite
    · exact measurableSet_le (hf.comp measurable_snd) (measurable_const.mul measurable_fst)
    · fun_prop
    · exact measurable_const
  have hHigh (t : ℝ) (ht : 0<t) : ENNReal.ofReal (A/t)*L t*ENNReal.ofReal (t^(p-1))=
      ENNReal.ofReal A*(ENNReal.ofReal (t^(p-2))*L t) := by
    have H' : A/t*t^(p-1)=A*t^(p-2) := by
      rw [show p-2=(p-1)-1 by ring,Real.rpow_sub ht (p-1) 1,Real.rpow_one]
      ring
    calc
      _ = ENNReal.ofReal (A/t)*ENNReal.ofReal (t^(p-1))*L t := by ac_rfl
      _ = _ := by rw [← ENNReal.ofReal_mul (div_nonneg hA ht.le),H',ENNReal.ofReal_mul hA,mul_assoc]
  have hLow (t : ℝ) (ht : 0<t) : ENNReal.ofReal (B^2/t^2)*S t*ENNReal.ofReal (t^(p-1))=
      ENNReal.ofReal (B^2)*(ENNReal.ofReal (t^(p-3))*S t) := by
    have H' : B^2/t^2*t^(p-1)=B^2*t^(p-3) := by
      rw [show p-3=(p-1)-2 by ring,Real.rpow_sub ht (p-1) 2,Real.rpow_two]
      ring
    calc
      _ = ENNReal.ofReal (B^2/t^2)*ENNReal.ofReal (t^(p-1))*S t := by ac_rfl
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity),H',ENNReal.ofReal_mul (sq_nonneg _),mul_assoc]
  have he : (∫⁻ t in Ioi (0:ℝ),H t*ENNReal.ofReal (t^(p-1)))=
      ∫⁻ t in Ioi (0:ℝ),ENNReal.ofReal A*(ENNReal.ofReal (t^(p-2))*L t)+
        ENNReal.ofReal (B^2)*(ENNReal.ofReal (t^(p-3))*S t) := by
    apply lintegral_congr_ae
    filter_upwards [self_mem_ae_restrict (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))] with t ht
    unfold H
    rw [add_mul,hHigh t ht,hLow t ht]
  rw [he,lintegral_add_left (by fun_prop),lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  unfold L S
  rw [interpolation_high_integral μ F hf hF hp1 ha,interpolation_low_integral μ F hf hF hp2 hp0 ha]
  have hP : 0≤a^(1-p)/(p-1) := div_nonneg (Real.rpow_nonneg ha.le _) (by linarith)
  have hS : 0≤a^(2-p)/(2-p) := div_nonneg (Real.rpow_nonneg ha.le _) (by linarith)
  rw [← mul_assoc,← ENNReal.ofReal_mul hA,← mul_assoc,← ENNReal.ofReal_mul (sq_nonneg B),
    ← add_mul,← ENNReal.ofReal_add (mul_nonneg hA hP) (mul_nonneg (sq_nonneg B) hS),
    ← mul_assoc,← ENNReal.ofReal_mul hp0.le]
  apply le_of_eq
  congr 2
  ring

lemma interpolation_balance {A B p : ℝ} (hA : 0<A) (hB : 0<B) :
    p*(A*(A/B^2)^(1-p)/(p-1)+B^2*(A/B^2)^(2-p)/(2-p))=
      (p*(1/(p-1)+1/(2-p)))*A^(2-p)*B^(2*p-2) := by
  have hAA : A*A^(1-p)=A^(2-p) := by
    calc
      _=A^(1:ℝ)*A^(1-p) := by rw [Real.rpow_one]
      _=_ := by rw [← Real.rpow_add hA]; congr 1; ring
  have h1 : (B^2)^(1-p)=(B^(2*p-2))⁻¹ := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hB.le]
    push_cast
    rw [show 2*(1-p)= -(2*p-2) by ring,Real.rpow_neg hB.le]
  have h2 : B^2/(B^2)^(2-p)=B^(2*p-2) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hB.le]
    push_cast
    rw [← Real.rpow_sub hB]
    congr 1
    ring
  rw [Real.div_rpow hA.le (sq_nonneg B),Real.div_rpow hA.le (sq_nonneg B),h1,div_inv_eq_mul,
    show A*(A^(1-p)*B^(2*p-2))=A*A^(1-p)*B^(2*p-2) by ring,hAA,
    show B^2*(A^(2-p)/(B^2)^(2-p))=A^(2-p)*(B^2/(B^2)^(2-p)) by ring,h2]
  ring

/-- A genuine optimized Marcinkiewicz inequality for the complete
extended-real outputs, with the precise weak/strong exponents. -/
theorem interpolation_tail_optimized {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y) [SFinite ν]
    (F : X→ℝ) (hf : Measurable F) (hF : ∀ x,0≤F x)
    (g : Y→ℝ≥0∞) (hg : Measurable g)
    {p A B : ℝ} (hp1 : 1<p) (hp2 : p<2) (hA : 0<A) (hB : 0<B)
    (hTail : ∀ t : ℝ,0<t→ν {y|ENNReal.ofReal t<g y}≤
      ENNReal.ofReal (A/t)*(∫⁻ x, if A/B^2*t<F x then ENNReal.ofReal (F x) else 0 ∂μ)+
      ENNReal.ofReal (B^2/t^2)*(∫⁻ x, if F x≤A/B^2*t then ENNReal.ofReal (F x^2) else 0 ∂μ)) :
    (∫⁻ y,g y^p ∂ν)^(1/p)≤
      ENNReal.ofReal ((p*(1/(p-1)+1/(2-p)))^(1/p)*A^(2/p-1)*B^(2-2/p))*
      (∫⁻ x,ENNReal.ofReal (F x^p) ∂μ)^(1/p) := by
  have hp : 0<p := by linarith
  have h := interpolation_tail_integral μ ν F hf hF g hg hp1 hp2 (div_pos hA (by positivity)) hA.le hB.le hTail
  rw [interpolation_balance hA hB] at h
  have HH := ENNReal.rpow_le_rpow h (show 0≤1/p by positivity)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0≤1/p),ENNReal.ofReal_rpow_of_nonneg (by
    have H1 : 0<p-1 := by linarith
    have H2 : 0<2-p := by linarith
    positivity) (by positivity)] at HH
  refine HH.trans_eq ?_
  congr 2
  have H1 : 0<p-1 := by linarith
  have H2 : 0<2-p := by linarith
  rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hA.le,← Real.rpow_mul hB.le]
  congr 2 <;> field_simp [hp.ne'] <;> ring

end
end R411
