import R245.ActualVariancePositiveCore
namespace R245
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

lemma lintegral_equal_mesh (a δ:ℝ) (hδ:0≤δ) (F:ℝ→ℝ≥0∞) (n:ℕ):
    (∫⁻ t in Ioc a (a+(n:ℝ)*δ),F t)=∑ i∈Finset.range n,
      ∫⁻ t in Ioc (a+(i:ℝ)*δ) (a+((i+1:ℕ):ℝ)*δ),F t := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1:a≤a+(n:ℝ)*δ:=le_add_of_nonneg_right (by positivity)
    have h2:a+(n:ℝ)*δ≤a+((n+1:ℕ):ℝ)*δ:=by push_cast;nlinarith
    rw [←Ioc_union_Ioc_eq_Ioc h1 h2,lintegral_union measurableSet_Ioc Ioc_disjoint_Ioc_same,ih,Finset.sum_range_succ]

lemma mesh_variance_dual {d:ℕ} (r a δ:ℝ) (hr:1<r) (ha:0<a) (hδ:0≤δ)
    {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g) {B:ℝ} (hB:0≤B) (hgB:∀ x,g x≤ENNReal.ofReal B)
    (hgF:(∫⁻ x,g x^r)≠⊤) {f:HeatSpace d→ℂ} (hf:Integrable f) (hfm:Measurable f)
    (n:ℕ):
    2*heatTimeFactor d a δ*(∫⁻ x,g x*(∫⁻ t in Ioc a (a+(n:ℝ)*δ),actualQ 1 t f x))≤
    ENNReal.ofReal (r/(r-1))*(∫⁻ x,g x^r)^(1/r)*
      (complexInputEnergy (2*(r/(r-1))) f)^((r-1)/r) := by
  have hbound:=varianceCost_bound r δ hr hδ hg hB hgB hgF
    (smoothedHeatEnergy_measurable a δ hfm) (smoothedHeatEnergy_step a δ ha hδ hf hfm) n
  have hq:1<r/(r-1):=(one_lt_div (by linarith:0<r-1)).mpr (by linarith)
  apply le_trans _ (hbound.trans (mul_le_mul_left'
    (ENNReal.rpow_le_rpow (smoothedHeatEnergy_initial_bound a δ (r/(r-1)) ha hq hfm)
      (div_nonneg (by linarith) (by linarith))) _))
  have hM (i:ℕ):Measurable (fun x=>∫⁻ t in Ioc (a+(i:ℝ)*δ) (a+((i+1:ℕ):ℝ)*δ),actualQ 1 t f x):=
    ((actualQ_joint_measurable 1 hfm).comp (measurable_snd.prodMk measurable_fst)).lintegral_prod_right'
  have hL : (∫⁻ x,g x*(∫⁻ t in Ioc a (a+(n:ℝ)*δ),actualQ 1 t f x))=
      ∑ i∈Finset.range n,∫⁻ x,g x*(∫⁻ t in Ioc (a+(i:ℝ)*δ) (a+((i+1:ℕ):ℝ)*δ),actualQ 1 t f x) := by
    simp_rw [lintegral_equal_mesh a δ hδ _ n,Finset.mul_sum]
    exact lintegral_finset_sum _ (fun i _=>hg.mul (hM i))
  rw [hL,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [←lintegral_const_mul _ (hg.mul (hM i))]
  apply lintegral_mono
  intro x
  have h:=smoothedVariance_outer_lower a δ ha hδ hf hfm i x
  calc _ = g x*(2*heatTimeFactor d a δ*(∫⁻ t in Ioc (a+(i:ℝ)*δ) (a+((i+1:ℕ):ℝ)*δ),actualQ 1 t f x)):=by ac_rfl
    _ ≤ _:=mul_le_mul_left' h _

lemma heatTimeFactor_tendsto (d:ℕ) {a b:ℝ} (ha:0<a):
    Tendsto (fun n:ℕ=>heatTimeFactor d a ((b-a)/((n:ℝ)+1))) atTop (𝓝 1) := by
  have hz:Tendsto (fun n:ℕ=>(b-a)/((n:ℝ)+1)) atTop (𝓝 0) := by
    convert tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (b-a) using 1
    · funext n; ring
    · ring
  have hden:Tendsto (fun n:ℕ=>a+2*((b-a)/((n:ℝ)+1))) atTop (𝓝 a):=by
    simpa using tendsto_const_nhds.add (hz.const_mul 2)
  have hratio:Tendsto (fun n:ℕ=>a/(a+2*((b-a)/((n:ℝ)+1)))) atTop (𝓝 1):=by
    have hconst:Tendsto (fun _:ℕ=>a) atTop (𝓝 a):=tendsto_const_nhds
    simpa [div_self (ne_of_gt ha)] using hconst.div hden (ne_of_gt ha)
  unfold heatTimeFactor
  simpa using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (hratio.rpow_const (Or.inl (by norm_num: (1:ℝ)≠0)))

/-- The dimension factor disappears as mesh size tends to zero, for every
fixed dimension, with the same bound for all d and all finite intervals. -/
theorem S1_dual_interval {d:ℕ} (r:ℝ) (hr:1<r) {a b:ℝ} (ha:0<a) (hab:a≤b)
    {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g) {B:ℝ} (hB:0≤B) (hgB:∀ x,g x≤ENNReal.ofReal B)
    (hgF:(∫⁻ x,g x^r)≠⊤) {f:HeatSpace d→ℂ} (hf:Integrable f) (hfm:Measurable f):
    (∫⁻ x,g x*(∫⁻ t in Ioc a b,actualQ 1 t f x))≤
      ENNReal.ofReal (r/(2*(r-1)))*(∫⁻ x,g x^r)^(1/r)*
      (complexInputEnergy (2*(r/(r-1))) f)^((r-1)/r) := by
  let I:=∫⁻ x,g x*(∫⁻ t in Ioc a b,actualQ 1 t f x)
  let R:=ENNReal.ofReal (r/(r-1))*(∫⁻ x,g x^r)^(1/r)*
    (complexInputEnergy (2*(r/(r-1))) f)^((r-1)/r)
  have hBnd (n:ℕ):2*heatTimeFactor d a ((b-a)/((n:ℝ)+1))*I≤R := by
    have hδ:0≤(b-a)/((n:ℝ)+1):=div_nonneg (sub_nonneg.mpr hab) (by positivity)
    have h:=mesh_variance_dual r a _ hr ha hδ hg hB hgB hgF hf hfm (n+1)
    have he:a+((n+1:ℕ):ℝ)*((b-a)/((n:ℝ)+1))=b:=by
      push_cast; field_simp [ne_of_gt (by positivity : 0<(n:ℝ)+1)] <;> ring
    rw [he] at h
    exact h
  have hlim:Tendsto (fun n:ℕ=>2*heatTimeFactor d a ((b-a)/((n:ℝ)+1))*I) atTop (𝓝 (2*I)) := by
    have h:=heatTimeFactor_tendsto d (b:=b) ha
    have h2: Tendsto (fun n:ℕ=>2*heatTimeFactor d a ((b-a)/((n:ℝ)+1))) atTop (𝓝 (2:ℝ≥0∞)):=by
      simpa using ENNReal.Tendsto.const_mul (a:=(2:ℝ≥0∞)) h (Or.inl one_ne_zero)
    exact ENNReal.Tendsto.mul_const (b:=I) h2 (Or.inl (by norm_num))
  have hI:2*I≤R:=le_of_tendsto hlim (Eventually.of_forall hBnd)
  have h' := mul_le_mul_left' hI (1/2:ℝ≥0∞)
  have he :(1/2:ℝ≥0∞)*2=1:=by rw [one_div,ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  rw [←mul_assoc,he,one_mul] at h'
  change I≤_
  have hC:ENNReal.ofReal (r/(2*(r-1)))=(1/2:ℝ≥0∞)*ENNReal.ofReal (r/(r-1)):=by
    rw [show r/(2*(r-1))=(1/2)*(r/(r-1)) by field_simp [ne_of_gt (by linarith:0<r-1)] <;> ring,
      ENNReal.ofReal_mul (by norm_num : 0≤(1/2:ℝ))]
    rw [show ENNReal.ofReal (1/2:ℝ)=(1/2:ℝ≥0∞) by
      rw [one_div,ENNReal.ofReal_inv_of_pos (by norm_num:0<(2:ℝ))]; norm_num]
  rw [hC]
  dsimp [R] at h'
  simpa only [mul_assoc] using h'

theorem S1_dual_actual {d:ℕ} (r:ℝ) (hr:1<r)
    {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g) {B:ℝ} (hB:0≤B) (hgB:∀ x,g x≤ENNReal.ofReal B)
    (hgF:(∫⁻ x,g x^r)≠⊤) {f:HeatSpace d→ℂ} (hf:Integrable f) (hfm:Measurable f):
    (∫⁻ x,g x*(∫⁻ t in Ioi (0:ℝ),actualQ 1 t f x))≤
      ENNReal.ofReal (r/(2*(r-1)))*(∫⁻ x,g x^r)^(1/r)*
      (complexInputEnergy (2*(r/(r-1))) f)^((r-1)/r) := by
  have hJ (x:HeatSpace d):
      (∫⁻ t in Ioi (0:ℝ),actualQ 1 t f x)=⨆ n,∫⁻ t in positiveTimeWindow n,actualQ 1 t f x := by
    rw [←positiveTimeWindow_union,setLIntegral_iUnion_of_directed _ (fun i j=>⟨max i j,positiveTimeWindow_mono (le_max_left _ _),positiveTimeWindow_mono (le_max_right _ _)⟩)]
  simp_rw [hJ,ENNReal.mul_iSup]
  have hm (n:ℕ):Measurable (fun x:HeatSpace d=>∫⁻ t in positiveTimeWindow n,actualQ 1 t f x):=
    ((actualQ_joint_measurable 1 hfm).comp (measurable_snd.prodMk measurable_fst)).lintegral_prod_right'
  rw [lintegral_iSup (fun n=>hg.mul (hm n))
    (fun n m hnm x=>mul_le_mul_left' (lintegral_mono_set (positiveTimeWindow_mono hnm)) _)]
  apply iSup_le
  intro n
  exact S1_dual_interval r hr (a:=1/((n:ℝ)+1)) (b:=(n:ℝ)+1)
    (by positivity) (by
      rw [div_le_iff₀ (by positivity : 0<(n:ℝ)+1)]
      nlinarith [Nat.cast_nonneg (α:=ℝ) n]) hg hB hgB hgF hf hfm

end
end R245
#print axioms R245.S1_dual_actual
namespace R245
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

lemma heatKernel_grad_bridge {d:ℕ} (t:ℝ) (ht:0<t) (i:Fin d) (x y:HeatSpace d):
    (∫ z:HeatSpace d,heatKernel d t x z*heatDK t i z y)=heatDK (2*t) i x y := by
  let m:HeatSpace d:=fun j=>(x j+y j)/2
  have hb (z:HeatSpace d):heatKernel d t x z*heatKernel d t z y=
      heatKernel d (2*t) x y*heatKernel d (t/2) m z := by
    rw [heatKernel_bridge t t _ _ _ ht ht]
    have he : (fun j:Fin d=>(t*x j+t*y j)/(t+t))=m:=by
      funext j; dsimp [m]; field_simp [ne_of_gt ht]; ring
    rw [he,show t+t=2*t by ring,show t*t/(2*t)=t/2 by field_simp [ne_of_gt ht];ring]
  have he (z:HeatSpace d):heatKernel d t x z*heatDK t i z y=
      (heatKernel d (2*t) x y/(2*t))*((y i-z i)*heatKernel d (t/2) m z) := by
    unfold heatDK
    calc _=((y i-z i)/(2*t))*(heatKernel d t x z*heatKernel d t z y):=by ring
      _=_:=by rw [hb]; ring
  simp_rw [he]
  rw [integral_const_mul]
  have hmoment : (∫ z:HeatSpace d,(y i-z i)*heatKernel d (t/2) m z)=y i-m i := by
    simp_rw [sub_mul]
    rw [integral_sub ((heatKernel_integrable _ _ (by positivity)).const_mul _) 
      (bridge_moment1_integrable _ _ _ (by positivity)),integral_const_mul,
      heatKernel_mass _ _ (by positivity),bridge_moment1 _ _ _ (by positivity),mul_one]
  rw [hmoment]
  unfold heatDK m
  field_simp [ne_of_gt ht]
  ring

theorem heatGrad_semigroup_equal {d:ℕ} (t:ℝ) (ht:0<t) (i:Fin d) {f:HeatSpace d→ℂ}
    (hf:Integrable f) (hfm:Measurable f) (x:HeatSpace d):
    heatP t (heatGrad t f i) x=heatGrad (2*t) f i x := by
  let K:=heatKernel d t x
  let D:=heatDK t i
  let B:=heatDKEnvelope d t*heatPref d (2*t)
  have hB:0≤B:=mul_nonneg (heatDKEnvelope_pos d ht).le (heatPref_pos d (by positivity)).le
  have hK:Measurable K:=by dsimp [K]; unfold heatKernel heat1;fun_prop
  have hD:Measurable (Function.uncurry D):=by dsimp [D]; unfold Function.uncurry heatDK heatKernel heat1;fun_prop
  have hb (z y:HeatSpace d):|D z y|≤B:=by
    dsimp [D,B]
    exact (heatDK_wider_bound t ht i z y).trans (mul_le_mul_of_nonneg_left
      (heatKernel_upper _ (by positivity) _ _) (heatDKEnvelope_pos d ht).le)
  have hM:Integrable (fun zy:HeatSpace d×HeatSpace d=>((K zy.1:ℂ)*(D zy.1 zy.2:ℂ))*f zy.2) (volume.prod volume):=by
    have hdom:Integrable (fun zy:HeatSpace d×HeatSpace d=>B*(K zy.1*‖f zy.2‖)) (volume.prod volume):=
      ((heatKernel_integrable t x ht).mul_prod hf.norm).const_mul B
    apply hdom.mono'
      (((Complex.continuous_ofReal.measurable.comp (hK.comp measurable_fst)).mul
        (Complex.continuous_ofReal.measurable.comp hD)).mul (hfm.comp measurable_snd)).aestronglyMeasurable
    filter_upwards with zy
    rw [norm_mul,norm_mul]
    change ‖(K zy.1:ℂ)‖*‖(D zy.1 zy.2:ℂ)‖*‖f zy.2‖≤B*(K zy.1*‖f zy.2‖)
    rw [Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (heatKernel_nonneg _ _ _)]
    calc
      _≤K zy.1*B*‖f zy.2‖:=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hb _ _) (heatKernel_nonneg _ _ _)) (norm_nonneg _)
      _=_:=by ring
  unfold heatP
  rw [if_neg (ne_of_gt ht)]
  change (∫ z:HeatSpace d,(K z:ℂ)*(∫ y:HeatSpace d,(D z y:ℂ)*f y))=_
  simp_rw [←integral_const_mul,←mul_assoc]
  rw [integral_integral_swap (f:=fun z y=>((K z:ℂ)*(D z y:ℂ))*f y) hM]
  unfold heatGrad
  apply integral_congr_ae
  filter_upwards with y
  simp_rw [←Complex.ofReal_mul,integral_mul_const,integral_complex_ofReal]
  rw [show (∫ z:HeatSpace d,K z*D z y)=heatDK (2*t) i x y from heatKernel_grad_bridge t ht i x y]
  rfl

lemma heatPos_sum_actual {d:ℕ} {ι:Type*} (t:ℝ) (s:Finset ι) {g:ι→HeatSpace d→ℝ≥0∞}
    (hg:∀ i∈s,Measurable (g i)) (x:HeatSpace d):
    heatPos t (fun y=>∑ i∈s,g i y) x=∑ i∈s,heatPos t (g i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; by_cases hz:t=0 <;> simp [heatPos,hz]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [heatPos_add_actual _ (hg _ (Finset.mem_insert_self _ _))
      (Finset.measurable_sum _ (fun j hj=>hg j (Finset.mem_insert_of_mem hj))),ih
      (fun j hj=>hg j (Finset.mem_insert_of_mem hj))]

/-- Genuine horizontal gradient Jensen transfer S₀²≤2S₁², at the
underlying pointwise heat integrand before time integration. -/
theorem heatGradSq_semigroup_Jensen {d:ℕ} (t:ℝ) (ht:0<t) {f:HeatSpace d→ℂ}
    (hf:Integrable f) (hfm:Measurable f) (x:HeatSpace d):
    ENNReal.ofReal (heatGradSq (2*t) f x)≤actualQ 1 t f x := by
  have hmeas (i:Fin d):Measurable (heatGrad t f i):=
    (heatGrad_joint_measurable i hfm).comp (measurable_const.prodMk measurable_id)
  have hcoord (i:Fin d):
      ENNReal.ofReal (‖heatGrad (2*t) f i x‖^2)≤heatPos t (fun y=>ENNReal.ofReal (‖heatGrad t f i y‖^2)) x := by
    rw [←heatGrad_semigroup_equal t ht i hf hfm x,ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm_eq_enorm,←ENNReal.rpow_natCast]
    have he : (fun y:HeatSpace d=>ENNReal.ofReal (‖heatGrad t f i y‖^2))=
      fun y=>‖heatGrad t f i y‖ₑ^(2:ℝ) := by
      funext y
      rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm_eq_enorm,ENNReal.rpow_two]
    rw [he]
    exact (ENNReal.rpow_le_rpow (heatP_enorm_le t (f:=heatGrad t f i) x) (by norm_num : 0≤(2:ℝ))).trans
      (heatPos_jensen t 2 ht.le (by norm_num) (hmeas i).enorm x)
  unfold actualQ
  simp only [one_mul,heatGradSq]
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _)]
  have he (y:HeatSpace d):ENNReal.ofReal (∑ i:Fin d,‖heatGrad t f i y‖^2)=
      ∑ i:Fin d,ENNReal.ofReal (‖heatGrad t f i y‖^2):=
    ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _)
  have hfun : (fun y:HeatSpace d=>ENNReal.ofReal (∑ i:Fin d,‖heatGrad t f i y‖^2))=(fun y=>∑ i:Fin d,ENNReal.ofReal (‖heatGrad t f i y‖^2)):=funext he
  rw [hfun,heatPos_sum_actual t Finset.univ (fun i _=>((hmeas i).norm.pow_const 2).ennreal_ofReal)]
  exact Finset.sum_le_sum (fun i _=>hcoord i)
end
end R245
#print axioms R245.heatGradSq_semigroup_Jensen
namespace R245
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

lemma heatDK_row_power_finite {d:ℕ} (t:ℝ) (ht:0<t) (i:Fin d) (x:HeatSpace d) (r:ℝ) (hr:1<r) :
    ∫⁻ y:HeatSpace d,‖heatDK t i x y‖ₑ^r<⊤ := by
  let B:=ENNReal.ofReal (heatDKEnvelope d t*heatPref d (2*t))
  let A:=ENNReal.ofReal (heatDKEnvelope d t)
  have hm : Measurable (fun y:HeatSpace d=>‖heatDK t i x y‖ₑ) := by
    apply Measurable.enorm
    unfold heatDK heatKernel heat1; fun_prop
  calc
    _ ≤ ∫⁻ y:HeatSpace d,B^(r-1)*‖heatDK t i x y‖ₑ := by
      apply lintegral_mono
      intro y
      change ‖heatDK t i x y‖ₑ^r≤B^(r-1)*‖heatDK t i x y‖ₑ
      rw [show r=(r-1)+1 by ring,ENNReal.rpow_add_of_nonneg (r-1) 1 (by linarith : 0≤r-1) zero_le_one,ENNReal.rpow_one]
      rw [show r-1+1-1=r-1 by ring]
      exact mul_le_mul_right' (ENNReal.rpow_le_rpow (heatDK_sup_bound t ht i x y) (by linarith)) _
    _ = B^(r-1)*(∫⁻ y:HeatSpace d,‖heatDK t i x y‖ₑ) := lintegral_const_mul _ hm
    _ ≤ B^(r-1)*A := by
      apply mul_le_mul_left'
      simp_rw [heatDK_abs_symm t i x]
      exact heatDK_col_bound t ht i x
    _ < ⊤ := lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)

lemma heatDK_times_Lp_integrable {d:ℕ} (t:ℝ) (ht:0<t) (i:Fin d) (x:HeatSpace d) (p:ℝ) (hp:1<p)
    {f:HeatSpace d→ℂ} (hf:Measurable f) (hL:complexInputEnergy p f<⊤) :
    Integrable (fun y=>((heatDK t i x y:ℝ):ℂ)*f y) := by
  have hm : Measurable (heatDK t i x) := by unfold heatDK heatKernel heat1; fun_prop
  refine ⟨((Complex.continuous_ofReal.measurable.comp hm).mul hf).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have he (y:HeatSpace d) : ‖(heatDK t i x y:ℂ)*f y‖ₑ=‖heatDK t i x y‖ₑ*‖f y‖ₑ := by
    rw [enorm_mul,←ofReal_norm_eq_enorm,Complex.norm_real,ofReal_norm_eq_enorm]
  simp_rw [he]
  have hc:Real.HolderConjugate p p.conjExponent:=Real.HolderConjugate.conjExponent hp
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hc.symm
    (hm.enorm.aemeasurable) hf.enorm.aemeasurable
  apply lt_of_le_of_lt hH
  have h1:=heatDK_row_power_finite t ht i x _ hc.symm.lt
  have h2 : ∫⁻ y:HeatSpace d,‖f y‖ₑ^p<⊤ :=hL
  exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (div_nonneg zero_le_one hc.symm.nonneg) h1.ne)
    (ENNReal.rpow_ne_top_of_nonneg (div_nonneg zero_le_one hc.nonneg) h2.ne))

lemma heatGrad_Lpcut_limit {d:ℕ} (t:ℝ) (ht:0<t) (p:ℝ) (hp:1<p) {f:HeatSpace d→ℂ}
    (hfm:Measurable f) (hf:complexInputEnergy p f<⊤) (i:Fin d) (x:HeatSpace d) :
    Tendsto (fun n=>heatGrad t (L2cut f n) i x) atTop (𝓝 (heatGrad t f i x)) := by
  let F (n:ℕ) (y:HeatSpace d) := (heatDK t i x y:ℂ)*L2cut f n y
  let H (y:HeatSpace d) := (heatDK t i x y:ℂ)*f y
  have hm : Measurable (heatDK t i x) := by unfold heatDK heatKernel heat1; fun_prop
  have hI : Integrable H:=heatDK_times_Lp_integrable t ht i x p hp hfm hf
  exact tendsto_integral_of_dominated_convergence (F:=F) (f:=H) (fun y=>‖H y‖)
    (fun n=>((Complex.continuous_ofReal.measurable.comp hm).mul (L2cut_measurable hfm n)).aestronglyMeasurable)
    hI.norm
    (fun n=>Eventually.of_forall fun y=>by dsimp [F,H]; rw [norm_mul,norm_mul]; exact mul_le_mul_of_nonneg_left (L2cut_norm_le f n y) (norm_nonneg _))
    (Eventually.of_forall fun y=>tendsto_const_nhds.congr' ((L2cut_eventually_eq f y).mono fun n hn=>by dsimp [F,H]; rw [hn]))

lemma heatGradSq_Lpcut_limit {d:ℕ} (t:ℝ) (ht:0<t) (p:ℝ) (hp:1<p) {f:HeatSpace d→ℂ}
    (hfm:Measurable f) (hf:complexInputEnergy p f<⊤) (x:HeatSpace d) :
    Tendsto (fun n=>ENNReal.ofReal (heatGradSq t (L2cut f n) x)) atTop
      (𝓝 (ENNReal.ofReal (heatGradSq t f x))) := by
  apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
  unfold heatGradSq
  exact tendsto_finset_sum _ fun i _=>((heatGrad_Lpcut_limit t ht p hp hfm hf i x).norm.pow 2)

lemma actualQ_cut_liminf {d:ℕ} (lam t p:ℝ) (hla:0≤lam) (ht:0<t) (hp:1<p)
    {f:HeatSpace d→ℂ} (hfm:Measurable f) (hf:complexInputEnergy p f<⊤) (x:HeatSpace d):
    actualQ lam t f x≤liminf (fun n=>actualQ lam t (L2cut f n) x) atTop := by
  by_cases hz:lam=0
  · subst lam
    simp only [actualQ,zero_mul,heatPos_zero]
    rw [(heatGradSq_Lpcut_limit t ht p hp hfm hf x).liminf_eq]
  have hla':0<lam:=lt_of_le_of_ne hla (Ne.symm hz)
  have htp:0<lam*t:=mul_pos hla' ht
  let μ:=heatProbability (lam*t) x
  have he (g:HeatSpace d→ℂ) (hg:Measurable g):
      actualQ lam t g x=∫⁻ y,ENNReal.ofReal (heatGradSq t g y) ∂μ:=
    heatPos_prob_integral _ htp (heatGradSq_measurable t hg).ennreal_ofReal x
  rw [he f hfm]
  simp_rw [he _ (L2cut_measurable hfm _)]
  have hmeas (n:ℕ):Measurable (fun y=>ENNReal.ofReal (heatGradSq t (L2cut f n) y)):=
    (heatGradSq_measurable t (L2cut_measurable hfm n)).ennreal_ofReal
  have hh (y:HeatSpace d):ENNReal.ofReal (heatGradSq t f y)=
      liminf (fun n=>ENNReal.ofReal (heatGradSq t (L2cut f n) y)) atTop :=
    (heatGradSq_Lpcut_limit t ht p hp hfm hf y).liminf_eq.symm
  simp_rw [hh]
  exact lintegral_liminf_le hmeas

lemma squareEnergy_cut_liminf {d:ℕ} (lam p:ℝ) (hla:0≤lam) (hp:1<p)
    {f:HeatSpace d→ℂ} (hfm:Measurable f) (hf:complexInputEnergy p f<⊤):
    squareOutputEnergy p lam f≤liminf (fun n=>squareOutputEnergy p lam (L2cut f n)) atTop := by
  let μ:=volume.restrict (Ioi (0:ℝ))
  have hm (g:HeatSpace d→ℂ) (hg:Measurable g) (x:HeatSpace d):
      Measurable (fun t=>actualQ lam t g x):=
    (actualQ_joint_measurable lam hg).comp measurable_prodMk_right
  have hJ (x:HeatSpace d) :
      (∫⁻ t,actualQ lam t f x ∂μ)≤liminf (fun n=>∫⁻ t,actualQ lam t (L2cut f n) x ∂μ) atTop := by
    apply le_trans _ (lintegral_liminf_le (fun n=>hm _ (L2cut_measurable hfm n) x))
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    exact actualQ_cut_liminf lam t p hla ht hp hfm hf x
  have hpow (x:HeatSpace d):
      (actualSquare lam f x)^p≤liminf (fun n=>(actualSquare lam (L2cut f n) x)^p) atTop := by
    simp only [actualSquare,←ENNReal.rpow_mul,show (1/2:ℝ)*p=p/2 by ring]
    have he:=Monotone.map_liminf_of_continuousAt (F:=atTop)
      (f:=fun a:ℝ≥0∞=>a^(p/2)) (fun a b hab=>ENNReal.rpow_le_rpow hab (by linarith))
      (fun n=>∫⁻ t,actualQ lam t (L2cut f n) x ∂μ) ENNReal.continuous_rpow_const.continuousAt
    exact (ENNReal.rpow_le_rpow (hJ x) (by linarith)).trans_eq he
  unfold squareOutputEnergy
  apply le_trans (lintegral_mono hpow)
  exact lintegral_liminf_le (fun n=>(actualSquare_measurable lam (L2cut_measurable hfm n)).pow_const _)

/-- All p>1 actual input extension from measurable L1∩Lp-tested bounds.
The genuine gradients converge by kernel Hölder; two Fatou steps retain
the full aperture and actual square function. -/
theorem heatLp_extend {d:ℕ} (p lam:ℝ) (hp:1<p) (hla:0≤lam) (C:ℝ≥0∞)
    (h:∀ f:HeatSpace d→ℂ,Measurable f→Integrable f→complexInputEnergy p f<⊤→
      squareOutputEnergy p lam f≤C^p*complexInputEnergy p f):
    heatAdmissible d p lam C := by
  intro f hf
  let g:=hf.aestronglyMeasurable.mk f
  have hgm:Measurable g:=hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have he:f=ᵐ[volume]g:=hf.aestronglyMeasurable.ae_eq_mk
  have hfin:complexInputEnergy p f<⊤:=by
    unfold complexInputEnergy
    have hh:=lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith : 0<p))) ENNReal.ofReal_ne_top hf.2
    simpa [ENNReal.toReal_ofReal (by linarith : 0≤p)] using hh
  rw [actualOutputEnergy_ae_congr p lam he,actualInputEnergy_ae_congr p he]
  have hfin':complexInputEnergy p g<⊤:=by rwa [←actualInputEnergy_ae_congr p he]
  apply (squareEnergy_cut_liminf lam p hla hp hgm hfin').trans
  apply Filter.liminf_le_of_le (by isBoundedDefault)
  intro b hb
  obtain ⟨n,hn⟩:=hb.exists
  have hcut:complexInputEnergy p (L2cut g n)≤complexInputEnergy p g:=by
    unfold complexInputEnergy
    apply lintegral_mono
    intro y
    change ‖L2cut g n y‖ₑ^p≤‖g y‖ₑ^p
    rw [←ofReal_norm_eq_enorm,←ofReal_norm_eq_enorm]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (L2cut_norm_le g n y)) (by linarith)
  exact hn.trans ((h _ (L2cut_measurable hgm n) (L2cut_integrable hgm n) (hcut.trans_lt hfin')).trans
    (mul_le_mul_left' hcut _))

end
end R245
#print axioms R245.heatLp_extend
