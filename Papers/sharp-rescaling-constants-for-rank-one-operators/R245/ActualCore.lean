import R245.ActualLowerComplete
namespace R245
open MeasureTheory Set Filter Finset Complex ProbabilityTheory
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

lemma heat1_symm (t x y:ℝ) : heat1 t x y=heat1 t y x := by
  unfold heat1
  rw [show (y-x)^2=(x-y)^2 by ring]

lemma heatKernel_symm {d:ℕ} (t:ℝ) (x y:HeatSpace d) : heatKernel d t x y=heatKernel d t y x := by
  unfold heatKernel
  apply Finset.prod_congr rfl
  intro i _
  exact heat1_symm _ _ _

lemma heat1_bridge (s t x y z:ℝ) (hs:0<s) (ht:0<t) :
    heat1 s x z*heat1 t z y=
      heat1 (s+t) x y*heat1 (s*t/(s+t)) ((t*x+s*y)/(s+t)) z := by
  have hst:0<s+t:=by positivity
  have hq:0<s*t/(s+t):=by positivity
  unfold heat1
  have he : -(z-x)^2/(4*s)+(-(y-z)^2/(4*t))=
      -(y-x)^2/(4*(s+t))+ (-(z-(t*x+s*y)/(s+t))^2/(4*(s*t/(s+t)))) := by
    field_simp [ne_of_gt hs,ne_of_gt ht,ne_of_gt hst]
    ring
  have hn : Real.sqrt (4*Real.pi*s)*Real.sqrt (4*Real.pi*t)=
      Real.sqrt (4*Real.pi*(s+t))*Real.sqrt (4*Real.pi*(s*t/(s+t))) := by
    rw [← Real.sqrt_mul (by positivity),← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp [ne_of_gt hst]
    ring
  calc
    _ = (Real.sqrt (4*Real.pi*s)*Real.sqrt (4*Real.pi*t))⁻¹ *
        Real.exp (-(z-x)^2/(4*s)+(-(y-z)^2/(4*t))) := by rw [mul_inv,Real.exp_add]; ring
    _ = _ := by rw [hn,he,mul_inv,Real.exp_add]; ring

lemma heatKernel_bridge {d:ℕ} (s t:ℝ) (x y z:HeatSpace d) (hs:0<s) (ht:0<t) :
    heatKernel d s x z*heatKernel d t z y=
      heatKernel d (s+t) x y*heatKernel d (s*t/(s+t)) (fun i=>(t*x i+s*y i)/(s+t)) z := by
  unfold heatKernel
  rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  exact heat1_bridge _ _ _ _ _ hs ht

def heatDensity {d:ℕ} (t:ℝ) (x y:HeatSpace d) : ℝ≥0∞ :=
  ENNReal.ofReal (heatKernel d t x y)

lemma heatDensity_measurable {d:ℕ} :
    Measurable (fun z:ℝ×HeatSpace d×HeatSpace d=>heatDensity z.1 z.2.1 z.2.2) :=
  heatKernel_measurable.ennreal_ofReal

lemma heatDensity_fixed_measurable {d:ℕ} (t:ℝ) :
    Measurable (fun z:HeatSpace d×HeatSpace d=>heatDensity t z.1 z.2) := by
  unfold heatDensity heatKernel heat1
  fun_prop

lemma heatDensity_section_measurable {d:ℕ} (t:ℝ) (x:HeatSpace d) :
    Measurable (heatDensity t x) := by
  unfold heatDensity heatKernel heat1
  fun_prop

lemma heatDensity_mass {d:ℕ} (t:ℝ) (x:HeatSpace d) (ht:0<t) :
    ∫⁻ y,heatDensity t x y=1 := by
  unfold heatDensity
  rw [← ofReal_integral_eq_lintegral_ofReal (heatKernel_integrable t x ht)
    (Eventually.of_forall fun y=>heatKernel_nonneg t x y),heatKernel_mass t x ht,ENNReal.ofReal_one]

lemma heatDensity_symm {d:ℕ} (t:ℝ) (x y:HeatSpace d) :
    heatDensity t x y=heatDensity t y x := congrArg ENNReal.ofReal (heatKernel_symm t x y)

lemma heatDensity_comp {d:ℕ} (s t:ℝ) (x y:HeatSpace d) (hs:0<s) (ht:0<t) :
    ∫⁻ z,heatDensity s x z*heatDensity t z y=heatDensity (s+t) x y := by
  have he (z:HeatSpace d) : heatDensity s x z*heatDensity t z y=
      heatDensity (s+t) x y*heatDensity (s*t/(s+t)) (fun i=>(t*x i+s*y i)/(s+t)) z := by
    unfold heatDensity
    rw [← ENNReal.ofReal_mul (heatKernel_nonneg _ _ _),heatKernel_bridge _ _ _ _ _ hs ht,
      ENNReal.ofReal_mul (heatKernel_nonneg _ _ _)]
  simp_rw [he]
  rw [lintegral_const_mul _ (heatDensity_section_measurable _ _),heatDensity_mass _ _ (by positivity),mul_one]

lemma heatPos_zero {d:ℕ} (g:HeatSpace d→ℝ≥0∞) : heatPos 0 g=g := by
  funext x
  rw [heatPos,if_pos rfl]

lemma heatPos_measurable {d:ℕ} (t:ℝ) {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g) :
    Measurable (heatPos t g) := by
  by_cases ht:t=0
  · subst t
    rw [heatPos_zero]; exact hg
  · unfold heatPos
    simp only [if_neg ht]
    exact ((heatDensity_fixed_measurable t).mul (hg.comp measurable_snd)).lintegral_prod_right'

lemma heatPos_joint_measurable {d:ℕ} {g:ℝ×HeatSpace d→ℝ≥0∞} (hg:Measurable g) :
    Measurable (fun tx:ℝ×HeatSpace d=>heatPos tx.1 (fun y=>g (tx.1,y)) tx.2) := by
  unfold heatPos
  apply Measurable.ite
  · exact measurableSet_eq_fun measurable_fst measurable_const
  · exact hg
  · have h1 : Measurable (fun z:(ℝ×HeatSpace d)×HeatSpace d=>(z.1.1,z.1.2,z.2)) :=
      (measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have h2 : Measurable (fun z:(ℝ×HeatSpace d)×HeatSpace d=>(z.1.1,z.2)) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    have h : Measurable (fun z:(ℝ×HeatSpace d)×HeatSpace d=>heatDensity z.1.1 z.1.2 z.2*g (z.1.1,z.2)) :=
      ((heatDensity_measurable (d:=d)).comp h1).mul (hg.comp h2)
    exact h.lintegral_prod_right'

lemma heatPos_preserves_mass {d:ℕ} (t:ℝ) (ht:0≤t) {g:HeatSpace d→ℝ≥0∞}
    (hg:Measurable g) : ∫⁻ x,heatPos t g x=∫⁻ x,g x := by
  by_cases h:t=0
  · subst t; rw [heatPos_zero]
  have hs:0<t:=lt_of_le_of_ne ht (Ne.symm h)
  unfold heatPos
  simp only [if_neg h]
  change (∫⁻ x,∫⁻ y,heatDensity t x y*g y)=_
  rw [lintegral_lintegral_swap ((heatDensity_fixed_measurable t).mul (hg.comp measurable_snd)).aemeasurable]
  apply lintegral_congr
  intro y
  simp_rw [heatDensity_symm t _ y]
  rw [lintegral_mul_const _ (heatDensity_section_measurable _ _),heatDensity_mass _ _ hs,one_mul]

/-- Tonelli + exact Gaussian transition bridge prove the actual heat
semigroup identity for all nonnegative measurable data, even infinite. -/
theorem heatPos_semigroup {d:ℕ} (s t:ℝ) (hs:0≤s) (ht:0≤t)
    {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g) (x:HeatSpace d) :
    heatPos s (heatPos t g) x=heatPos (s+t) g x := by
  by_cases h0:s=0
  · subst s; rw [heatPos_zero,zero_add]
  by_cases h1:t=0
  · subst t; rw [heatPos_zero,add_zero]
  have hsp:0<s:=lt_of_le_of_ne hs (Ne.symm h0)
  have htp:0<t:=lt_of_le_of_ne ht (Ne.symm h1)
  have hst:s+t≠0:=ne_of_gt (by positivity)
  unfold heatPos
  simp only [if_neg h0,if_neg h1,if_neg hst]
  change (∫⁻ z,heatDensity s x z*(∫⁻ y,heatDensity t z y*g y))=_
  have he (z:HeatSpace d) : heatDensity s x z*(∫⁻ y,heatDensity t z y*g y)=
      ∫⁻ y,(heatDensity s x z*heatDensity t z y)*g y := by
    calc
      _ = ∫⁻ y,heatDensity s x z*(heatDensity t z y*g y) := (lintegral_const_mul _ ((heatDensity_section_measurable _ _).mul hg)).symm
      _ = _ := by simp_rw [mul_assoc]
  simp_rw [he]
  have hh : Measurable (fun z:HeatSpace d×HeatSpace d=>(heatDensity s x z.1*heatDensity t z.1 z.2)*g z.2) :=
    (((heatDensity_section_measurable _ _).comp measurable_fst).mul (heatDensity_fixed_measurable _)).mul (hg.comp measurable_snd)
  rw [lintegral_lintegral_swap hh.aemeasurable]
  apply lintegral_congr
  intro y
  have hm : Measurable (fun z:HeatSpace d=>heatDensity t z y) := by
    simp_rw [heatDensity_symm t _ y]
    exact heatDensity_section_measurable t y
  calc
    _ = (∫⁻ z,heatDensity s x z*heatDensity t z y)*g y := lintegral_mul_const _ ((heatDensity_section_measurable s x).mul hm)
    _ = _ := by rw [heatDensity_comp _ _ _ _ hsp htp]; rfl

/-- Actual reversible heat identity on nonnegative functions, integrated
against Lebesgue measure; this is the exact finite Rota law ingredient. -/
theorem heatPos_reversible {d:ℕ} (t:ℝ) {g h:HeatSpace d→ℝ≥0∞}
    (hg:Measurable g) (hh:Measurable h) :
    ∫⁻ x,g x*heatPos t h x=∫⁻ x,h x*heatPos t g x := by
  by_cases ht:t=0
  · subst t; rw [heatPos_zero,heatPos_zero]; simp_rw [mul_comm]
  unfold heatPos
  simp only [if_neg ht]
  change (∫⁻ x,g x*(∫⁻ y,heatDensity t x y*h y))=_
  have he (x:HeatSpace d) : g x*(∫⁻ y,heatDensity t x y*h y)=
      ∫⁻ y,g x*(heatDensity t x y*h y) := by
    exact (lintegral_const_mul _ ((heatDensity_section_measurable _ _).mul hh)).symm
  simp_rw [he]
  rw [lintegral_lintegral_swap ((hg.comp measurable_fst).mul
    ((heatDensity_fixed_measurable _).mul (hh.comp measurable_snd))).aemeasurable]
  apply lintegral_congr
  intro y
  have he' (x:HeatSpace d) : g x*(heatDensity t x y*h y)=h y*(heatDensity t y x*g x) := by
    rw [heatDensity_symm t x y]; ring
  simp_rw [he']
  exact lintegral_const_mul _ ((heatDensity_section_measurable _ _).mul hg)

end
end R245
namespace R245
open MeasureTheory Set Filter Finset Complex ProbabilityTheory
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2000000

def coordLine {d:ℕ} (x:HeatSpace d) (i:Fin d) (h:ℝ) : HeatSpace d :=
  fun j=>x j+if j=i then h else 0

@[simp] lemma coordLine_same {d:ℕ} (x:HeatSpace d) (i:Fin d) (h:ℝ) :
    coordLine x i h i=x i+h := by simp [coordLine]

@[simp] lemma coordLine_zero {d:ℕ} (x:HeatSpace d) (i:Fin d) :
    coordLine x i 0=x := by ext j; simp [coordLine]

lemma coord_radius_deriv {d:ℕ} (x y:HeatSpace d) (i:Fin d) (h:ℝ) :
    HasDerivAt (fun h=>radiusSq (y-coordLine x i h))
      (-2*(y i-(x i+h))) h := by
  unfold radiusSq coordLine
  have hd (j:Fin d) : HasDerivAt (fun h=>(y j-(x j+if j=i then h else 0))^2)
      (if j=i then -2*(y i-(x i+h)) else 0) h := by
    by_cases hj:j=i
    · subst j
      simp only [if_true]
      have H := ((hasDerivAt_const h (y i)).sub ((hasDerivAt_const h (x i)).add (hasDerivAt_id h))).pow 2
      convert H using 1
      simp only [id_eq]; ring
    · simpa [hj] using hasDerivAt_const h ((y j-(x j+0))^2)
  have H := HasDerivAt.sum (u:=Finset.univ) (fun j _=>hd j)
  convert H using 1
  simp

/-- Exact derivative of actual Euclidean heat kernel along a coordinate. -/
theorem heatKernel_coord_deriv {d:ℕ} (t:ℝ) (ht:0<t) (x y:HeatSpace d) (i:Fin d) (h:ℝ) :
    HasDerivAt (fun h=>heatKernel d t (coordLine x i h) y)
      ((y i-(x i+h))/(2*t)*heatKernel d t (coordLine x i h) y) h := by
  simp_rw [heatKernel_exp t _ _ ht]
  have H := (((coord_radius_deriv x y i h).neg.div_const (4*t)).exp.const_mul
    ((4*Real.pi*t)^(-(d:ℝ)/2)))
  convert H using 1
  field_simp [ne_of_gt ht]
  ring

lemma heatKernel_upper {d:ℕ} (t:ℝ) (ht:0<t) (x y:HeatSpace d) :
    heatKernel d t x y ≤ (4*Real.pi*t)^(-(d:ℝ)/2) := by
  rw [heatKernel_exp t _ _ ht]
  have h : -radiusSq (y-x)/(4*t)≤0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (radiusSq_nonneg _)) (by positivity)
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr h)

lemma coord_sq_le_radius {d:ℕ} (x:HeatSpace d) (i:Fin d) : x i^2≤radiusSq x := by
  exact Finset.single_le_sum (fun j _=>sq_nonneg (x j)) (Finset.mem_univ i)

lemma scalar_weighted_abs (t a:ℝ) (ht:0<t) :
    |a| *Real.exp (-a^2/(4*t)) ≤ 1+4*t := by
  have ha:|a|≤1+a^2:=by
    have h:=sq_nonneg (|a|-1/2)
    nlinarith [sq_abs a]
  have h0:0≤a^2/(4*t):=by positivity
  have he : a^2/(4*t)≤Real.exp (a^2/(4*t)) := (le_add_of_nonneg_right (by norm_num : 0≤(1:ℝ))).trans (Real.add_one_le_exp _)
  have hmul := mul_le_mul_of_nonneg_right he (Real.exp_pos (-a^2/(4*t))).le
  rw [← Real.exp_add,show a^2/(4*t)+(-a^2/(4*t))=0 by ring,Real.exp_zero] at hmul
  have hb : a^2*Real.exp (-a^2/(4*t))≤4*t := by
    have := mul_le_mul_of_nonneg_left hmul (by positivity : 0≤4*t)
    convert this using 1 <;> field_simp [ne_of_gt ht] <;> ring
  calc
    _ ≤ (1+a^2)*Real.exp (-a^2/(4*t)) := mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le
    _ = Real.exp (-a^2/(4*t))+a^2*Real.exp (-a^2/(4*t)) := by ring
    _ ≤ _ := add_le_add (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg a)) (by positivity))) hb

lemma heatKernel_coord_bound {d:ℕ} (t:ℝ) (ht:0<t) (x y:HeatSpace d) (i:Fin d) :
    |(y i-x i)/(2*t)*heatKernel d t x y|≤
      (4*Real.pi*t)^(-(d:ℝ)/2)*((1+4*t)/(2*t)) := by
  rw [heatKernel_exp t _ _ ht,abs_mul,abs_div,abs_of_pos (by positivity : 0<2*t),
    abs_mul,abs_of_nonneg (by positivity : 0≤(4*Real.pi*t)^(-(d:ℝ)/2)),abs_of_pos (Real.exp_pos _)]
  have hr : -(radiusSq (y-x))/(4*t)≤-(y i-x i)^2/(4*t) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hs := coord_sq_le_radius (y-x) i
    change (y i-x i)^2≤radiusSq (y-x) at hs
    linarith
  have he := Real.exp_le_exp.mpr hr
  calc
    _ = (4*Real.pi*t)^(-(d:ℝ)/2)/(2*t) * (|y i-x i| *Real.exp (-radiusSq (y-x)/(4*t))) := by ring
    _ ≤ (4*Real.pi*t)^(-(d:ℝ)/2)/(2*t) * (|y i-x i| *Real.exp (-(y i-x i)^2/(4*t))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (abs_nonneg _)) (by positivity)
    _ ≤ (4*Real.pi*t)^(-(d:ℝ)/2)/(2*t)*(1+4*t) :=
      mul_le_mul_of_nonneg_left (scalar_weighted_abs t _ ht) (by positivity)
    _ = _ := by ring

/-- The formula used in actualQ is exactly the spatial derivative of
the true heat convolution for every integrable complex datum. -/
theorem heatP_actual_coord_deriv {d:ℕ} (t:ℝ) (ht:0<t) {f:HeatSpace d→ℂ}
    (hf:Integrable f) (x:HeatSpace d) (i:Fin d) :
    HasDerivAt (fun h=>heatP t f (coordLine x i h)) (heatGrad t f i x) 0 := by
  let C:=(4*Real.pi*t)^(-(d:ℝ)/2)
  let B:=C*((1+4*t)/(2*t))
  let F : ℝ→HeatSpace d→ℂ := fun h y=>(heatKernel d t (coordLine x i h) y:ℂ)*f y
  let F' : ℝ→HeatSpace d→ℂ := fun h y=>(((y i-(x i+h))/(2*t)*heatKernel d t (coordLine x i h) y:ℝ):ℂ)*f y
  have hK (h:ℝ) : Measurable (heatKernel d t (coordLine x i h)) := by
    unfold heatKernel heat1
    fun_prop
  have hFm (h:ℝ) : AEStronglyMeasurable (F h) := by
    dsimp [F]
    exact ((Complex.continuous_ofReal.measurable.comp (hK h)).aestronglyMeasurable).mul hf.aestronglyMeasurable
  have hF' (h:ℝ) : AEStronglyMeasurable (F' h) := by
    dsimp [F']
    exact ((Complex.continuous_ofReal.measurable.comp (show Measurable (fun y:HeatSpace d=>(y i-(x i+h))/(2*t)*heatKernel d t (coordLine x i h) y) from
      (((measurable_pi_apply i).sub_const (x i+h)).div_const (2*t)).mul
        (hK h))).aestronglyMeasurable).mul hf.aestronglyMeasurable
  have hFi : Integrable (F 0) := by
    apply (hf.norm.const_mul C).mono' (hFm 0)
    filter_upwards with y
    dsimp [F]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (heatKernel_nonneg _ _ _)]
    exact mul_le_mul_of_nonneg_right (heatKernel_upper t ht _ _) (norm_nonneg _)
  have hB : ∀ᵐ y:HeatSpace d ∂volume,∀ h∈Metric.ball (0:ℝ) 1,‖F' h y‖≤B*‖f y‖ := by
    filter_upwards with y h _
    dsimp [F']
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,← coordLine_same x i h]
    exact mul_le_mul_of_nonneg_right (heatKernel_coord_bound t ht _ _ _) (norm_nonneg _)
  have hD : ∀ᵐ y:HeatSpace d ∂volume,∀ h∈Metric.ball (0:ℝ) 1,HasDerivAt (fun h=>F h y) (F' h y) h := by
    filter_upwards with y h _
    exact ((heatKernel_coord_deriv t ht x y i h).ofReal_comp).mul_const (f y)
  obtain ⟨_,h⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=F') (x₀:=0)
    (bound:=fun y=>B*‖f y‖) zero_lt_one
    (Eventually.of_forall hFm) hFi (hF' 0) hB (hf.norm.const_mul B) hD
  have he : (fun h=>heatP t f (coordLine x i h))=(fun h=>∫ y,F h y) := by
    funext h
    simp [heatP,ne_of_gt ht,F]
  rw [he]
  convert h using 1
  simp [heatGrad,F']

end
end R245
namespace R245
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal NNReal Topology Classical FourierTransform RealInnerProductSpace SchwartzMap
noncomputable section
set_option maxHeartbeats 1800000

section V
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

lemma heat_fourier_bilinear {f g:V→ℂ} (hf:Integrable f) (hg:Integrable g) :
    (∫ ξ,𝓕 f ξ*g ξ)=∫ x,f x*𝓕 g x := by
  have he : (innerₗ V).flip=innerₗ V := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    exact real_inner_comm x y
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L:=innerₗ V) Real.continuous_fourierChar continuous_inner hf hg
  simpa [Real.fourierIntegral,he,smul_eq_mul] using h

lemma heat_fourier_conj_inverse (g:V→ℂ) (x:V) :
    𝓕 (fun ξ=>star (g ξ)) x=star (𝓕⁻ g x) := by
  rw [Real.fourierIntegral_eq',Real.fourierIntegralInv_eq']
  change (∫ ξ,Complex.exp (↑(-2*Real.pi*⟪ξ,x⟫)*Complex.I) • star (g ξ))=
    (starRingEnd ℂ) (∫ ξ,Complex.exp (↑(2*Real.pi*⟪ξ,x⟫)*Complex.I) • g ξ)
  rw [← integral_conj]
  congr 1
  funext ξ
  simp [smul_eq_mul,← Complex.exp_conj,Complex.conj_I,map_ofNat]

/-- Parseval on the actual integrable Fourier inversion domain. No
abstract Fourier isometry or stipulated L² identification. -/
theorem heat_fourier_parseval {f:V→ℂ} (hf:Integrable f) (hcont:Continuous f)
    (hF:Integrable (𝓕 f)) :
    (∫ ξ,𝓕 f ξ*star (𝓕 f ξ))=∫ x,f x*star (f x) := by
  have hc : Integrable (fun x=>star (𝓕 f x)) :=
    (hF.norm).mono' (by
      have h : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf
      exact h.star.aestronglyMeasurable) (by filter_upwards; simp)
  rw [heat_fourier_bilinear hf hc]
  congr 1
  funext x
  rw [heat_fourier_conj_inverse,Continuous.fourier_inversion hcont hf hF]

lemma heat_fourier_bound (f:V→ℂ) (x:V) :
    ‖𝓕 f x‖≤∫ y,‖f y‖ := by
  rw [Real.fourierIntegral_eq']
  apply le_trans (norm_integral_le_integral_norm _)
  apply le_of_eq
  congr 1
  funext y
  rw [norm_smul,Complex.norm_exp]
  simp

lemma heat_inverse_bound (f:V→ℂ) (x:V) :
    ‖𝓕⁻ f x‖≤∫ y,‖f y‖ := by
  rw [Real.fourierIntegralInv_eq']
  apply le_trans (norm_integral_le_integral_norm _)
  apply le_of_eq
  congr 1
  funext y
  rw [norm_smul,Complex.norm_exp]
  simp

lemma heat_norm_square_integrable {f:V→ℂ} (hf:Integrable f)
    (C:ℝ) (hC:∀ x,‖f x‖≤C) : Integrable (fun x=>‖f x‖^2) := by
  apply (hf.norm.const_mul C).mono' (hf.aestronglyMeasurable.norm.pow 2)
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),pow_two]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

lemma heat_fourier_energy {f:V→ℂ} (hf:Integrable f) (hcont:Continuous f)
    (hF:Integrable (𝓕 f)) (C:ℝ) (hC:∀ x,‖f x‖≤C) :
    (∫⁻ ξ,‖𝓕 f ξ‖ₑ^2)=∫⁻ x,‖f x‖ₑ^2 := by
  have h1 := heat_fourier_parseval hf hcont hF
  simp_rw [show ∀ z:ℂ,z*star z=((‖z‖^2:ℝ):ℂ) by
    intro z; rw [Complex.ofReal_pow]; exact Complex.mul_conj' z] at h1
  have hr:=congrArg Complex.re h1
  simp_rw [integral_complex_ofReal,Complex.ofReal_re] at hr
  have hE (g:V→ℂ) (hg:Integrable g) (C:ℝ) (hC:∀ x,‖g x‖≤C) :
      (∫⁻ x,‖g x‖ₑ^2)=ENNReal.ofReal (∫ x,‖g x‖^2) := by
    rw [ofReal_integral_eq_lintegral_ofReal (heat_norm_square_integrable hg C hC)
      (Eventually.of_forall fun x=>sq_nonneg _)]
    congr 1
    funext x
    rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]
  rw [hE _ hF _ (heat_fourier_bound f),hE _ hf C hC,hr]

/-- Inverse Parseval with the same genuine Lebesgue Fourier measure. -/
theorem heat_inverse_energy {g:V→ℂ} (hg:Integrable g) (hcont:Continuous g)
    (hF:Integrable (𝓕⁻ g)) (C:ℝ) (hC:∀ x,‖g x‖≤C) :
    (∫⁻ x,‖𝓕⁻ g x‖ₑ^2)=∫⁻ ξ,‖g ξ‖ₑ^2 := by
  have he (x:V) : 𝓕 g x=𝓕⁻ g (-x) := by
    rw [Real.fourierIntegralInv_eq_fourierIntegral_neg,neg_neg]
  have hF' : Integrable (𝓕 g) := by
    rw [show 𝓕 g=(fun x=>𝓕⁻ g (-x)) from funext he]
    exact hF.comp_neg
  have h:=heat_fourier_energy hg hcont hF' C hC
  simp_rw [he] at h
  have hh := (Measure.measurePreserving_neg (volume : Measure V)).lintegral_comp_emb (MeasurableEquiv.neg V).measurableEmbedding (fun x=>‖𝓕⁻ g x‖ₑ^2)
  exact hh.symm.trans h

end V

end
end R245
namespace R245
open MeasureTheory Set Filter Finset Complex ProbabilityTheory
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2000000

def heatDK {d:ℕ} (t:ℝ) (i:Fin d) (x y:HeatSpace d) : ℝ :=
  ((y i-x i)/(2*t))*heatKernel d t x y

lemma heatDK_measurable {d:ℕ} (i:Fin d) :
    Measurable (fun z:ℝ×HeatSpace d×HeatSpace d=>heatDK z.1 i z.2.1 z.2.2) := by
  unfold heatDK heatKernel heat1
  fun_prop

lemma bridge_moment1 {d:ℕ} (t:ℝ) (x:HeatSpace d) (i:Fin d) (ht:0<t) :
    ∫ y:HeatSpace d,y i*heatKernel d t x y=x i := by
  have he (y:HeatSpace d) : y i*heatKernel d t x y=∏ j,if j=i then y j*heat1 t (x j) (y j)
      else heat1 t (x j) (y j) := by
    rw [heatKernel,product_single_factor i]
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj:j=i
    · subst j; simp
    · simp [hj]
  simp_rw [he]
  rw [integral_fintype_prod_volume_eq_prod (Fin d) (fun j z=>if j=i then z*heat1 t (x j) z else heat1 t (x j) z)]
  have he' (j:Fin d) : (∫ z:ℝ,if j=i then z*heat1 t (x j) z else heat1 t (x j) z)=if j=i then x i else 1 := by
    by_cases hj:j=i
    · subst j
      simp only [if_true]
      convert heat1_gauss_moment_one t 0 (x i) ht (by norm_num) using 1 <;> simp [mul_comm]
    · simp [hj,heat1_mass t _ ht]
  simp_rw [he']
  simp

lemma bridge_moment2 {d:ℕ} (t:ℝ) (x:HeatSpace d) (i:Fin d) (ht:0<t) :
    ∫ y:HeatSpace d,(y i)^2*heatKernel d t x y=(x i)^2+2*t := by
  convert heat_gauss_moment_coord t 0 x i ht (by norm_num) using 1
  · simp
  · simp [gaussMass,gaussMass1]

lemma bridge_moment1_integrable {d:ℕ} (t:ℝ) (x:HeatSpace d) (i:Fin d) (ht:0<t) :
    Integrable (fun y:HeatSpace d=>y i*heatKernel d t x y) := by
  have he (y:HeatSpace d) : y i*heatKernel d t x y=∏ j,if j=i then y j*heat1 t (x j) (y j)
      else heat1 t (x j) (y j) := by
    rw [heatKernel,product_single_factor i]
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj:j=i
    · subst j; simp
    · simp [hj]
  simp_rw [he]
  apply Integrable.fin_nat_prod (f:=fun j z=>if j=i then z*heat1 t (x j) z else heat1 t (x j) z)
  intro j
  by_cases hj:j=i
  · subst j
    simpa [mul_comm] using heat1_gauss_poly_integrable t 0 (x i) ht (by norm_num) 1
  · simpa [hj] using heat1_integrable t (x j) ht

lemma bridge_moment2_integrable {d:ℕ} (t:ℝ) (x:HeatSpace d) (i:Fin d) (ht:0<t) :
    Integrable (fun y:HeatSpace d=>(y i)^2*heatKernel d t x y) := by
  simpa using heat_gauss_moment_coord_integrable t 0 x i ht (by norm_num)

lemma bridge_linear_product {d:ℕ} (t a b:ℝ) (x:HeatSpace d) (i:Fin d) (ht:0<t) :
    ∫ y:HeatSpace d,(a-y i)*(b-y i)*heatKernel d t x y=
      (a-x i)*(b-x i)+2*t := by
  have he (y:HeatSpace d) : (a-y i)*(b-y i)*heatKernel d t x y=
      (y i)^2*heatKernel d t x y-(a+b)*(y i*heatKernel d t x y)+a*b*heatKernel d t x y := by ring
  simp_rw [he]
  let F : HeatSpace d→ℝ := fun y=>(y i)^2*heatKernel d t x y
  let G : HeatSpace d→ℝ := fun y=>(a+b)*(y i*heatKernel d t x y)
  let H : HeatSpace d→ℝ := fun y=>a*b*heatKernel d t x y
  have hF : Integrable F := bridge_moment2_integrable t x i ht
  have hG : Integrable G := (bridge_moment1_integrable t x i ht).const_mul _
  have hH : Integrable H := (heatKernel_integrable t x ht).const_mul _
  change (∫ y,F y-G y+H y)=_
  calc
    _ = (∫ y,(F-G) y+H y) := rfl
    _ = (∫ y,(F-G) y)+(∫ y,H y) := integral_add (hF.sub hG) hH
    _ = (∫ y,F y)-(∫ y,G y)+(∫ y,H y) := by rw [show (∫ y,(F-G) y)=(∫ y,F y-G y) from rfl,integral_sub hF hG]
    _ = _ := by
      dsimp [F,G,H]
      rw [integral_const_mul,integral_const_mul,bridge_moment2 t x i ht,bridge_moment1 t x i ht,heatKernel_mass t x ht]
      ring

/-- Actual two-gradient heat kernel product after integrating the
intermediate Euclidean point. No operator energy premise. -/
theorem heatDK_cross_integral {d:ℕ} (t:ℝ) (ht:0<t) (y z:HeatSpace d) (i:Fin d) :
    ∫ x,heatDK t i x y*heatDK t i x z=
      (1/(4*t)-(y i-z i)^2/(16*t^2))*heatKernel d (2*t) y z := by
  let m : HeatSpace d := fun j=>(y j+z j)/2
  have hb (x:HeatSpace d) : heatKernel d t x y*heatKernel d t x z=
      heatKernel d (2*t) y z*heatKernel d (t/2) m x := by
    rw [heatKernel_symm t x y,heatKernel_bridge t t _ _ _ ht ht]
    have he : (fun j:Fin d=>(t*y j+t*z j)/(t+t))=m := by
      funext j
      dsimp [m]
      field_simp [ne_of_gt ht]; ring
    rw [he,show t+t=2*t by ring,show t*t/(2*t)=t/2 by field_simp [ne_of_gt ht];ring]
  have he (x:HeatSpace d) : heatDK t i x y*heatDK t i x z=
      (heatKernel d (2*t) y z/(4*t^2))*((y i-x i)*(z i-x i)*heatKernel d (t/2) m x) := by
    unfold heatDK
    calc
      _ = ((y i-x i)*(z i-x i)/(4*t^2))*(heatKernel d t x y*heatKernel d t x z) := by ring
      _ = _ := by rw [hb]; ring
  simp_rw [he]
  rw [integral_const_mul,bridge_linear_product _ _ _ _ _ (by positivity)]
  dsimp [m]
  field_simp [ne_of_gt ht]
  ring

/-- Fundamental heat-energy kernel identity as a genuine time
derivative of the actual normalized convolution kernel. -/
theorem heatKernel_twotime_deriv {d:ℕ} (t:ℝ) (ht:0<t) (y z:HeatSpace d) :
    HasDerivAt (fun t=>heatKernel d (2*t) y z)
      ((-(d:ℝ)/(2*t)+radiusSq (z-y)/(8*t^2))*heatKernel d (2*t) y z) t := by
  have htN : ∀ᶠ u:ℝ in 𝓝 t, 0<u := Ioi_mem_nhds ht
  have he : (fun t:ℝ=>heatKernel d (2*t) y z) =ᶠ[𝓝 t]
      (fun t:ℝ=>(8*Real.pi*t)^(-(d:ℝ)/2)*Real.exp (-radiusSq (z-y)/(8*t))) := by
    filter_upwards [htN] with u hu
    rw [heatKernel_exp _ _ _ (by positivity)]
    congr 1 <;> ring_nf
  have hA : HasDerivAt (fun u:ℝ=>8*Real.pi*u) (8*Real.pi) t := by
    simpa [id_eq] using (hasDerivAt_id t).const_mul (8*Real.pi)
  have hB:=hA.rpow_const (p:=-(d:ℝ)/2) (Or.inl (by positivity : 8*Real.pi*t≠0))
  have hD := (((hasDerivAt_const t (-radiusSq (z-y))).div ((hasDerivAt_id t).const_mul (8:ℝ))
    (by positivity : (8:ℝ)*id t≠0)).exp)
  have H:=hB.mul hD
  apply (H.congr_of_eventuallyEq he).congr_deriv
  rw [heatKernel_exp _ _ _ (by positivity)]
  have hb:0<8*Real.pi*t:=by positivity
  rw [show 4*Real.pi*(2*t)=8*Real.pi*t by ring,
    show 4*(2*t)=8*t by ring]
  simp only [id_eq] at *
  rw [show -(d:ℝ)/2-1= -(d:ℝ)/2 + (-1:ℝ) by ring,
    Real.rpow_add hb,Real.rpow_neg_one]
  field_simp [ne_of_gt ht,ne_of_gt Real.pi_pos]
  ring

end
end R245
namespace R245
open MeasureTheory Set Filter Finset Complex ProbabilityTheory
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1200000

def heatProbability {d:ℕ} (t:ℝ) (x:HeatSpace d) : Measure (HeatSpace d) :=
  volume.withDensity (heatDensity t x)

lemma heatProbability_isProbability {d:ℕ} (t:ℝ) (x:HeatSpace d) (ht:0<t) :
    IsProbabilityMeasure (heatProbability t x) := by
  constructor
  rw [heatProbability,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,heatDensity_mass _ _ ht]

lemma heatPos_prob_integral {d:ℕ} (t:ℝ) (ht:0<t) {g:HeatSpace d→ℝ≥0∞}
    (hg:Measurable g) (x:HeatSpace d) :
    heatPos t g x=∫⁻ y,g y ∂heatProbability t x := by
  rw [heatProbability,lintegral_withDensity_eq_lintegral_mul _ (heatDensity_section_measurable t x) hg]
  simp only [heatPos,if_neg (ne_of_gt ht)]
  rfl

/-- Jensen from the actual probability heat kernel and Hölder, valid
without any integrability/finiteness hypothesis on the input. -/
theorem heatPos_jensen {d:ℕ} (t r:ℝ) (ht:0≤t) (hr:1<r)
    {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g) (x:HeatSpace d) :
    heatPos t g x ^ r ≤ heatPos t (fun y=>g y^r) x := by
  by_cases hz:t=0
  · subst t; rw [heatPos_zero,heatPos_zero]
  have htp:0<t:=lt_of_le_of_ne ht (Ne.symm hz)
  let μ:=heatProbability t x
  letI : IsProbabilityMeasure μ := heatProbability_isProbability t x htp
  have hc := Real.HolderConjugate.conjExponent hr
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hc hg.aemeasurable
    (g:=fun _=>1) measurable_const.aemeasurable
  simp only [Pi.mul_apply,mul_one,ENNReal.one_rpow,lintegral_const,measure_univ,mul_one] at h
  have hh:=ENNReal.rpow_le_rpow h (by linarith : 0≤r)
  rw [← ENNReal.rpow_mul,show 1/r*r=1 by field_simp [ne_of_gt (by linarith : 0<r)],ENNReal.rpow_one] at hh
  rw [heatPos_prob_integral t htp hg x,heatPos_prob_integral t htp (hg.pow_const _) x]
  exact hh

theorem heatPos_contracts_energy {d:ℕ} (t r:ℝ) (ht:0≤t) (hr:1<r)
    {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g) :
    ∫⁻ x,heatPos t g x^r ≤ ∫⁻ x,g x^r := by
  calc
    _ ≤ ∫⁻ x,heatPos t (fun y=>g y^r) x :=
      lintegral_mono (fun x=>heatPos_jensen t r ht hr hg x)
    _ = _ := heatPos_preserves_mass t ht (hg.pow_const _)

lemma heatPos_mono {d:ℕ} (t:ℝ) {g h:HeatSpace d→ℝ≥0∞} (hle:∀ x,g x≤h x) (x:HeatSpace d) :
    heatPos t g x≤heatPos t h x := by
  by_cases ht:t=0
  · subst t; rw [heatPos_zero,heatPos_zero]; exact hle x
  unfold heatPos
  simp only [if_neg ht]
  exact lintegral_mono (fun y=>mul_le_mul_left' (hle y) _)

lemma heatPos_const_mul {d:ℕ} (t:ℝ) (c:ℝ≥0∞) {g:HeatSpace d→ℝ≥0∞}
    (hg:Measurable g) (x:HeatSpace d) :
    heatPos t (fun y=>c*g y) x=c*heatPos t g x := by
  by_cases ht:t=0
  · subst t; rw [heatPos_zero,heatPos_zero]
  unfold heatPos
  simp only [if_neg ht]
  change (∫⁻ y,heatDensity t x y*(c*g y))=c*(∫⁻ y,heatDensity t x y*g y)
  simp_rw [show ∀ y:HeatSpace d,heatDensity t x y*(c*g y)=c*(heatDensity t x y*g y) by intro y; ac_rfl]
  exact lintegral_const_mul _ ((heatDensity_section_measurable t x).mul hg)

lemma heatPos_ae_congr {d:ℕ} (t:ℝ) (ht:0<t) {g h:HeatSpace d→ℝ≥0∞}
    (he:g=ᵐ[volume]h) (x:HeatSpace d) : heatPos t g x=heatPos t h x := by
  unfold heatPos
  rw [if_neg (ne_of_gt ht),if_neg (ne_of_gt ht)]
  apply lintegral_congr_ae
  filter_upwards [he] with y hy using by rw [hy]

end
end R245
#print axioms R245.heatPos_semigroup
#print axioms R245.heatPos_reversible
#print axioms R245.heatP_actual_coord_deriv
#print axioms R245.heatDK_cross_integral
#print axioms R245.heatKernel_twotime_deriv
#print axioms R245.heatPos_jensen
