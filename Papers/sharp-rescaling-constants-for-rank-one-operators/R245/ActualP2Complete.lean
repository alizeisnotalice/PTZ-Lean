import R245.ActualCore
namespace R245
open MeasureTheory Set Filter Finset Complex ProbabilityTheory
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1200000

lemma heatGrad_joint_measurable {d:ℕ} (i:Fin d) {f:HeatSpace d→ℂ} (hf:Measurable f) :
    Measurable (fun tx:ℝ×HeatSpace d=>heatGrad tx.1 f i tx.2) := by
  let F: (ℝ×HeatSpace d)×HeatSpace d→ℂ := fun z=>(heatDK z.1.1 i z.1.2 z.2:ℂ)*f z.2
  have hm : Measurable F := by
    have h1 : Measurable (fun z:(ℝ×HeatSpace d)×HeatSpace d=>(z.1.1,z.1.2,z.2)) :=
      (measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    exact (Complex.continuous_ofReal.measurable.comp ((heatDK_measurable i).comp h1)).mul (hf.comp measurable_snd)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

lemma heatGradSq_joint_measurable {d:ℕ} {f:HeatSpace d→ℂ} (hf:Measurable f) :
    Measurable (fun tx:ℝ×HeatSpace d=>heatGradSq tx.1 f tx.2) := by
  unfold heatGradSq
  exact Finset.measurable_sum _ fun i _=>(heatGrad_joint_measurable i hf).norm.pow_const 2

lemma heatP_joint_measurable {d:ℕ} {f:HeatSpace d→ℂ} (hf:Measurable f) :
    Measurable (fun tx:ℝ×HeatSpace d=>heatP tx.1 f tx.2) := by
  unfold heatP
  apply Measurable.ite
  · exact measurableSet_eq_fun measurable_fst measurable_const
  · exact hf.comp measurable_snd
  · let F: (ℝ×HeatSpace d)×HeatSpace d→ℂ := fun z=>(heatKernel d z.1.1 z.1.2 z.2:ℂ)*f z.2
    have hm : Measurable F := by
      have h1 : Measurable (fun z:(ℝ×HeatSpace d)×HeatSpace d=>(z.1.1,z.1.2,z.2)) :=
        (measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
      exact (Complex.continuous_ofReal.measurable.comp ((heatKernel_measurable (d:=d)).comp h1)).mul (hf.comp measurable_snd)
    exact hm.stronglyMeasurable.integral_prod_right'.measurable

lemma actualQ_joint_measurable {d:ℕ} (lam:ℝ) {f:HeatSpace d→ℂ} (hf:Measurable f) :
    Measurable (fun tx:ℝ×HeatSpace d=>actualQ lam tx.1 f tx.2) := by
  by_cases hla:lam=0
  · subst lam
    have he : (fun tx:ℝ×HeatSpace d=>actualQ 0 tx.1 f tx.2)=(fun tx=>ENNReal.ofReal (heatGradSq tx.1 f tx.2)) := by
      funext tx
      simp only [actualQ,zero_mul,heatPos_zero]
    rw [he]
    exact (heatGradSq_joint_measurable hf).ennreal_ofReal
  · let G : ℝ×HeatSpace d→ℝ≥0∞ := fun tx=>ENNReal.ofReal (heatGradSq (tx.1/lam) f tx.2)
    let M : ℝ×HeatSpace d→ℝ×HeatSpace d := fun tx=>(tx.1/lam,tx.2)
    have hM : Measurable M := (measurable_fst.div_const lam).prodMk measurable_snd
    have hG : Measurable G := ((heatGradSq_joint_measurable hf).comp hM).ennreal_ofReal
    let N : ℝ×HeatSpace d→ℝ×HeatSpace d := fun tx=>(lam*tx.1,tx.2)
    have hN : Measurable N := (measurable_fst.const_mul lam).prodMk measurable_snd
    have h := (heatPos_joint_measurable hG).comp hN
    have he : (fun tx:ℝ×HeatSpace d=>actualQ lam tx.1 f tx.2)=
        (fun tx=>heatPos tx.1 (fun y=>G (tx.1,y)) tx.2) ∘ N := by
      funext tx
      change heatPos (lam*tx.1) (fun y=>ENNReal.ofReal (heatGradSq tx.1 f y)) tx.2=
        heatPos (lam*tx.1) (fun y=>ENNReal.ofReal (heatGradSq (lam*tx.1/lam) f y)) tx.2
      congr 1
      funext y
      rw [show lam*tx.1/lam=tx.1 by field_simp [hla]]
    rw [he]
    exact h

lemma actualSquare_measurable {d:ℕ} (lam:ℝ) {f:HeatSpace d→ℂ} (hf:Measurable f) :
    Measurable (actualSquare lam f) := by
  unfold actualSquare
  exact ((actualQ_joint_measurable lam hf).comp measurable_swap).lintegral_prod_right' |>.pow_const _

lemma heatGrad_ae_congr {d:ℕ} (t:ℝ) (i:Fin d) {f g:HeatSpace d→ℂ}
    (he:f=ᵐ[volume]g) (x:HeatSpace d) : heatGrad t f i x=heatGrad t g i x := by
  unfold heatGrad
  apply integral_congr_ae
  filter_upwards [he] with y hy using by rw [hy]

lemma actualSquare_ae_congr {d:ℕ} (lam:ℝ) {f g:HeatSpace d→ℂ}
    (he:f=ᵐ[volume]g) (x:HeatSpace d) :
    actualSquare lam f x=actualSquare lam g x := by
  have he' (t:ℝ) (y:HeatSpace d) : heatGradSq t f y=heatGradSq t g y := by
    unfold heatGradSq
    simp_rw [heatGrad_ae_congr t _ he y]
  unfold actualSquare actualQ
  simp_rw [he']

lemma actualInputEnergy_ae_congr {d:ℕ} (p:ℝ) {f g:HeatSpace d→ℂ}
    (he:f=ᵐ[volume]g) : complexInputEnergy p f=complexInputEnergy p g := by
  unfold complexInputEnergy
  apply lintegral_congr_ae
  filter_upwards [he] with x hx using by rw [hx]

lemma actualOutputEnergy_ae_congr {d:ℕ} (p lam:ℝ) {f g:HeatSpace d→ℂ}
    (he:f=ᵐ[volume]g) : squareOutputEnergy p lam f=squareOutputEnergy p lam g := by
  unfold squareOutputEnergy
  simp_rw [actualSquare_ae_congr lam he]

/-- The aperture does not alter the total squared mass for any actual
measurable datum. This is the exact Tonelli/stationarity bridge used
in the p=2 theorem. -/
theorem aperture_energy_equal {d:ℕ} (lam:ℝ) (hla:0≤lam)
    {f:HeatSpace d→ℂ} (hf:Measurable f) :
    squareOutputEnergy 2 lam f=∫⁻ t in Ioi (0:ℝ),∫⁻ x,ENNReal.ofReal (heatGradSq t f x) := by
  unfold squareOutputEnergy actualSquare
  simp only [← ENNReal.rpow_mul,show (1/2:ℝ)*2=1 by norm_num,ENNReal.rpow_one]
  have hm : Measurable (fun z:HeatSpace d×ℝ=>actualQ lam z.2 f z.1) := (actualQ_joint_measurable lam hf).comp measurable_swap
  rw [lintegral_lintegral_swap (f:=fun x t=>actualQ lam t f x) (μ:=volume) (ν:=volume.restrict (Ioi 0)) hm.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  unfold actualQ
  let M : HeatSpace d→ℝ×HeatSpace d := fun y=>(t,y)
  have hM : Measurable M := (measurable_const : Measurable (fun _:HeatSpace d=>t)).prodMk (measurable_id : Measurable (id:HeatSpace d→HeatSpace d))
  have hg : Measurable (fun y:HeatSpace d=>ENNReal.ofReal (heatGradSq t f y)) :=
    ((heatGradSq_joint_measurable hf).comp hM).ennreal_ofReal
  exact heatPos_preserves_mass _ (mul_nonneg hla ht.le) hg

end
end R245
namespace R245
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1700000

section General
variable {X:Type*} [MeasurableSpace X] {μ:Measure X} [SigmaFinite μ]

def scalarKernelApply (K:X→X→ℝ) (f:X→ℂ) (x:X) : ℂ :=
  ∫ y,(K x y:ℂ)*f y ∂μ

lemma kernel_measurable_section {K:X→X→ℝ} (hK:Measurable (Function.uncurry K)) (x:X) :
    Measurable (K x) := hK.comp (measurable_const.prodMk measurable_id)

/-- Absolute integrability for the actual triple kernel pairing from
a uniform pointwise bound and a uniform first-variable column L¹ bound. -/
lemma kernel_pair_integrable {K:X→X→ℝ} (hK:Measurable (Function.uncurry K))
    {f:X→ℂ} (hf:Integrable f μ) (hfm:Measurable f)
    (A B:ℝ≥0∞) (hA:A≠⊤) (hB:B≠⊤)
    (hSup:∀ x y,‖K x y‖ₑ≤B)
    (hCol:∀ y,∫⁻ x,‖K x y‖ₑ ∂μ≤A) :
    Integrable (fun z:X×X×X=>(K z.1 z.2.1:ℂ)*f z.2.1*star ((K z.1 z.2.2:ℂ)*f z.2.2))
      (μ.prod (μ.prod μ)) := by
  let H : X×X×X→ℂ := fun z=>(K z.1 z.2.1:ℂ)*f z.2.1*star ((K z.1 z.2.2:ℂ)*f z.2.2)
  have h1 : Measurable (fun z:X×X×X=>K z.1 z.2.1) :=
    hK.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have h2 : Measurable (fun z:X×X×X=>K z.1 z.2.2) :=
    hK.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hH : Measurable H :=
    ((Complex.continuous_ofReal.measurable.comp h1).mul (hfm.comp (measurable_fst.comp measurable_snd))).mul
      (continuous_star.measurable.comp ((Complex.continuous_ofReal.measurable.comp h2).mul (hfm.comp (measurable_snd.comp measurable_snd))))
  refine ⟨hH.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm,lintegral_prod_symm' (fun z=>‖H z‖ₑ) hH.enorm]
  have hpt (y:X×X) : (∫⁻ x,‖H (x,y)‖ₑ ∂μ)≤B*A*(‖f y.1‖ₑ*‖f y.2‖ₑ) := by
    have he (x:X) : ‖H (x,y)‖ₑ=‖K x y.1‖ₑ*‖K x y.2‖ₑ*(‖f y.1‖ₑ*‖f y.2‖ₑ) := by
      dsimp [H]
      have hreal (a:ℝ) : ‖(a:ℂ)‖ₑ=‖a‖ₑ := by rw [← ofReal_norm_eq_enorm,Complex.norm_real,ofReal_norm_eq_enorm]
      simp only [enorm_mul,RCLike.enorm_conj,hreal]
      ac_rfl
    simp_rw [he]
    have hmeas : Measurable (fun x:X=>‖K x y.2‖ₑ) := (hK.comp (measurable_id.prodMk measurable_const)).enorm
    calc
      _ ≤ ∫⁻ x,B*‖K x y.2‖ₑ*(‖f y.1‖ₑ*‖f y.2‖ₑ) ∂μ := lintegral_mono fun x=>
        mul_le_mul_right' (mul_le_mul_right' (hSup _ _) _) _
      _ = B*(∫⁻ x,‖K x y.2‖ₑ ∂μ)*(‖f y.1‖ₑ*‖f y.2‖ₑ) := by
        rw [lintegral_mul_const _ (hmeas.const_mul _),lintegral_const_mul _ hmeas]
      _ ≤ _ := mul_le_mul_right' (mul_le_mul_left' (hCol _) _) _
  refine lt_of_le_of_lt (lintegral_mono hpt) ?_
  have hm : Measurable (fun y:X×X=>‖f y.1‖ₑ*‖f y.2‖ₑ) := (hfm.enorm.comp measurable_fst).mul (hfm.enorm.comp measurable_snd)
  rw [lintegral_const_mul (B*A) hm,lintegral_prod_mul hfm.enorm.aemeasurable hfm.enorm.aemeasurable]
  have hfin := (hasFiniteIntegral_iff_enorm.mp hf.2).ne
  exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (ENNReal.mul_ne_top hB hA) (ENNReal.mul_ne_top hfin hfin))

/-- Fubini realizes the exact squared norm as the actual two-input
kernel inner product. Both the left integrability and identity are conclusions. -/
theorem scalarKernel_actual_pairing {K:X→X→ℝ} (hK:Measurable (Function.uncurry K))
    {f:X→ℂ} (hf:Integrable f μ) (hfm:Measurable f)
    (A B:ℝ≥0∞) (hA:A≠⊤) (hB:B≠⊤)
    (hSup:∀ x y,‖K x y‖ₑ≤B)
    (hCol:∀ y,∫⁻ x,‖K x y‖ₑ ∂μ≤A) :
    Integrable (fun x=>‖scalarKernelApply (μ:=μ) K f x‖^2) μ ∧
    Integrable (fun y:X×X=>((∫ x,K x y.1*K x y.2 ∂μ):ℂ)*f y.1*star (f y.2)) (μ.prod μ) ∧
    (∫ x,(‖scalarKernelApply (μ:=μ) K f x‖^2:ℝ) ∂μ)=
      (∫ y:X×X,((∫ x,K x y.1*K x y.2 ∂μ):ℂ)*f y.1*star (f y.2) ∂μ.prod μ).re := by
  let H : X×X×X→ℂ := fun z=>(K z.1 z.2.1:ℂ)*f z.2.1*star ((K z.1 z.2.2:ℂ)*f z.2.2)
  have hHi : Integrable H (μ.prod (μ.prod μ)) :=
    kernel_pair_integrable hK hf hfm A B hA hB hSup hCol
  have hleft (x:X) : ∫ y:X×X,H (x,y) ∂μ.prod μ=
      ((‖scalarKernelApply (μ:=μ) K f x‖^2:ℝ):ℂ) := by
    calc
      _ = (∫ y,(K x y:ℂ)*f y ∂μ)*(∫ y,star ((K x y:ℂ)*f y) ∂μ) :=
        integral_prod_mul (fun y=>(K x y:ℂ)*f y) (fun y=>star ((K x y:ℂ)*f y))
      _ = _ := by
        have hconj : (∫ y,star ((K x y:ℂ)*f y) ∂μ)=star (∫ y,(K x y:ℂ)*f y ∂μ) :=
          integral_conj
        rw [hconj]
        unfold scalarKernelApply
        rw [Complex.ofReal_pow,← Complex.mul_conj']
        rfl
  have hright (y:X×X) : ∫ x,H (x,y) ∂μ=
      ((∫ x,K x y.1*K x y.2 ∂μ):ℂ)*f y.1*star (f y.2) := by
    have he (x:X) : H (x,y)=((K x y.1*K x y.2:ℝ):ℂ)*f y.1*star (f y.2) := by
      dsimp [H]
      simp only [map_mul,Complex.conj_ofReal]
      rw [Complex.ofReal_mul]
      ring
    simp_rw [he,integral_mul_const]
    congr 2
    apply integral_congr_ae
    filter_upwards with x
    exact Complex.ofReal_mul _ _
  have hI := hHi.integral_prod_left
  simp_rw [hleft] at hI
  have hrealI : Integrable (fun x=>‖scalarKernelApply (μ:=μ) K f x‖^2) μ := by
    simpa only [Complex.ofReal_re] using hI.re
  have hIR := hHi.integral_prod_right
  simp_rw [hright] at hIR
  refine ⟨hrealI,hIR,?_⟩
  have hh := (integral_prod H hHi).symm.trans (integral_prod_symm H hHi)
  simp_rw [hleft,hright,integral_complex_ofReal] at hh
  exact congrArg Complex.re hh

end General

end
end R245
namespace R245
open MeasureTheory Set Filter Finset Complex ProbabilityTheory
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1600000

def heatPref (d:ℕ) (t:ℝ) : ℝ := (4*Real.pi*t)^(-(d:ℝ)/2)

lemma heatPref_pos (d:ℕ) {t:ℝ} (ht:0<t) : 0<heatPref d t := by unfold heatPref; positivity

def heatDKEnvelope (d:ℕ) (t:ℝ) : ℝ := heatPref d t / heatPref d (2*t) * ((1+8*t)/(2*t))

lemma heatDKEnvelope_pos (d:ℕ) {t:ℝ} (ht:0<t) : 0<heatDKEnvelope d t := by
  unfold heatDKEnvelope
  have h1 := heatPref_pos d ht
  have h2 := heatPref_pos d (by positivity : 0<2*t)
  positivity

lemma heatDK_wider_bound {d:ℕ} (t:ℝ) (ht:0<t) (i:Fin d) (x y:HeatSpace d) :
    |heatDK t i x y|≤heatDKEnvelope d t*heatKernel d (2*t) x y := by
  unfold heatDK heatDKEnvelope
  rw [heatKernel_exp _ _ _ ht,heatKernel_exp _ _ _ (by positivity)]
  have he : -radiusSq (y-x)/(4*t)=(-radiusSq (y-x)/(8*t))+(-radiusSq (y-x)/(8*t)) := by ring
  rw [he,Real.exp_add,abs_mul,abs_div,abs_of_pos (by positivity : 0<2*t)]
  have hab : |(4*Real.pi*t)^(-(d:ℝ)/2)* (Real.exp (-radiusSq (y-x)/(8*t))*Real.exp (-radiusSq (y-x)/(8*t)))|=
      heatPref d t*(Real.exp (-radiusSq (y-x)/(8*t))*Real.exp (-radiusSq (y-x)/(8*t))) := abs_of_nonneg (by positivity)
  rw [hab]
  have hr : -radiusSq (y-x)/(8*t)≤-(y i-x i)^2/(8*t) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact neg_le_neg (coord_sq_le_radius (y-x) i)
  have h := Real.exp_le_exp.mpr hr
  have hscalar := scalar_weighted_abs (2*t) (y i-x i) (by positivity)
  rw [show 4*(2*t)=8*t by ring] at hscalar
  have hmid : |y i-x i| *Real.exp (-radiusSq (y-x)/(8*t))≤1+8*t :=
    (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans hscalar
  calc
    _ = (heatPref d t/(2*t)*Real.exp (-radiusSq (y-x)/(8*t)))*
      (|y i-x i| *Real.exp (-radiusSq (y-x)/(8*t))) := by ring
    _ ≤ (heatPref d t/(2*t)*Real.exp (-radiusSq (y-x)/(8*t)))*(1+8*t) :=
      mul_le_mul_of_nonneg_left hmid (by have := heatPref_pos d ht; positivity)
    _ = _ := by
      change _ = heatPref d t / heatPref d (2*t) * ((1+8*t)/(2*t)) *
        (heatPref d (2*t)*Real.exp (-radiusSq (y-x)/(4*(2*t))))
      rw [show 4*(2*t)=8*t by ring]
      field_simp [ne_of_gt ht,ne_of_gt (heatPref_pos d (by positivity : 0<2*t))]
      ring

lemma heatDK_col_bound {d:ℕ} (t:ℝ) (ht:0<t) (i:Fin d) (y:HeatSpace d) :
    ∫⁻ x:HeatSpace d,‖heatDK t i x y‖ₑ≤ENNReal.ofReal (heatDKEnvelope d t) := by
  calc
    _ ≤ ∫⁻ x:HeatSpace d,ENNReal.ofReal (heatDKEnvelope d t)*heatDensity (2*t) y x := by
      apply lintegral_mono
      intro x
      change ‖heatDK t i x y‖ₑ≤ENNReal.ofReal (heatDKEnvelope d t)*heatDensity (2*t) y x
      rw [← ofReal_norm_eq_enorm,Real.norm_eq_abs,heatDensity,
        ← ENNReal.ofReal_mul (heatDKEnvelope_pos d ht).le,heatKernel_symm (2*t) y x]
      exact ENNReal.ofReal_le_ofReal (heatDK_wider_bound t ht i x y)
    _ = _ := by rw [lintegral_const_mul _ (heatDensity_section_measurable _ _),heatDensity_mass _ _ (by positivity),mul_one]

lemma heatDK_sup_bound {d:ℕ} (t:ℝ) (ht:0<t) (i:Fin d) (x y:HeatSpace d) :
    ‖heatDK t i x y‖ₑ≤ENNReal.ofReal (heatDKEnvelope d t*heatPref d (2*t)) := by
  rw [← ofReal_norm_eq_enorm,Real.norm_eq_abs]
  apply ENNReal.ofReal_le_ofReal
  exact (heatDK_wider_bound t ht i x y).trans (mul_le_mul_of_nonneg_left
    (heatKernel_upper _ (by positivity) _ _) (heatDKEnvelope_pos d ht).le)

def heatTimeDerivative {d:ℕ} (t:ℝ) (y z:HeatSpace d) : ℝ :=
  (-(d:ℝ)/(2*t)+radiusSq (z-y)/(8*t^2))*heatKernel d (2*t) y z

def heatTimeEnvelope (d:ℕ) (t:ℝ) : ℝ := heatPref d (2*t)*((d:ℝ)/(2*t)+1/t)

lemma heatTimeEnvelope_continuousOn (d:ℕ) : ContinuousOn (heatTimeEnvelope d) (Ioi 0) := by
  unfold heatTimeEnvelope heatPref
  apply ContinuousOn.mul
  · apply ContinuousOn.rpow_const
    · fun_prop
    · intro t ht; left; have : 0<t:=ht; positivity
  · apply ContinuousOn.add
    · apply continuousOn_const.div (by fun_prop)
      intro t ht; have : 0<t:=ht; positivity
    · apply continuousOn_const.div continuousOn_id
      intro t ht; exact ne_of_gt ht

lemma heatTime_bound {d:ℕ} (t:ℝ) (ht:0<t) (y z:HeatSpace d) :
    |heatTimeDerivative t y z|≤heatTimeEnvelope d t := by
  unfold heatTimeDerivative heatTimeEnvelope
  rw [abs_mul,abs_of_nonneg (heatKernel_nonneg _ _ _)]
  have hR:=radiusSq_nonneg (z-y)
  have he:=abs_add_le (-(d:ℝ)/(2*t)) (radiusSq (z-y)/(8*t^2))
  rw [abs_of_nonpos (show -(d:ℝ)/(2*t)≤0 from div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg d)) (by positivity)),
    abs_of_nonneg (by positivity : 0≤radiusSq (z-y)/(8*t^2))] at he
  rw [neg_div,neg_neg] at he
  rw [neg_div]
  have hp : 0<heatPref d (2*t):=heatPref_pos d (by positivity)
  have hexp : Real.exp (-radiusSq (z-y)/(8*t)) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hR) (by positivity))
  have hr0 : 0≤radiusSq (z-y)/(8*t):=by positivity
  have hd : radiusSq (z-y)/(8*t)≤Real.exp (radiusSq (z-y)/(8*t)) := by
    linarith [Real.add_one_le_exp (radiusSq (z-y)/(8*t))]
  have hm := mul_le_mul_of_nonneg_right hd (Real.exp_pos (-radiusSq (z-y)/(8*t))).le
  rw [← Real.exp_add,show radiusSq (z-y)/(8*t)+(-radiusSq (z-y)/(8*t))=0 by ring,Real.exp_zero] at hm
  have hbound : (radiusSq (z-y)/(8*t^2))*Real.exp (-radiusSq (z-y)/(8*t))≤1/t := by
    have H:=mul_le_mul_of_nonneg_right hm (by positivity : 0≤1/t)
    have hleft : radiusSq (z-y)/(8*t)*Real.exp (-radiusSq (z-y)/(8*t))*(1/t)=radiusSq (z-y)/(8*t^2)*Real.exp (-radiusSq (z-y)/(8*t)) := by
      have hr : (radiusSq (z-y)/(8*t))*(1/t)=radiusSq (z-y)/(8*t^2) := by field_simp [ne_of_gt ht] <;> try ring <;> simp
      rw [mul_right_comm,hr]
    rw [hleft,one_mul] at H
    exact H
  calc
    _ ≤ ((d:ℝ)/(2*t)+radiusSq (z-y)/(8*t^2))*heatKernel d (2*t) y z :=
      mul_le_mul_of_nonneg_right he (heatKernel_nonneg _ _ _)
    _ = heatPref d (2*t)*((d:ℝ)/(2*t)*Real.exp (-radiusSq (z-y)/(8*t))+
          (radiusSq (z-y)/(8*t^2))*Real.exp (-radiusSq (z-y)/(8*t))) := by
      rw [heatKernel_exp _ _ _ (by positivity),show 4*(2*t)=8*t by ring]
      unfold heatPref
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (mul_le_of_le_one_right (by positivity) hexp) hbound) hp.le

end
end R245
namespace R245
open MeasureTheory Set Filter Finset Complex ProbabilityTheory
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

abbrev HeatPairSpace (d:ℕ) := HeatSpace d × HeatSpace d
def heatPairMeasure (d:ℕ) : Measure (HeatPairSpace d) :=
  (volume : Measure (HeatSpace d)).prod volume

instance heatPairMeasure_sigmaFinite (d:ℕ) : SigmaFinite (heatPairMeasure d) := by
  unfold heatPairMeasure; infer_instance

def heatPairData {d:ℕ} (f:HeatSpace d→ℂ) (y:HeatPairSpace d) : ℂ := f y.1*star (f y.2)

lemma heatPairData_measurable {d:ℕ} {f:HeatSpace d→ℂ} (hf:Measurable f) :
    Measurable (heatPairData f) :=
  (hf.comp measurable_fst).mul (continuous_star.measurable.comp (hf.comp measurable_snd))

lemma heatPairData_integrable {d:ℕ} {f:HeatSpace d→ℂ} (hf:Integrable f) :
    Integrable (heatPairData f) (heatPairMeasure d) := by
  have hstar : Integrable (fun y=>star (f y)) := hf.norm.mono'
    (continuous_star.comp_aestronglyMeasurable hf.aestronglyMeasurable) (by filter_upwards; simp)
  exact hf.mul_prod hstar

def heatPair {d:ℕ} (t:ℝ) (f:HeatSpace d→ℂ) : ℂ :=
  ∫ y:HeatPairSpace d,(heatKernel d (2*t) y.1 y.2:ℂ)*heatPairData f y ∂heatPairMeasure d

def heatDerivativePair {d:ℕ} (t:ℝ) (f:HeatSpace d→ℂ) : ℂ :=
  ∫ y:HeatPairSpace d,(heatTimeDerivative t y.1 y.2:ℂ)*heatPairData f y ∂heatPairMeasure d

lemma heatKernel_pair_integral {d:ℕ} (t:ℝ) (ht:0<t) (y z:HeatSpace d) :
    ∫ x:HeatSpace d,heatKernel d t x y*heatKernel d t x z=heatKernel d (2*t) y z := by
  calc
    _ = ∫ x:HeatSpace d,heatKernel d t y x*heatKernel d t x z := by
      simp_rw [heatKernel_symm t _ y]
    _ = _ := by
      simp_rw [heatKernel_bridge t t y z _ ht ht]
      rw [integral_const_mul,heatKernel_mass _ _ (by positivity),mul_one,show t+t=2*t by ring]

/-- The true heat energy is the real heat pair, by actual Gaussian
convolution and the fully-integrable kernel Fubini bridge. -/
theorem heat_energy_pair {d:ℕ} (t:ℝ) (ht:0<t) {f:HeatSpace d→ℂ} (hf:Integrable f)
    (hfm:Measurable f) :
    Integrable (fun x=>‖heatP t f x‖^2) ∧
      (∫ x:HeatSpace d,‖heatP t f x‖^2)=(heatPair t f).re := by
  have hK : Measurable (Function.uncurry (heatKernel d t)) := by
    unfold Function.uncurry heatKernel heat1
    fun_prop
  have hSup (x y:HeatSpace d) : ‖heatKernel d t x y‖ₑ≤ENNReal.ofReal (heatPref d t) := by
    rw [← ofReal_norm_eq_enorm,Real.norm_eq_abs,abs_of_nonneg (heatKernel_nonneg _ _ _)]
    exact ENNReal.ofReal_le_ofReal (heatKernel_upper t ht x y)
  have hCol (y:HeatSpace d) : ∫⁻ x:HeatSpace d,‖heatKernel d t x y‖ₑ≤1 := by
    simp_rw [← ofReal_norm_eq_enorm,Real.norm_eq_abs,abs_of_nonneg (heatKernel_nonneg _ _ _),
      heatKernel_symm t _ y]
    exact (heatDensity_mass t y ht).le
  obtain ⟨hI,_,hE⟩ := scalarKernel_actual_pairing hK hf hfm 1
    (ENNReal.ofReal (heatPref d t)) ENNReal.one_ne_top ENNReal.ofReal_ne_top hSup hCol
  have he (x:HeatSpace d) : scalarKernelApply (μ:=volume) (heatKernel d t) f x=heatP t f x := by
    simp [scalarKernelApply,heatP,ne_of_gt ht]
  simp_rw [he] at hE hI
  change (∫ x:HeatSpace d,‖heatP t f x‖^2)=
    (∫ yz:HeatPairSpace d,((∫ x:HeatSpace d,heatKernel d t x yz.1*heatKernel d t x yz.2):ℂ)*f yz.1*star (f yz.2) ∂heatPairMeasure d).re at hE
  have hh (yz:HeatPairSpace d) : (∫ x:HeatSpace d,heatKernel d t x yz.1*heatKernel d t x yz.2)=heatKernel d (2*t) yz.1 yz.2 :=
    heatKernel_pair_integral t ht _ _
  refine ⟨hI,hE.trans ?_⟩
  unfold heatPair
  congr 1
  apply integral_congr_ae
  filter_upwards with yz
  simp_rw [← Complex.ofReal_mul,integral_complex_ofReal,hh yz,heatPairData,mul_assoc]

def heatGradPairTerm {d:ℕ} (t:ℝ) (i:Fin d) (y z:HeatSpace d) : ℝ :=
  (1/(4*t)-(y i-z i)^2/(16*t^2))*heatKernel d (2*t) y z

lemma heat_grad_pair_coord {d:ℕ} (t:ℝ) (ht:0<t) (i:Fin d)
    {f:HeatSpace d→ℂ} (hf:Integrable f) (hfm:Measurable f) :
    Integrable (fun x=>‖heatGrad t f i x‖^2) ∧
    Integrable (fun yz:HeatPairSpace d=>(heatGradPairTerm t i yz.1 yz.2:ℂ)*heatPairData f yz) (heatPairMeasure d) ∧
      (∫ x:HeatSpace d,‖heatGrad t f i x‖^2)=
        (∫ yz:HeatPairSpace d,(heatGradPairTerm t i yz.1 yz.2:ℂ)*heatPairData f yz ∂heatPairMeasure d).re := by
  have hK : Measurable (Function.uncurry (heatDK t i)) := by
    unfold Function.uncurry heatDK heatKernel heat1
    fun_prop
  obtain ⟨hI,hIR,hE⟩ := scalarKernel_actual_pairing hK hf hfm
    (ENNReal.ofReal (heatDKEnvelope d t)) (ENNReal.ofReal (heatDKEnvelope d t*heatPref d (2*t)))
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top (heatDK_sup_bound t ht i) (heatDK_col_bound t ht i)
  have he (x:HeatSpace d) : scalarKernelApply (μ:=volume) (heatDK t i) f x=heatGrad t f i x := rfl
  simp_rw [he] at hI hE
  change Integrable (fun yz:HeatPairSpace d=>((∫ x:HeatSpace d,heatDK t i x yz.1*heatDK t i x yz.2):ℂ)*f yz.1*star (f yz.2)) (heatPairMeasure d) at hIR
  change (∫ x:HeatSpace d,‖heatGrad t f i x‖^2)=
    (∫ yz:HeatPairSpace d,((∫ x:HeatSpace d,heatDK t i x yz.1*heatDK t i x yz.2):ℂ)*f yz.1*star (f yz.2) ∂heatPairMeasure d).re at hE
  have hh (yz:HeatPairSpace d) : (∫ x:HeatSpace d,heatDK t i x yz.1*heatDK t i x yz.2)=heatGradPairTerm t i yz.1 yz.2 :=
    heatDK_cross_integral t ht _ _ _
  refine ⟨hI,?_,hE.trans ?_⟩
  · apply hIR.congr
    filter_upwards with yz
    simp_rw [← Complex.ofReal_mul,integral_complex_ofReal,hh yz,heatPairData,mul_assoc]
  · congr 1
    apply integral_congr_ae
    filter_upwards with yz
    simp_rw [← Complex.ofReal_mul,integral_complex_ofReal,hh yz,heatPairData,mul_assoc]

lemma heat_grad_pair_sum {d:ℕ} (t:ℝ) (y z:HeatSpace d) :
    ∑ i,heatGradPairTerm t i y z=-heatTimeDerivative t y z/2 := by
  unfold heatGradPairTerm heatTimeDerivative radiusSq
  rw [← Finset.sum_mul,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.sum_div]
  have he : (∑ i:Fin d,(y i-z i)^2)=∑ i:Fin d,(z i-y i)^2 := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he]
  simp only [Pi.sub_apply]
  ring

/-- The true integrated gradient energy is the negative half of
the actual time-derivative kernel pairing. -/
theorem heat_grad_energy_pair {d:ℕ} (t:ℝ) (ht:0<t)
    {f:HeatSpace d→ℂ} (hf:Integrable f) (hfm:Measurable f) :
    Integrable (fun x=>heatGradSq t f x) ∧
      (∫ x:HeatSpace d,heatGradSq t f x)=-(heatDerivativePair t f).re/2 := by
  have hi (i:Fin d) := heat_grad_pair_coord t ht i hf hfm
  refine ⟨integrable_finset_sum _ (fun i _=>(hi i).1),?_⟩
  unfold heatGradSq
  rw [integral_finset_sum _ (fun i _=>(hi i).1)]
  simp_rw [(fun i=>(hi i).2.2)]
  have he : (∑ i:Fin d,(∫ yz:HeatPairSpace d,(heatGradPairTerm t i yz.1 yz.2:ℂ)*heatPairData f yz ∂heatPairMeasure d).re)=
      (∑ i:Fin d,∫ yz:HeatPairSpace d,(heatGradPairTerm t i yz.1 yz.2:ℂ)*heatPairData f yz ∂heatPairMeasure d).re :=
    (map_sum Complex.reCLM _ _).symm
  rw [he,← integral_finset_sum _ (fun i _=>(hi i).2.1)]
  have he' (yz:HeatPairSpace d) : (∑ i:Fin d,(heatGradPairTerm t i yz.1 yz.2:ℂ)*heatPairData f yz)=
      (-1/2:ℂ)*((heatTimeDerivative t yz.1 yz.2:ℂ)*heatPairData f yz) := by
    rw [← Finset.sum_mul,← Complex.ofReal_sum,heat_grad_pair_sum]
    push_cast
    ring
  simp_rw [he',integral_const_mul]
  change ((-1/2:ℂ)*heatDerivativePair t f).re=_
  norm_num [Complex.mul_re]
  ring

lemma heatPairDerivative_joint_measurable {d:ℕ} {f:HeatSpace d→ℂ} (hfm:Measurable f) :
    Measurable (fun ty:ℝ×HeatPairSpace d=>(heatTimeDerivative ty.1 ty.2.1 ty.2.2:ℂ)*heatPairData f ty.2) := by
  have h : Measurable (fun ty:ℝ×HeatPairSpace d=>heatTimeDerivative ty.1 ty.2.1 ty.2.2) := by
    unfold heatTimeDerivative heatKernel heat1 radiusSq
    fun_prop
  exact (Complex.continuous_ofReal.measurable.comp h).mul ((heatPairData_measurable hfm).comp measurable_snd)

/-- On any strictly positive finite time interval the actual time
derivative pairing is integrable jointly in time and the two inputs. -/
lemma heatPairDerivative_interval_integrable {d:ℕ} {a b:ℝ} (ha:0<a) (hab:a≤b)
    {f:HeatSpace d→ℂ} (hf:Integrable f) (hfm:Measurable f) :
    Integrable (fun ty:ℝ×HeatPairSpace d=>(heatTimeDerivative ty.1 ty.2.1 ty.2.2:ℂ)*heatPairData f ty.2)
      ((volume.restrict (Ioc a b)).prod (heatPairMeasure d)) := by
  have hC0 : ContinuousOn (heatTimeEnvelope d) (Icc a b) :=
    (heatTimeEnvelope_continuousOn d).mono (fun t ht=>ha.trans_le ht.1)
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image hC0
  let D:=max C 0
  have hDb (t:ℝ) (ht:t∈Icc a b) : heatTimeEnvelope d t≤D :=
    (hC ⟨t,ht,rfl⟩).trans (le_max_left _ _)
  have hI : Integrable (fun y:HeatPairSpace d=>D*‖heatPairData f y‖) (heatPairMeasure d) :=
    (heatPairData_integrable hf).norm.const_mul _
  letI : IsFiniteMeasure (volume.restrict (Ioc a b)) := isFiniteMeasure_restrict.2 (ne_of_lt (measure_Ioc_lt_top : volume (Ioc a b)<⊤))
  have hOne : Integrable (fun _:ℝ=>(1:ℝ)) (volume.restrict (Ioc a b)) := integrable_const _
  apply (hOne.mul_prod hI).mono' (heatPairDerivative_joint_measurable hfm).aestronglyMeasurable
  have hAE : ∀ᵐ ty:ℝ×HeatPairSpace d ∂(volume.restrict (Ioc a b)).prod (heatPairMeasure d),ty.1∈Ioc a b :=
    (Measure.quasiMeasurePreserving_fst (μ:=volume.restrict (Ioc a b)) (ν:=heatPairMeasure d)).ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hAE] with ty ht
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,one_mul]
  exact mul_le_mul_of_nonneg_right ((heatTime_bound ty.1 (ha.trans ht.1) ty.2.1 ty.2.2).trans
    (hDb ty.1 ⟨ht.1.le,ht.2⟩)) (norm_nonneg _)

/-- The fundamental actual heat-energy identity on all positive finite
intervals for every integrable complex datum. No PDE energy premise. -/
theorem heat_energy_interval {d:ℕ} {a b:ℝ} (ha:0<a) (hab:a≤b)
    {f:HeatSpace d→ℂ} (hf:Integrable f) (hfm:Measurable f) :
    IntervalIntegrable (fun t=>∫ x:HeatSpace d,heatGradSq t f x) volume a b ∧
    (∫ t in a..b,∫ x:HeatSpace d,heatGradSq t f x)=
      ((heatPair a f).re-(heatPair b f).re)/2 := by
  have hI := heatPairDerivative_interval_integrable ha hab hf hfm
  have hD : IntegrableOn (fun t=>heatDerivativePair t f) (Ioc a b) := hI.integral_prod_left
  have hE : IntegrableOn (fun t=>∫ x:HeatSpace d,heatGradSq t f x) (Ioc a b) := by
    apply ((hD.re.neg.div_const 2)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (heat_grad_energy_pair t (ha.trans ht.1) hf hfm).2.symm
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 hE,?_⟩
  have hEq : (∫ t in a..b,∫ x:HeatSpace d,heatGradSq t f x)=
      ∫ t in a..b,-(heatDerivativePair t f).re/2 := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le hab]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (heat_grad_energy_pair t (ha.trans ht.1) hf hfm).2
  rw [hEq,intervalIntegral.integral_of_le hab,integral_div,integral_neg]
  have hre : (∫ t in Ioc a b,(heatDerivativePair t f).re)=(∫ t in Ioc a b,heatDerivativePair t f).re := integral_re hD
  rw [hre,← intervalIntegral.integral_of_le hab]
  have hSwap : (∫ t in a..b,heatDerivativePair t f)=
      ∫ yz:HeatPairSpace d,(∫ t in a..b,(heatTimeDerivative t yz.1 yz.2:ℂ)*heatPairData f yz) ∂heatPairMeasure d := by
    unfold heatDerivativePair
    apply intervalIntegral_integral_swap
    rwa [uIoc_of_le hab]
  rw [hSwap]
  have hF (yz:HeatPairSpace d) : (∫ t in a..b,(heatTimeDerivative t yz.1 yz.2:ℂ)*heatPairData f yz)=
      (heatKernel d (2*b) yz.1 yz.2:ℂ)*heatPairData f yz-
        (heatKernel d (2*a) yz.1 yz.2:ℂ)*heatPairData f yz := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      rw [uIcc_of_le hab] at ht
      exact ((heatKernel_twotime_deriv t (ha.trans_le ht.1) yz.1 yz.2).ofReal_comp).mul_const _
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hab]
      have h : ContinuousOn (fun t=>heatTimeDerivative t yz.1 yz.2) (Ioi 0) := by
        unfold heatTimeDerivative
        apply ContinuousOn.mul
        · apply ContinuousOn.add <;> apply continuousOn_const.div (by fun_prop) <;>
            intro t ht <;> have : 0<t:=ht <;> positivity
        · apply ContinuousOn.congr (f:=fun t=>heatPref d (2*t)*Real.exp (-radiusSq (yz.2-yz.1)/(8*t)))
          · unfold heatPref
            apply ContinuousOn.mul
            · apply ContinuousOn.rpow_const (by fun_prop)
              intro t ht; left; have : 0<t:=ht; positivity
            · apply Real.continuous_exp.comp_continuousOn
              apply continuousOn_const.div (by fun_prop)
              intro t ht; have : 0<t:=ht; positivity
          · intro t ht
            have : 0<t:=ht
            change heatKernel d (2*t) yz.1 yz.2=_
            rw [heatKernel_exp _ _ _ (by positivity),show 4*(2*t)=8*t by ring]
            rfl
      exact ((Complex.continuous_ofReal.comp_continuousOn h).mul continuousOn_const).mono (fun t ht=>ha.trans_le ht.1)
  simp_rw [hF]
  have hpairI (t:ℝ) (ht:0<t) : Integrable (fun yz:HeatPairSpace d=>(heatKernel d (2*t) yz.1 yz.2:ℂ)*heatPairData f yz) (heatPairMeasure d) := by
    apply ((heatPairData_integrable hf).norm.const_mul (heatPref d (2*t))).mono'
    · exact ((Complex.continuous_ofReal.measurable.comp (by unfold heatKernel heat1; fun_prop)).mul
        (heatPairData_measurable hfm)).aestronglyMeasurable
    · filter_upwards with yz
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (heatKernel_nonneg _ _ _)]
      exact mul_le_mul_of_nonneg_right (heatKernel_upper _ (by positivity) _ _) (norm_nonneg _)
  rw [integral_sub (hpairI b (ha.trans_le hab)) (hpairI a ha)]
  change -((heatPair b f-heatPair a f).re)/2=_
  rw [Complex.sub_re]
  ring

end
end R245
namespace R245
open MeasureTheory Set Filter Finset Complex ProbabilityTheory
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1600000

lemma heatP_enorm_le {d:ℕ} (t:ℝ) {f:HeatSpace d→ℂ} (x:HeatSpace d) :
    ‖heatP t f x‖ₑ≤heatPos t (fun y=>‖f y‖ₑ) x := by
  by_cases ht:t=0
  · simp [heatP,heatPos,ht]
  unfold heatP heatPos
  rw [if_neg ht,if_neg ht]
  refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
  apply lintegral_congr
  intro y
  have hreal : ‖(heatKernel d t x y:ℂ)‖ₑ=ENNReal.ofReal (heatKernel d t x y) := by
    rw [← ofReal_norm_eq_enorm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (heatKernel_nonneg _ _ _)]
  rw [enorm_mul,hreal]

lemma heatP_l2_energy_bound {d:ℕ} (t:ℝ) (ht:0≤t)
    {f:HeatSpace d→ℂ} (hf:Measurable f) :
    ∫⁻ x,‖heatP t f x‖ₑ^2≤complexInputEnergy 2 f := by
  calc
    _ ≤ ∫⁻ x,heatPos t (fun y=>‖f y‖ₑ) x^2 := lintegral_mono fun x=>
      pow_le_pow_left' (heatP_enorm_le t x) 2
    _ ≤ _ := by
      change _≤∫⁻ x,‖f x‖ₑ^(2:ℝ)
      simpa only [ENNReal.rpow_two] using heatPos_contracts_energy t 2 ht (by norm_num) hf.enorm

lemma heat_grad_time_measurable {d:ℕ} {f:HeatSpace d→ℂ} (hfm:Measurable f) :
    Measurable (fun t=>∫⁻ x:HeatSpace d,ENNReal.ofReal (heatGradSq t f x)) :=
  (heatGradSq_joint_measurable hfm).ennreal_ofReal.lintegral_prod_right'

lemma heat_pair_nonneg {d:ℕ} (t:ℝ) (ht:0<t)
    {f:HeatSpace d→ℂ} (hf:Integrable f) (hfm:Measurable f) : 0≤(heatPair t f).re := by
  rw [← (heat_energy_pair t ht hf hfm).2]
  exact integral_nonneg fun _=>sq_nonneg _

lemma heat_pair_energy_ofReal {d:ℕ} (t:ℝ) (ht:0<t)
    {f:HeatSpace d→ℂ} (hf:Integrable f) (hfm:Measurable f) :
    ENNReal.ofReal (heatPair t f).re=∫⁻ x:HeatSpace d,‖heatP t f x‖ₑ^2 := by
  obtain ⟨hI,hE⟩ := heat_energy_pair t ht hf hfm
  rw [← hE,ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _=>sq_nonneg _)]
  apply lintegral_congr
  intro x
  rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]

lemma heat_grad_interval_ENNReal {d:ℕ} {a b:ℝ} (ha:0<a) (hab:a≤b)
    {f:HeatSpace d→ℂ} (hf:Integrable f) (hfm:Measurable f) :
    (∫⁻ t in Ioc a b,∫⁻ x:HeatSpace d,ENNReal.ofReal (heatGradSq t f x))=
      ENNReal.ofReal (((heatPair a f).re-(heatPair b f).re)/2) := by
  obtain ⟨hI,hE⟩ := heat_energy_interval ha hab hf hfm
  rw [← hE,intervalIntegral.integral_of_le hab,ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hI)
    (Eventually.of_forall fun t=>integral_nonneg fun x=>heatGradSq_nonneg t f x)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [ofReal_integral_eq_lintegral_ofReal (heat_grad_energy_pair t (ha.trans ht.1) hf hfm).1
    (Eventually.of_forall fun x=>heatGradSq_nonneg t f x)]

lemma heat_grad_interval_bound {d:ℕ} {a b:ℝ} (ha:0<a) (hab:a≤b)
    {f:HeatSpace d→ℂ} (hf:Integrable f) (hfm:Measurable f) :
    (∫⁻ t in Ioc a b,∫⁻ x:HeatSpace d,ENNReal.ofReal (heatGradSq t f x))≤
      (1/2:ℝ≥0∞)*complexInputEnergy 2 f := by
  rw [heat_grad_interval_ENNReal ha hab hf hfm]
  have hA := heat_pair_nonneg a ha hf hfm
  have hB := heat_pair_nonneg b (ha.trans_le hab) hf hfm
  calc
    _ ≤ ENNReal.ofReal ((heatPair a f).re/2) := ENNReal.ofReal_le_ofReal (by linarith)
    _ = (1/2:ℝ≥0∞)*ENNReal.ofReal (heatPair a f).re := by
      rw [div_eq_mul_inv,ENNReal.ofReal_mul hA,mul_comm]
      rw [ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2)]
      norm_num
    _ ≤ _ := by
      rw [heat_pair_energy_ofReal a ha hf hfm]
      exact mul_le_mul_left' (heatP_l2_energy_bound a ha.le hfm) _

def positiveTimeWindow (n:ℕ) : Set ℝ := Ioc (1/((n:ℝ)+1)) ((n:ℝ)+1)

lemma positiveTimeWindow_mono : Monotone positiveTimeWindow := by
  intro n m hnm
  apply Set.Ioc_subset_Ioc
  · apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast (Nat.succ_le_succ hnm)
  · exact_mod_cast (Nat.succ_le_succ hnm)

lemma positiveTimeWindow_union : (⋃ n,positiveTimeWindow n)=Ioi (0:ℝ) := by
  ext t
  constructor
  · intro ht
    obtain ⟨n,hn⟩:=mem_iUnion.1 ht
    exact lt_trans (by positivity : 0<1/((n:ℝ)+1)) hn.1
  · intro ht
    have htp:0<t:=ht
    obtain ⟨n,hn⟩:=exists_nat_gt (max t (1/t))
    refine mem_iUnion.2 ⟨n,?_⟩
    refine ⟨?_,?_⟩
    · apply (div_lt_iff₀ (by positivity : 0<(n:ℝ)+1)).2
      have ht':1/t < (n:ℝ)+1 := by linarith [le_max_right t (1/t)]
      have := (div_lt_iff₀ htp).1 ht'
      linarith
    · linarith [le_max_left t (1/t)]

theorem heat_l2_upper_l1 {d:ℕ} (lam:ℝ) (hla:0≤lam)
    {f:HeatSpace d→ℂ} (hf:Integrable f) (hfm:Measurable f) :
    squareOutputEnergy 2 lam f≤(1/2:ℝ≥0∞)*complexInputEnergy 2 f := by
  rw [aperture_energy_equal lam hla hfm]
  let G : ℝ→ℝ≥0∞ := fun t=>∫⁻ x:HeatSpace d,ENNReal.ofReal (heatGradSq t f x)
  have hm : Measurable G:=heat_grad_time_measurable hfm
  have hwin (n:ℕ) : MeasurableSet (positiveTimeWindow n):=measurableSet_Ioc
  have he : (Ioi (0:ℝ)).indicator G=(fun t=>⨆ n,(positiveTimeWindow n).indicator G t) := by
    rw [← positiveTimeWindow_union]
    funext t
    by_cases ht:t∈⋃ n,positiveTimeWindow n
    · rw [indicator_of_mem ht]
      obtain ⟨n,hn⟩:=mem_iUnion.1 ht
      apply le_antisymm
      · exact le_iSup_of_le n (by rw [indicator_of_mem hn])
      · apply iSup_le; intro k; exact indicator_le_self' (fun _ _=>zero_le _) _
    · rw [indicator_of_notMem ht]
      apply le_antisymm (zero_le _)
      apply iSup_le
      intro n
      rw [indicator_of_notMem (fun hn=>ht (mem_iUnion.2 ⟨n,hn⟩))]
  rw [← lintegral_indicator measurableSet_Ioi,he,lintegral_iSup (fun n=>hm.indicator (hwin n))]
  · apply iSup_le
    intro n
    rw [lintegral_indicator (hwin n)]
    exact heat_grad_interval_bound (by positivity)
      (by apply (div_le_iff₀ (by positivity : 0<(n:ℝ)+1)).2; nlinarith : 1/((n:ℝ)+1)≤(n:ℝ)+1) hf hfm
  · intro n m hnm t
    exact indicator_le_indicator_of_subset (positiveTimeWindow_mono hnm) (fun _=>zero_le _) _

end
end R245
namespace R245
open MeasureTheory Set Filter Finset Complex ProbabilityTheory
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1600000

lemma heatDK_abs_symm {d:ℕ} (t:ℝ) (i:Fin d) (x y:HeatSpace d) :
    ‖heatDK t i x y‖ₑ=‖heatDK t i y x‖ₑ := by
  rw [← ofReal_norm_eq_enorm,← ofReal_norm_eq_enorm]
  congr 1
  have h : heatDK t i x y= -heatDK t i y x := by unfold heatDK; rw [heatKernel_symm t x y]; ring
  rw [h,norm_neg]

lemma heatDK_row_sq_finite {d:ℕ} (t:ℝ) (ht:0<t) (i:Fin d) (x:HeatSpace d) :
    ∫⁻ y:HeatSpace d,‖heatDK t i x y‖ₑ^(2:ℝ)<⊤ := by
  let B:=ENNReal.ofReal (heatDKEnvelope d t*heatPref d (2*t))
  let A:=ENNReal.ofReal (heatDKEnvelope d t)
  have hB : B≠⊤:=ENNReal.ofReal_ne_top
  have hA : A≠⊤:=ENNReal.ofReal_ne_top
  have hm : Measurable (fun y:HeatSpace d=>‖heatDK t i x y‖ₑ) := by
    apply Measurable.enorm
    unfold heatDK heatKernel heat1; fun_prop
  calc
    _ ≤ ∫⁻ y:HeatSpace d,B*‖heatDK t i x y‖ₑ := by
      apply lintegral_mono
      intro y
      change ‖heatDK t i x y‖ₑ^(2:ℝ)≤B*‖heatDK t i x y‖ₑ
      rw [ENNReal.rpow_two,pow_two]
      exact mul_le_mul_right' (heatDK_sup_bound t ht i x y) _
    _ = B*(∫⁻ y:HeatSpace d,‖heatDK t i x y‖ₑ) := lintegral_const_mul _ hm
    _ ≤ B*A := by
      apply mul_le_mul_left'
      simp_rw [heatDK_abs_symm t i x]
      exact heatDK_col_bound t ht i x
    _ < ⊤ := lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hB hA)

lemma heatDK_times_L2_integrable {d:ℕ} (t:ℝ) (ht:0<t) (i:Fin d) (x:HeatSpace d)
    {f:HeatSpace d→ℂ} (hf:Measurable f) (hL:complexInputEnergy 2 f<⊤) :
    Integrable (fun y=>((heatDK t i x y:ℝ):ℂ)*f y) := by
  have hm : Measurable (heatDK t i x) := by unfold heatDK heatKernel heat1; fun_prop
  refine ⟨((Complex.continuous_ofReal.measurable.comp hm).mul hf).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have he (y:HeatSpace d) : ‖(heatDK t i x y:ℂ)*f y‖ₑ=‖heatDK t i x y‖ₑ*‖f y‖ₑ := by
    rw [enorm_mul,← ofReal_norm_eq_enorm,Complex.norm_real,ofReal_norm_eq_enorm]
  simp_rw [he]
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
    (hm.enorm.aemeasurable) hf.enorm.aemeasurable
  apply lt_of_le_of_lt hH
  have h1 := heatDK_row_sq_finite t ht i x
  have h2 : ∫⁻ y:HeatSpace d,‖f y‖ₑ^(2:ℝ)<⊤ := hL
  exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) h1.ne)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) h2.ne))

def L2cutSet {d:ℕ} (f:HeatSpace d→ℂ) (n:ℕ) : Set (HeatSpace d) :=
  Metric.closedBall 0 n ∩ {y | ‖f y‖≤n}

def L2cut {d:ℕ} (f:HeatSpace d→ℂ) (n:ℕ) : HeatSpace d→ℂ := (L2cutSet f n).indicator f

lemma L2cutSet_measurable {d:ℕ} {f:HeatSpace d→ℂ} (hf:Measurable f) (n:ℕ) :
    MeasurableSet (L2cutSet f n) := measurableSet_closedBall.inter
      (measurableSet_le hf.norm measurable_const)

lemma L2cut_measurable {d:ℕ} {f:HeatSpace d→ℂ} (hf:Measurable f) (n:ℕ) :
    Measurable (L2cut f n) := hf.indicator (L2cutSet_measurable hf n)

lemma L2cut_integrable {d:ℕ} {f:HeatSpace d→ℂ} (hf:Measurable f) (n:ℕ) :
    Integrable (L2cut f n) := by
  have hs:=L2cutSet_measurable hf n
  rw [L2cut,integrable_indicator_iff hs]
  have hm : volume (L2cutSet f n)≠⊤ := ne_top_of_le_ne_top
    (isCompact_closedBall (0:HeatSpace d) n).measure_ne_top (measure_mono inter_subset_left)
  apply (integrableOn_const (C:=(n:ℝ)) hm).mono' hf.aestronglyMeasurable
  filter_upwards [ae_restrict_mem hs] with y hy
  exact hy.2

lemma L2cut_norm_le {d:ℕ} (f:HeatSpace d→ℂ) (n:ℕ) (y:HeatSpace d) :
    ‖L2cut f n y‖≤‖f y‖ := by
  unfold L2cut
  by_cases h:y∈L2cutSet f n
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h,norm_zero]; exact norm_nonneg _

lemma L2cut_eventually_eq {d:ℕ} (f:HeatSpace d→ℂ) (y:HeatSpace d) :
    ∀ᶠ n:ℕ in atTop,L2cut f n y=f y := by
  obtain ⟨N,hN⟩:=exists_nat_gt (max ‖y‖ ‖f y‖)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hnR : (N:ℝ)≤n:=by exact_mod_cast hn
  have hy : ‖y‖≤n:=((le_max_left _ _).trans hN.le).trans hnR
  have hf : ‖f y‖≤n:=((le_max_right _ _).trans hN.le).trans hnR
  apply indicator_of_mem
  exact ⟨by simpa [Metric.mem_closedBall,dist_zero_right] using hy,hf⟩

lemma heatGrad_L2cut_limit {d:ℕ} (t:ℝ) (ht:0<t) {f:HeatSpace d→ℂ}
    (hfm:Measurable f) (hf:complexInputEnergy 2 f<⊤) (i:Fin d) (x:HeatSpace d) :
    Tendsto (fun n=>heatGrad t (L2cut f n) i x) atTop (𝓝 (heatGrad t f i x)) := by
  let F (n:ℕ) (y:HeatSpace d) := (heatDK t i x y:ℂ)*L2cut f n y
  let H (y:HeatSpace d) := (heatDK t i x y:ℂ)*f y
  have hm : Measurable (heatDK t i x) := by unfold heatDK heatKernel heat1; fun_prop
  have hI : Integrable H:=heatDK_times_L2_integrable t ht i x hfm hf
  have h := tendsto_integral_of_dominated_convergence (F:=F) (f:=H) (fun y=>‖H y‖)
    (fun n=>((Complex.continuous_ofReal.measurable.comp hm).mul (L2cut_measurable hfm n)).aestronglyMeasurable)
    hI.norm
    (fun n=>Eventually.of_forall fun y=>by dsimp [F,H]; rw [norm_mul,norm_mul]; exact mul_le_mul_of_nonneg_left (L2cut_norm_le f n y) (norm_nonneg _))
    (Eventually.of_forall fun y=>tendsto_const_nhds.congr' ((L2cut_eventually_eq f y).mono fun n hn=>by dsimp [F,H]; rw [hn]))
  exact h

lemma heatGradSq_L2cut_limit {d:ℕ} (t:ℝ) (ht:0<t) {f:HeatSpace d→ℂ}
    (hfm:Measurable f) (hf:complexInputEnergy 2 f<⊤) (x:HeatSpace d) :
    Tendsto (fun n=>ENNReal.ofReal (heatGradSq t (L2cut f n) x)) atTop
      (𝓝 (ENNReal.ofReal (heatGradSq t f x))) := by
  apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
  unfold heatGradSq
  exact tendsto_finset_sum _ fun i _=>((heatGrad_L2cut_limit t ht hfm hf i x).norm.pow 2)

theorem heat_l2_upper_measurable {d:ℕ} (lam:ℝ) (hla:0≤lam)
    {f:HeatSpace d→ℂ} (hfm:Measurable f) (hL:complexInputEnergy 2 f<⊤) :
    squareOutputEnergy 2 lam f≤(1/2:ℝ≥0∞)*complexInputEnergy 2 f := by
  let μ : Measure (ℝ×HeatSpace d) := (volume.restrict (Ioi (0:ℝ))).prod volume
  let V (g:HeatSpace d→ℂ) (tx:ℝ×HeatSpace d) := ENNReal.ofReal (heatGradSq tx.1 g tx.2)
  have hμg (g:HeatSpace d→ℂ) (hg:Measurable g) :
      squareOutputEnergy 2 lam g=∫⁻ tx,V g tx ∂μ := by
    rw [aperture_energy_equal lam hla hg]
    exact (lintegral_prod_of_measurable _ ((heatGradSq_joint_measurable hg).ennreal_ofReal)).symm
  have hcut (n:ℕ) : complexInputEnergy 2 (L2cut f n)≤complexInputEnergy 2 f := by
    unfold complexInputEnergy
    apply lintegral_mono
    intro y
    change ‖L2cut f n y‖ₑ^(2:ℝ)≤‖f y‖ₑ^(2:ℝ)
    rw [← ofReal_norm_eq_enorm,← ofReal_norm_eq_enorm]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (L2cut_norm_le f n y)) (by norm_num)
  have hB (n:ℕ) : ∫⁻ tx,V (L2cut f n) tx ∂μ≤(1/2:ℝ≥0∞)*complexInputEnergy 2 f := by
    rw [← hμg _ (L2cut_measurable hfm n)]
    exact (heat_l2_upper_l1 lam hla (L2cut_integrable hfm n) (L2cut_measurable hfm n)).trans
      (mul_le_mul_left' (hcut n) _)
  have hAE : ∀ᵐ tx:ℝ×HeatSpace d ∂μ,0<tx.1 :=
    (Measure.quasiMeasurePreserving_fst (μ:=volume.restrict (Ioi (0:ℝ))) (ν:=(volume:Measure (HeatSpace d)))).ae (ae_restrict_mem measurableSet_Ioi)
  have he : ∀ᵐ tx ∂μ, V f tx=liminf (fun n=>V (L2cut f n) tx) atTop := by
    filter_upwards [hAE] with tx ht
    exact (heatGradSq_L2cut_limit tx.1 ht hfm hL tx.2).liminf_eq.symm
  rw [hμg _ hfm,lintegral_congr_ae he]
  apply (lintegral_liminf_le (fun n=>(heatGradSq_joint_measurable (L2cut_measurable hfm n)).ennreal_ofReal)).trans
  apply Filter.liminf_le_of_le (by isBoundedDefault)
  intro b hb
  obtain ⟨n,hn⟩:=hb.exists
  exact hn.trans (hB n)

theorem heat_l2_upper_actual {d:ℕ} (lam:ℝ) (hla:0≤lam) :
    heatAdmissible d 2 lam (ENNReal.ofReal (1/Real.sqrt 2)) := by
  intro f hf
  let g := hf.aestronglyMeasurable.mk f
  have hgm : Measurable g:=hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have he:f=ᵐ[volume]g:=hf.aestronglyMeasurable.ae_eq_mk
  have hfin : complexInputEnergy 2 f<⊤ := by
    unfold complexInputEnergy
    have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (by norm_num : ENNReal.ofReal 2≠0) ENNReal.ofReal_ne_top hf.2
    simpa using h
  rw [actualOutputEnergy_ae_congr 2 lam he,actualInputEnergy_ae_congr 2 he]
  have hfin' : complexInputEnergy 2 g<⊤ := by rwa [← actualInputEnergy_ae_congr 2 he]
  have hc : ENNReal.ofReal (1/Real.sqrt 2)^(2:ℝ)=1/2 := by
    rw [ENNReal.rpow_two,← ENNReal.ofReal_pow (by positivity)]
    have hr:(1/Real.sqrt 2)^2=1/2 := by rw [div_pow,Real.sq_sqrt (by norm_num)]; norm_num
    rw [hr,show (1/2:ℝ)=2⁻¹ by norm_num,ENNReal.ofReal_inv_of_pos (by norm_num : 0<(2:ℝ))]; norm_num
  rw [hc]
  exact heat_l2_upper_measurable lam hla hgm hfin'

end
end R245
namespace R245
open MeasureTheory Set Filter Finset Complex ProbabilityTheory
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1600000

lemma gaussInput_integrable (d:ℕ) : Integrable (gaussInput d) := by
  apply (gaussWeight_integrable (d:=d) (p:=1) (by norm_num)).mono'
    (gaussInput_measurable d).aestronglyMeasurable
  filter_upwards with x
  rw [gaussInput_norm]
  unfold gaussWeight
  norm_num

lemma gaussWeightMass_scale (d:ℕ) (u:ℝ) (hu:0<u) :
    gaussWeightMass (2/u) d=u^((d:ℝ)/2)*gaussWeightMass 2 d := by
  unfold gaussWeightMass gaussWeightMass1
  have he : Real.sqrt (2*Real.pi/(2/u))=Real.sqrt u*Real.sqrt (2*Real.pi/2) := by
    rw [← Real.sqrt_mul hu.le]
    congr 1
    field_simp [ne_of_gt hu]
    ring
  rw [he,mul_pow,Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul hu.le]
  congr 1
  ring

lemma gaussHeat_energy (d:ℕ) {t:ℝ} (ht:0<t) :
    (heatPair t (gaussInput d)).re=(1+2*t)^(-(d:ℝ)/2)*gaussWeightMass 2 d := by
  rw [← (heat_energy_pair t ht (gaussInput_integrable d) (gaussInput_measurable d)).2]
  let u:=1+2*t
  have hu:0<u:=by dsimp [u]; positivity
  have he (x:HeatSpace d) : ‖heatP t (gaussInput d) x‖^2=u^(-(d:ℝ))*gaussWeight (2/u) x := by
    rw [heatP_gauss t x ht,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (gaussMass_pos _ _ _ ht (by norm_num)),
      gaussMass_exp _ _ _ ht (by norm_num)]
    have huEq : 1+4*(1/2:ℝ)*t=u:=by dsimp [u]; ring
    rw [huEq,mul_pow,← Real.rpow_natCast,← Real.rpow_mul hu.le,← Real.exp_nat_mul]
    unfold gaussWeight
    congr 1
    · ring_nf
    · congr 1
      ring
  simp_rw [he]
  rw [integral_const_mul,gaussWeight_mass (by positivity : 0<2/u),gaussWeightMass_scale d u hu]
  rw [← mul_assoc,← Real.rpow_add hu]
  dsimp [u]
  congr 2 <;> ring

lemma gauss_l2_ratio_window (d:ℕ) {a b:ℝ} (ha:0<a) (hab:a≤b) :
    ∫⁻ t in Ioc a b,∫⁻ x:HeatSpace d,ENNReal.ofReal (heatGradSq t (gaussInput d) x)=
      ENNReal.ofReal (((1+2*a)^(-(d:ℝ)/2)-(1+2*b)^(-(d:ℝ)/2))/2*gaussWeightMass 2 d) := by
  rw [heat_grad_interval_ENNReal ha hab (gaussInput_integrable d) (gaussInput_measurable d),gaussHeat_energy d ha,
    gaussHeat_energy d (ha.trans_le hab)]
  congr 1
  ring

/-- Exact Gaussian saturation of the aperture-independent squared
energy for every positive dimension and every nonnegative aperture. -/
theorem gauss_l2_exact {d:ℕ} (hd:0<d) (lam:ℝ) (hla:0≤lam) :
    squareOutputEnergy 2 lam (gaussInput d)=(1/2:ℝ≥0∞)*complexInputEnergy 2 (gaussInput d) := by
  apply le_antisymm (heat_l2_upper_l1 lam hla (gaussInput_integrable d) (gaussInput_measurable d))
  rw [aperture_energy_equal lam hla (gaussInput_measurable d),gaussInput_energy d (by norm_num : 0<(2:ℝ))]
  let M:=gaussWeightMass 2 d
  have hM:0<M:=gaussWeightMass_pos (by norm_num) d
  have hdp:0<(d:ℝ):=by exact_mod_cast hd
  let A (n:ℕ):ℝ:=1/((n:ℝ)+1)
  let B (n:ℕ):ℝ:=(n:ℝ)+1
  let G (n:ℕ):ℝ≥0∞:=ENNReal.ofReal (((1+2*A n)^(-(d:ℝ)/2)-(1+2*B n)^(-(d:ℝ)/2))/2*M)
  have hA : Tendsto A atTop (𝓝 0) := by
    dsimp [A]
    simpa only [Function.comp_def,one_div] using tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1:ℝ) (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have hB : Tendsto B atTop atTop := by dsimp [B]; exact tendsto_atTop_add_const_right atTop (1:ℝ) (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hA' : Tendsto (fun n=>(1+2*A n)^(-(d:ℝ)/2)) atTop (𝓝 1) := by
    have H : Tendsto (fun n=>1+2*A n) atTop (𝓝 (1+2*0)) := tendsto_const_nhds.add (hA.const_mul 2)
    simpa using H.rpow_const (Or.inl (by norm_num : (1:ℝ)+2*0≠0))
  have hB' : Tendsto (fun n=>(1+2*B n)^(-(d:ℝ)/2)) atTop (𝓝 0) := by
    have h : Tendsto (fun n=>1+2*B n) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (hB.const_mul_atTop (by norm_num))
    simpa only [Function.comp_def,neg_div] using (tendsto_rpow_neg_atTop (by linarith : 0<(d:ℝ)/2)).comp h
  have hG : Tendsto G atTop (𝓝 ((1/2:ℝ≥0∞)*ENNReal.ofReal M)) := by
    have H := ((hA'.sub hB').div_const 2).mul_const M
    have H' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp H
    simpa only [sub_zero,ENNReal.ofReal_mul (by norm_num : 0≤(1/2:ℝ)),
      ENNReal.ofReal_div_of_pos (by norm_num : 0<(2:ℝ)),ENNReal.ofReal_one,ENNReal.ofReal_ofNat] using H'
  apply le_of_tendsto hG
  filter_upwards with n
  have ha : 0<A n:=by dsimp [A]; positivity
  have hab : A n≤B n:=by dsimp [A,B]; apply (div_le_iff₀ (by positivity : 0<(n:ℝ)+1)).2; nlinarith
  change ENNReal.ofReal (((1+2*A n)^(-(d:ℝ)/2)-(1+2*B n)^(-(d:ℝ)/2))/2*gaussWeightMass 2 d)≤_
  rw [← gauss_l2_ratio_window d ha hab]
  exact lintegral_mono' (Measure.restrict_mono (fun t ht=>ha.trans ht.1) le_rfl) le_rfl

/-- The exact p=2 actual operator norm (positive Euclidean dimensions)
with no heat-analytic assumptions. -/
theorem actual_p2_norm {d:ℕ} (hd:0<d) (lam:ℝ) (hla:0≤lam) :
    actualOpNorm d 2 lam=ENNReal.ofReal (1/Real.sqrt 2) := by
  apply le_antisymm
  · exact sInf_le (heat_l2_upper_actual lam hla)
  · apply le_sInf
    intro C hC
    have hAd := hC (gaussInput d) (gaussInput_memLp d (by norm_num))
    rw [gauss_l2_exact hd lam hla,gaussInput_energy d (by norm_num : 0<(2:ℝ))] at hAd
    have hc : (1/2:ℝ≥0∞)≤C^(2:ℝ) := (ENNReal.mul_le_mul_right
      (by exact ENNReal.ofReal_ne_zero_iff.mpr (gaussWeightMass_pos (by norm_num) d))
      ENNReal.ofReal_ne_top).1 hAd
    have h := ENNReal.rpow_le_rpow hc (by norm_num : 0≤(1/2:ℝ))
    rw [← ENNReal.rpow_mul,show (2:ℝ)*(1/2)=1 by norm_num,ENNReal.rpow_one] at h
    have he : (1/2:ℝ≥0∞)^(1/2:ℝ)=ENNReal.ofReal (1/Real.sqrt 2) := by
      rw [← show ENNReal.ofReal (1/2:ℝ)=(1/2:ℝ≥0∞) by
        rw [ENNReal.ofReal_div_of_pos (by norm_num :0<(2:ℝ))]; norm_num,
        ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num),← Real.sqrt_eq_rpow,
        Real.sqrt_div (by norm_num),Real.sqrt_one]
    rwa [he] at h

end
end R245
#print axioms R245.aperture_energy_equal
#print axioms R245.heat_energy_interval
#print axioms R245.heat_l2_upper_actual
#print axioms R245.gauss_l2_exact
#print axioms R245.actual_p2_norm
