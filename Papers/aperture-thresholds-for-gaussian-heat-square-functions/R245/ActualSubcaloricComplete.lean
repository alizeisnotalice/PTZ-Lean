import R245.ActualFCore
namespace R245
open MeasureTheory Set Filter Finset Complex ProbabilityTheory
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000

section KernelIntegral
variable {X:Type*} [MeasurableSpace X] {μ:Measure X} [SigmaFinite μ]
lemma kernel_column_integrable {K:X→X→ℝ} (hK:Measurable (Function.uncurry K))
    (A:ℝ≥0∞) (hA:A≠⊤) (hCol:∀ y,∫⁻ x,‖K x y‖ₑ ∂μ≤A)
    {g:X→ℝ} (hg:Integrable g μ) (hgm:Measurable g) :
    Integrable (fun z:X×X=>K z.1 z.2*g z.2) (μ.prod μ) := by
  have hm : Measurable (fun z:X×X=>K z.1 z.2*g z.2) :=
    hK.mul (hgm.comp measurable_snd)
  refine ⟨hm.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm,lintegral_prod_symm' _ hm.enorm]
  have hpt (y:X) : (∫⁻ x,‖K x y*g y‖ₑ ∂μ)≤A*‖g y‖ₑ := by
    simp_rw [enorm_mul]
    have hM : Measurable (fun x=>‖K x y‖ₑ) := (hK.comp measurable_prodMk_right).enorm
    rw [lintegral_mul_const _ hM]
    exact mul_le_mul_right' (hCol _) _
  apply lt_of_le_of_lt (lintegral_mono hpt)
  rw [lintegral_const_mul _ hgm.enorm]
  exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hA (hasFiniteIntegral_iff_enorm.mp hg.2).ne)

theorem kernel_column_Fubini {K:X→X→ℝ} (hK:Measurable (Function.uncurry K))
    (A:ℝ≥0∞) (hA:A≠⊤) (hCol:∀ y,∫⁻ x,‖K x y‖ₑ ∂μ≤A)
    {g:X→ℝ} (hg:Integrable g μ) (hgm:Measurable g) :
    Integrable (fun x=>∫ y,K x y*g y ∂μ) μ ∧
    (∫ x,∫ y,K x y*g y ∂μ ∂μ)=∫ y,(∫ x,K x y ∂μ)*g y ∂μ := by
  have hI:=kernel_column_integrable hK A hA hCol hg hgm
  refine ⟨hI.integral_prod_left,?_⟩
  rw [integral_integral_swap hI]
  simp_rw [integral_mul_const]
end KernelIntegral

theorem heatR_integral_mass {d:ℕ} (t:ℝ) (ht:0≤t) {g:HeatSpace d→ℝ}
    (hg:Integrable g) (hgm:Measurable g) :
    Integrable (heatR t g)∧(∫ x:HeatSpace d,heatR t g x)=(∫ x:HeatSpace d,g x) := by
  by_cases hz:t=0
  · subst t
    have he : heatR 0 g=g:=by funext x; simp [heatR]
    rw [he]
    exact ⟨hg,rfl⟩
  have hp:=lt_of_le_of_ne ht (Ne.symm hz)
  have hK : Measurable (Function.uncurry (heatKernel d t)) := by
    unfold Function.uncurry heatKernel heat1; fun_prop
  have hCol (y:HeatSpace d) : ∫⁻ x:HeatSpace d,‖heatKernel d t x y‖ₑ≤1 := by
    simp_rw [← ofReal_norm_eq_enorm,Real.norm_eq_abs,abs_of_nonneg (heatKernel_nonneg _ _ _),
      heatKernel_symm t _ y]
    exact (heatDensity_mass t y hp).le
  obtain ⟨hI,hE⟩:=kernel_column_Fubini hK 1 ENNReal.one_ne_top hCol hg hgm
  have he (y:HeatSpace d) : ∫ x:HeatSpace d,heatKernel d t x y=1 := by
    simp_rw [heatKernel_symm t _ y]
    exact heatKernel_mass t y hp
  simp_rw [he,one_mul] at hE
  have he' : heatR t g=(fun x=>∫ y,heatKernel d t x y*g y):=by funext x; simp [heatR,hz]
  rw [he']
  exact ⟨hI,hE⟩

lemma heatDtK_col_zero {d:ℕ} (t:ℝ) (ht:0<t) (y:HeatSpace d) :
    ∫ x:HeatSpace d,heatDtK t x y=0 := by
  have he (x:HeatSpace d) : heatDtK t x y=heatDtK t y x := by
    unfold heatDtK
    rw [heatKernel_symm t x y]
    congr 3
    unfold radiusSq
    simp only [Pi.sub_apply]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp_rw [he]
  have H := heatR_time_kernel_deriv t ht (g:=fun _:HeatSpace d=>1) measurable_const 1 (by norm_num) (by simp) y
  have H1 : HasDerivAt (fun u:ℝ=>heatR u (fun _:HeatSpace d=>1) y) 0 t := by
    apply (hasDerivAt_const t (1:ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with u hu
    have hup:0<u:=hu
    simp [heatR,ne_of_gt hup,heatKernel_mass _ _ hup]
  have h := H.unique H1
  simpa [heatR_Dt] using h

theorem heatRDt_integral_zero {d:ℕ} (t:ℝ) (ht:0<t) {g:HeatSpace d→ℝ}
    (hg:Integrable g) (hgm:Measurable g) :
    Integrable (heatR_Dt t g)∧(∫ x:HeatSpace d,heatR_Dt t g x)=0 := by
  obtain ⟨C,hC,hbound⟩:=heatKernel_all_envelopes (d:=d) ht le_rfl
  have hK : Measurable (Function.uncurry (heatDtK (d:=d) t)) := by
    unfold Function.uncurry heatDtK heatKernel heat1 radiusSq; fun_prop
  have hCol (y:HeatSpace d) : ∫⁻ x:HeatSpace d,‖heatDtK t x y‖ₑ≤ENNReal.ofReal C := by
    calc
      _ ≤ ∫⁻ x:HeatSpace d,ENNReal.ofReal C*heatDensity (2*t) y x := by
        apply lintegral_mono
        intro x
        change ‖heatDtK t x y‖ₑ≤ENNReal.ofReal C*heatDensity (2*t) y x
        rw [← ofReal_norm_eq_enorm,Real.norm_eq_abs,heatDensity,← ENNReal.ofReal_mul hC.le,heatKernel_symm _ y x]
        exact ENNReal.ofReal_le_ofReal ((hbound t ⟨le_rfl,le_rfl⟩ x y).2.1)
      _ = _ := by rw [lintegral_const_mul _ (heatDensity_section_measurable _ _),heatDensity_mass _ _ (by positivity),mul_one]
  obtain ⟨hI,hE⟩:=kernel_column_Fubini hK (ENNReal.ofReal C) ENNReal.ofReal_ne_top hCol hg hgm
  simp_rw [heatDtK_col_zero t ht,zero_mul,integral_zero] at hE
  exact ⟨hI,hE⟩

/-- The total Laplacian of genuine bounded coordinate-C² data vanishes
when the function and its Laplacian are integrable, proved by heat
smoothing and kernel stationarity (no boundary limiting shortcut). -/
theorem integrated_laplacian_zero {d:ℕ} {g:HeatSpace d→ℝ} {g1 g2:Fin d→HeatSpace d→ℝ}
    (hg:Measurable g) (hg1:∀ i,Measurable (g1 i)) (hg2:∀ i,Measurable (g2 i))
    (hI:Integrable g) (hI2:∀ i,Integrable (g2 i))
    (M M1 M2:ℝ) (hM:0≤M) (hM1:0≤M1) (hM2:0≤M2)
    (hgb:∀ y,|g y|≤M) (hg1b:∀ i y,|g1 i y|≤M1) (hg2b:∀ i y,|g2 i y|≤M2)
    (hderiv:∀ i y h,HasDerivAt (fun h=>g (coordLine y i h)) (g1 i (coordLine y i h)) h)
    (hderiv2:∀ i y h,HasDerivAt (fun h=>g1 i (coordLine y i h)) (g2 i (coordLine y i h)) h) :
    ∫ x:HeatSpace d,∑ i,g2 i x=0 := by
  have hsumI : Integrable (fun y:HeatSpace d=>∑ i,g2 i y) :=
    integrable_finset_sum _ fun i _=>hI2 i
  have hsumM : Measurable (fun y:HeatSpace d=>∑ i,g2 i y) :=
    Finset.measurable_sum _ fun i _=>hg2 i
  rw [← (heatR_integral_mass 1 (by norm_num) hsumI hsumM).2]
  have he (x:HeatSpace d) : heatR 1 (fun y=>∑ i,g2 i y) x=heatR_Dt 1 g x :=
    (heatR_time_commute 1 (by norm_num) hg hg1 hg2 M M1 M2 hM hM1 hM2 hgb hg1b hg2b x hderiv hderiv2).symm
  simp_rw [he]
  exact (heatRDt_integral_zero 1 (by norm_num) hI hg).2

end
end R245
namespace R245
open MeasureTheory Set Filter Finset Complex ProbabilityTheory
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000

lemma heatR_family_joint_measurable {d:ℕ} (lam:ℝ) {g:ℝ→HeatSpace d→ℝ}
    (hg:Measurable (Function.uncurry g)) :
    Measurable (fun tx:ℝ×HeatSpace d=>heatR (lam*tx.1) (g tx.1) tx.2) := by
  unfold heatR
  apply Measurable.ite
  · exact measurableSet_eq_fun (measurable_const.mul measurable_fst) measurable_const
  · exact hg
  · let K : (ℝ×HeatSpace d)×HeatSpace d→ℝ := fun z=>heatKernel d (lam*z.1.1) z.1.2 z.2
    let G : (ℝ×HeatSpace d)×HeatSpace d→ℝ := fun z=>g z.1.1 z.2
    have hK:Measurable K := by dsimp [K]; unfold heatKernel heat1; fun_prop
    have hG:Measurable G := hg.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    exact (hK.mul hG).stronglyMeasurable.integral_prod_right'.measurable

lemma heatF_joint_measurable {d:ℕ} (lam:ℝ) {f:HeatSpace d→ℂ} (hf:Measurable f) :
    Measurable (fun tx:ℝ×HeatSpace d=>heatF lam tx.1 f tx.2) :=
  heatR_family_joint_measurable lam (g:=fun t=>heatG t f) (heatG_joint_measurable hf)
lemma heatF1_joint_measurable {d:ℕ} (lam:ℝ) (i:Fin d) {f:HeatSpace d→ℂ} (hf:Measurable f) :
    Measurable (fun tx:ℝ×HeatSpace d=>heatF1 lam tx.1 f i tx.2) :=
  heatR_family_joint_measurable lam (g:=fun t=>heatG1 t f i) (heatG1_joint_measurable i hf)
lemma heatF2_joint_measurable {d:ℕ} (lam:ℝ) (i:Fin d) {f:HeatSpace d→ℂ} (hf:Measurable f) :
    Measurable (fun tx:ℝ×HeatSpace d=>heatF2 lam tx.1 f i tx.2) :=
  heatR_family_joint_measurable lam (g:=fun t=>heatG2 t f i) (heatG2_joint_measurable i hf)
lemma heatFT_joint_measurable {d:ℕ} (lam:ℝ) {f:HeatSpace d→ℂ} (hf:Measurable f) :
    Measurable (fun tx:ℝ×HeatSpace d=>heatFT lam tx.1 f tx.2) := by
  unfold heatFT
  exact (measurable_const.mul (Finset.measurable_sum _ fun i _=>heatF2_joint_measurable lam i hf)).add
    (heatR_family_joint_measurable lam (g:=fun t=>heatGT t f) (heatGT_joint_measurable hf))
lemma heatQReal_joint_measurable {d:ℕ} (lam:ℝ) {f:HeatSpace d→ℂ} (hf:Measurable f) :
    Measurable (fun tx:ℝ×HeatSpace d=>heatQReal lam tx.1 f tx.2) :=
  heatR_family_joint_measurable lam (g:=fun t=>heatGradSq t f) (heatGradSq_joint_measurable hf)

lemma heatR_integrand_integrable_L1 {d:ℕ} (t:ℝ) (ht:0<t) {g:HeatSpace d→ℝ} (hg:Integrable g)
    (hgm:Measurable g) (x:HeatSpace d) : Integrable (fun y=>heatKernel d t x y*g y) := by
  have hm : Measurable (heatKernel d t x) := by unfold heatKernel heat1; fun_prop
  apply (hg.norm.const_mul (heatPref d t)).mono' ((hm.mul hgm).aestronglyMeasurable)
  filter_upwards with y
  change ‖heatKernel d t x y*g y‖≤_
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (heatKernel_nonneg _ _ _)]
  exact mul_le_mul_of_nonneg_right (heatKernel_upper t ht x y) (abs_nonneg _)

lemma heatR_L1_bound {d:ℕ} (t:ℝ) (ht:0<t) {g:HeatSpace d→ℝ}
    (hg:Integrable g) (hgm:Measurable g) (x:HeatSpace d) :
    |heatR t g x|≤heatPref d t*(∫ y,‖g y‖) := by
  unfold heatR; rw [if_neg (ne_of_gt ht)]
  calc
    _ = ‖∫ y,heatKernel d t x y*g y‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ y,‖heatKernel d t x y*g y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y,heatPref d t*‖g y‖ := by
      apply integral_mono (heatR_integrand_integrable_L1 t ht hg hgm x).norm (hg.norm.const_mul _)
      intro y
      change ‖heatKernel d t x y*g y‖≤_
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (heatKernel_nonneg _ _ _),← Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (heatKernel_upper t ht x y) (norm_nonneg _)
    _ = _ := integral_const_mul _ _

lemma heatR_point_measurable {d:ℕ} (t:ℝ) {g:HeatSpace d→ℝ} (hg:Measurable g) :
    Measurable (heatR t g) :=
  by
    have hh := heatR_family_joint_measurable 1 (g:=fun _=>g) (by exact hg.comp measurable_snd)
    simp only [one_mul] at hh
    exact measurable_time_section (fun tx:ℝ×HeatSpace d=>heatR tx.1 g tx.2) hh t

lemma heatR_interval_dominated {d:ℕ} {a b t:ℝ} (ha:0<a) (hat:a≤t) (htb:t≤b)
    {g H:HeatSpace d→ℝ} (hgm:Measurable g) (hHm:Measurable H) (hHi:Integrable H)
    (hHn:∀ y,0≤H y) (hdom:∀ y,|g y|≤H y)
    (C:ℝ) (hC:0≤C) (hK:∀ x y:HeatSpace d,heatKernel d t x y≤C*heatKernel d (2*b) x y)
    (x:HeatSpace d) : |heatR t g x|≤C*heatR (2*b) H x := by
  have ht:=ha.trans_le hat
  have hb:=ht.trans_le htb
  have hg:Integrable g := hHi.mono' hgm.aestronglyMeasurable (Eventually.of_forall fun y=>by simpa only [Real.norm_eq_abs] using hdom y)
  simp only [heatR,if_neg (ne_of_gt ht),if_neg (ne_of_gt (by positivity :0<2*b))]
  calc
    _ = ‖∫ y,heatKernel d t x y*g y‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ y,‖heatKernel d t x y*g y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y,C*(heatKernel d (2*b) x y*H y) := by
      apply integral_mono (heatR_integrand_integrable_L1 t ht hg hgm x).norm
        ((heatR_integrand_integrable_L1 _ (by positivity) hHi hHm x).const_mul C)
      intro y
      change ‖heatKernel d t x y*g y‖≤_
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (heatKernel_nonneg _ _ _)]
      change heatKernel d t x y*|g y|≤C*(heatKernel d (2*b) x y*H y)
      rw [← mul_assoc]
      exact mul_le_mul (hK x y) (hdom y) (abs_nonneg _) (mul_nonneg hC (heatKernel_nonneg _ _ _))
    _ = _ := integral_const_mul _ _

/-- Local actual L¹ envelope for all squared heat observables, from a
wider fixed Gaussian probability average of |f|. -/
theorem heatG_L1_envelope {d:ℕ} {a b:ℝ} (ha:0<a) (hab:a≤b)
    {f:HeatSpace d→ℂ} (hf:Integrable f) (hfm:Measurable f) :
    ∃ H:HeatSpace d→ℝ, Measurable H ∧ Integrable H ∧ (∀ y,0≤H y) ∧
      (∃ B:ℝ,0≤B∧∀ y,H y≤B) ∧
      ∀ t∈Icc a b,∀ y,|heatG t f y|≤H y∧|heatGT t f y|≤H y∧
        heatGradSq t f y≤H y∧∀ i:Fin d,|heatG1 t f i y|≤H y∧|heatG2 t f i y|≤H y := by
  obtain ⟨C,hC,hbound⟩:=heatKernel_all_envelopes (d:=d) ha hab
  obtain ⟨B,hB,hBnd⟩:=heat_complex_bounded_all ha hab hf
  have hb:=ha.trans_le hab
  let H0:=heatR (2*b) (fun y=>‖f y‖)
  have hH0m : Measurable H0:=heatR_point_measurable _ hfm.norm
  have hH0i : Integrable H0:=(heatR_integral_mass _ (by positivity) hf.norm hfm.norm).1
  have hH0n (y:HeatSpace d) : 0≤H0 y:=heatR_nonneg _ _ (fun _=>norm_nonneg _) _
  let L:ℝ:=(4+(d:ℝ))*B*C
  have hL:0≤L:=by dsimp [L]; positivity
  let H:=fun y=>L*H0 y
  have hHm:Measurable H:=measurable_const.mul hH0m
  have hHi:Integrable H:=hH0i.const_mul L
  have hHn (y:HeatSpace d):0≤H y:=mul_nonneg hL (hH0n y)
  refine ⟨H,hHm,hHi,hHn,⟨L*(heatPref d (2*b)*(∫ y,‖f y‖)),by
    have h0:0≤∫ y:HeatSpace d,‖f y‖:=integral_nonneg fun _=>norm_nonneg _
    have h1:=heatPref_pos d (by positivity :0<2*b)
    positivity,?_⟩,?_⟩
  · intro y
    apply mul_le_mul_of_nonneg_left _ hL
    have h := heatR_L1_bound (2*b) (by positivity) hf.norm hfm.norm y
    rw [abs_of_nonneg (hH0n y)] at h
    simpa only [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] using h
  intro t ht y
  have htp:=ha.trans_le ht.1
  have hgen (K:HeatSpace d→ℝ) (hK:Measurable K)
      (hKb:∀ z,|K z|≤C*heatKernel d (2*b) y z) :
      ‖∫ z,(K z:ℂ)*f z‖≤C*H0 y := by
    have hI : Integrable (fun z=>(K z:ℂ)*f z) := by
      apply ((heatR_integrand_integrable_L1 (2*b) (by positivity) hf.norm hfm.norm y).const_mul C).mono'
        ((Complex.continuous_ofReal.measurable.comp hK).aestronglyMeasurable.mul hf.aestronglyMeasurable)
      filter_upwards with z
      change ‖(K z:ℂ)*f z‖≤_
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hKb z) (norm_nonneg _)
    calc
      _ ≤ ∫ z,‖(K z:ℂ)*f z‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ z,C*(heatKernel d (2*b) y z*‖f z‖) := by
        apply integral_mono hI.norm ((heatR_integrand_integrable_L1 _ (by positivity) hf.norm hfm.norm y).const_mul C)
        intro z
        change ‖(K z:ℂ)*f z‖≤_
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
        change |K z| *‖f z‖≤C*(heatKernel d (2*b) y z*‖f z‖)
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hKb z) (norm_nonneg _)
      _ = _ := by rw [integral_const_mul]; unfold H0 heatR; rw [if_neg (ne_of_gt (by positivity:0<2*b))]
  have hp : ‖heatP t f y‖≤C*H0 y := by
    rw [heatP,if_neg (ne_of_gt htp)]
    apply hgen
    · unfold heatKernel heat1; fun_prop
    · intro z; rw [abs_of_nonneg (heatKernel_nonneg _ _ _)]; exact (hbound t ht y z).1
  have hT : ‖heatDt t f y‖≤C*H0 y := by
    unfold heatDt; apply hgen
    · unfold heatDtK heatKernel heat1 radiusSq; fun_prop
    · intro z; exact (hbound t ht y z).2.1
  have h1 (i:Fin d) : ‖heatGrad t f i y‖≤C*H0 y := by
    change ‖∫ z,(heatDK t i y z:ℂ)*f z‖≤_
    apply hgen
    · unfold heatDK heatKernel heat1; fun_prop
    · intro z; exact ((hbound t ht y z).2.2 i).1
  have h2 (i:Fin d) : ‖heatD2 t f i y‖≤C*H0 y := by
    unfold heatD2; apply hgen
    · unfold heatD2K heatKernel heat1; fun_prop
    · intro z; exact ((hbound t ht y z).2.2 i).2
  obtain ⟨hBp,hBT,hBi⟩:=hBnd t ht y
  have hinner (u v:ℂ) (hu:‖u‖≤B) (hv:‖v‖≤C*H0 y) :
      |⟪u,v⟫_ℝ|≤B*C*H0 y := by
    rw [← Real.norm_eq_abs]
    exact (norm_inner_le_norm _ _).trans (by rw [mul_assoc]; exact mul_le_mul hu hv (norm_nonneg _) hB.le)
  have hsq (u:ℂ) (hu:‖u‖≤B) (hv:‖u‖≤C*H0 y) : ‖u‖^2≤B*C*H0 y := by
    rw [pow_two,mul_assoc]
    exact mul_le_mul hu hv (norm_nonneg _) hB.le
  have hBC:0≤B*C*H0 y:=mul_nonneg (mul_nonneg hB.le hC.le) (hH0n y)
  refine ⟨?_,?_,?_,?_⟩
  · unfold heatG H L
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [hsq _ hBp hp,Nat.cast_nonneg (α:=ℝ) d]
  · unfold heatGT H L
    rw [abs_mul,abs_of_pos (by norm_num : 0<(2:ℝ))]
    nlinarith [hinner _ _ hBp hT,Nat.cast_nonneg (α:=ℝ) d]
  · unfold heatGradSq H L
    have hh:=Finset.sum_le_sum (fun i (_:i∈(Finset.univ:Finset (Fin d)))=>hsq _ (hBi i).1 (h1 i))
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
    nlinarith
  · intro i
    constructor
    · unfold heatG1 H L
      rw [abs_mul,abs_of_pos (by norm_num : 0<(2:ℝ))]
      nlinarith [hinner _ _ hBp (h1 i),Nat.cast_nonneg (α:=ℝ) d]
    · unfold heatG2 H L
      rw [abs_mul,abs_of_pos (by norm_num : 0<(2:ℝ))]
      have hh:=abs_add_le (‖heatGrad t f i y‖^2) ⟪heatP t f y,heatD2 t f i y⟫_ℝ
      rw [abs_of_nonneg (show 0≤‖heatGrad t f i y‖^2 from sq_nonneg _)] at hh
      nlinarith [hsq _ (hBi i).1 (h1 i),hinner _ _ hBp (h2 i),Nat.cast_nonneg (α:=ℝ) d]

end
end R245
namespace R245
open MeasureTheory Set Filter Finset Complex ProbabilityTheory
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000

theorem heatF_L1_envelope {d:ℕ} {a b:ℝ} (ha:0<a) (hab:a≤b) (lam:ℝ) (hla:0≤lam)
    {f:HeatSpace d→ℂ} (hf:Integrable f) (hfm:Measurable f) :
    ∃ H:HeatSpace d→ℝ, Measurable H ∧ Integrable H ∧ (∀ y,0≤H y) ∧
      (∃ B:ℝ,0≤B∧∀ y,H y≤B) ∧
      ∀ t∈Icc a b,∀ y,|heatF lam t f y|≤H y∧|heatFT lam t f y|≤H y∧
        heatQReal lam t f y≤H y∧∀ i:Fin d,|heatF1 lam t f i y|≤H y∧|heatF2 lam t f i y|≤H y := by
  obtain ⟨G,hGm,hGi,hGn,⟨B,hB,hGb⟩,hG⟩:=heatG_L1_envelope ha hab hf hfm
  by_cases hz:lam=0
  · subst lam
    refine ⟨G,hGm,hGi,hGn,⟨B,hB,hGb⟩,?_⟩
    intro t ht y
    simpa [heatF,heatFT,heatQReal,heatF1,heatF2,heatR] using hG t ht y
  have hlp:0<lam:=lt_of_le_of_ne hla (Ne.symm hz)
  have hb:=ha.trans_le hab
  obtain ⟨C,hC,hK⟩:=heatKernel_all_envelopes (d:=d) (by positivity : 0<lam*a)
    (mul_le_mul_of_nonneg_left hab hla)
  let G1:=heatR (2*(lam*b)) G
  have hG1m : Measurable G1:=heatR_point_measurable _ hGm
  have hG1i : Integrable G1:=(heatR_integral_mass _ (by positivity) hGi hGm).1
  have hG1n (y:HeatSpace d) : 0≤G1 y:=heatR_nonneg _ _ hGn _
  have hG1b (y:HeatSpace d) : G1 y≤B := by
    have hAbs := heatR_bounded (2*(lam*b)) (by positivity) hGm B hB (fun y=>by rw [abs_of_nonneg (hGn y)]; exact hGb y) y
    rwa [abs_of_nonneg (hG1n y)] at hAbs
  let L:ℝ:=(1+lam*(d:ℝ))*C
  have hL : 0≤L:=by dsimp [L]; positivity
  have hCL:C≤L:=by
    dsimp [L]
    have h:0≤lam*(d:ℝ):=by positivity
    exact le_mul_of_one_le_left hC.le (by linarith)
  let H:=fun y=>L*G1 y
  refine ⟨H,measurable_const.mul hG1m,hG1i.const_mul L,(fun y=>mul_nonneg hL (hG1n y)),
    ⟨L*B,by positivity,fun y=>mul_le_mul_of_nonneg_left (hG1b y) hL⟩,?_⟩
  intro t ht x
  have htp:=ha.trans_le ht.1
  have htt:lam*t∈Icc (lam*a) (lam*b):=⟨mul_le_mul_of_nonneg_left ht.1 hla,mul_le_mul_of_nonneg_left ht.2 hla⟩
  have hgen (g:HeatSpace d→ℝ) (hgm:Measurable g) (hgb:∀ y,|g y|≤G y) :
      |heatR (lam*t) g x|≤C*G1 x :=
    heatR_interval_dominated (by positivity) htt.1 htt.2 hgm hGm hGi hGn hgb C hC.le
      (fun x y=>(hK _ htt x y).1) x
  have h0 : |heatF lam t f x|≤C*G1 x:=hgen _ (heatG_measurable t hfm) (fun y=>(hG t ht y).1)
  have hT : |heatR (lam*t) (heatGT t f) x|≤C*G1 x:=hgen _ (heatGT_measurable t hfm) (fun y=>(hG t ht y).2.1)
  have hQ : |heatQReal lam t f x|≤C*G1 x:=hgen _ (heatGradSq_measurable t hfm)
    (fun y=>by rw [abs_of_nonneg (heatGradSq_nonneg t f y)]; exact (hG t ht y).2.2.1)
  have h1 (i:Fin d) : |heatF1 lam t f i x|≤C*G1 x:=hgen _ (heatG1_measurable t i hfm) (fun y=>((hG t ht y).2.2.2 i).1)
  have h2 (i:Fin d) : |heatF2 lam t f i x|≤C*G1 x:=hgen _ (heatG2_measurable t i hfm) (fun y=>((hG t ht y).2.2.2 i).2)
  have he:C*G1 x≤H x:=mul_le_mul_of_nonneg_right hCL (hG1n x)
  refine ⟨h0.trans he,?_,(le_abs_self _).trans (hQ.trans he),fun i=>⟨(h1 i).trans he,(h2 i).trans he⟩⟩
  unfold heatFT
  have hsum : |∑ i,heatF2 lam t f i x|≤(d:ℝ)*(C*G1 x) := by
    calc
      _ ≤ ∑ i,|heatF2 lam t f i x|:=Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i:Fin d,C*G1 x:=Finset.sum_le_sum fun i _=>h2 i
      _ = _ := by simp [Finset.sum_const,Fintype.card_fin,nsmul_eq_mul]
  calc
    _ ≤ |lam*(∑ i,heatF2 lam t f i x)|+|heatR (lam*t) (heatGT t f) x| := abs_add_le _ _
    _ = lam*|∑ i,heatF2 lam t f i x|+|heatR (lam*t) (heatGT t f) x|:=by rw [abs_mul,abs_of_nonneg hla]
    _ ≤ lam*((d:ℝ)*(C*G1 x))+C*G1 x := add_le_add (mul_le_mul_of_nonneg_left hsum hla) hT
    _ = H x := by dsimp [H,L]; ring

end
end R245
namespace R245
open MeasureTheory Set Filter Finset Complex ProbabilityTheory
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000

def heatU {d:ℕ} (q eps lam t:ℝ) (f:HeatSpace d→ℂ) (x:HeatSpace d) : ℝ :=
  (heatF lam t f x+eps)^q-eps^q
def heatU1 {d:ℕ} (q eps lam t:ℝ) (f:HeatSpace d→ℂ) (i:Fin d) (x:HeatSpace d) : ℝ :=
  q*(heatF lam t f x+eps)^(q-1)*heatF1 lam t f i x
def heatU2 {d:ℕ} (q eps lam t:ℝ) (f:HeatSpace d→ℂ) (i:Fin d) (x:HeatSpace d) : ℝ :=
  q*(q-1)*(heatF lam t f x+eps)^(q-2)*(heatF1 lam t f i x)^2+
    q*(heatF lam t f x+eps)^(q-1)*heatF2 lam t f i x
def heatUT {d:ℕ} (q eps lam t:ℝ) (f:HeatSpace d→ℂ) (x:HeatSpace d) : ℝ :=
  q*(heatF lam t f x+eps)^(q-1)*heatFT lam t f x
def heatW {d:ℕ} (q eps lam t:ℝ) (f:HeatSpace d→ℂ) (x:HeatSpace d) : ℝ :=
  (heatF lam t f x+eps)^(q-1)*heatQReal lam t f x

lemma heatU_nonneg {d:ℕ} (q eps lam t:ℝ) (hq:0≤q) (he:0<eps) (f:HeatSpace d→ℂ) (x:HeatSpace d) :
    0≤heatU q eps lam t f x := by
  unfold heatU
  exact sub_nonneg.mpr (Real.rpow_le_rpow he.le (le_add_of_nonneg_left (heatF_nonneg _ _ _ _)) hq)
lemma heatW_nonneg {d:ℕ} (q eps lam t:ℝ) (he:0<eps) (f:HeatSpace d→ℂ) (x:HeatSpace d) :
    0≤heatW q eps lam t f x := by
  unfold heatW
  exact mul_nonneg (Real.rpow_nonneg (add_nonneg (heatF_nonneg _ _ _ _) he.le) _) (heatQReal_nonneg _ _ _ _)

lemma heatU1_deriv {d:ℕ} (q eps lam t:ℝ) (he:0<eps) (hla:0≤lam) (ht:0<t)
    {f:HeatSpace d→ℂ} (hf:Integrable f) (hfm:Measurable f) (x:HeatSpace d) (i:Fin d) :
    HasDerivAt (fun h=>heatU q eps lam t f (coordLine x i h)) (heatU1 q eps lam t f i x) 0 := by
  have hF := heatF1_actual_deriv lam t hla ht hf hfm x i
  have he' : 0<heatF lam t f (coordLine x i 0)+eps :=
    add_pos_of_nonneg_of_pos (heatF_nonneg _ _ _ _) he
  have H := ((hF.add_const eps).rpow_const (p:=q) (Or.inl he'.ne')).sub_const (eps^q)
  convert H using 1
  unfold heatU1
  rw [coordLine_zero]
  ring

lemma heatU2_deriv {d:ℕ} (q eps lam t:ℝ) (he:0<eps) (hla:0≤lam) (ht:0<t)
    {f:HeatSpace d→ℂ} (hf:Integrable f) (hfm:Measurable f) (x:HeatSpace d) (i:Fin d) :
    HasDerivAt (fun h=>heatU1 q eps lam t f i (coordLine x i h)) (heatU2 q eps lam t f i x) 0 := by
  have hF := heatF1_actual_deriv lam t hla ht hf hfm x i
  have hF1 := heatF2_actual_deriv lam t hla ht hf hfm x i
  have he' : 0<heatF lam t f (coordLine x i 0)+eps :=
    add_pos_of_nonneg_of_pos (heatF_nonneg _ _ _ _) he
  have H := (((hF.add_const eps).rpow_const (p:=q-1) (Or.inl he'.ne')).const_mul q).mul hF1
  convert H using 1
  unfold heatU2
  simp only [coordLine_zero]
  ring_nf

lemma heatUT_deriv {d:ℕ} (q eps lam t:ℝ) (he:0<eps) (hla:0≤lam) (ht:0<t)
    {f:HeatSpace d→ℂ} (hf:Integrable f) (hfm:Measurable f) (x:HeatSpace d) :
    HasDerivAt (fun t=>heatU q eps lam t f x) (heatUT q eps lam t f x) t := by
  have hF := heatFT_actual_deriv lam t hla ht hf hfm x
  have he' : 0<heatF lam t f x+eps := add_pos_of_nonneg_of_pos (heatF_nonneg _ _ _ _) he
  have H := ((hF.add_const eps).rpow_const (p:=q) (Or.inl he'.ne')).sub_const (eps^q)
  convert H using 1
  unfold heatUT
  ring

/-- Pointwise actual regularized subcaloric inequality (manuscript Eq.5).
Every differential object is the derivative of the actual heat average. -/
theorem heatU_subcaloric {d:ℕ} (p eps lam t:ℝ) (hp1:1<p) (hp2:p<2) (he:0<eps) (hla:0≤lam) (ht:0<t)
    {f:HeatSpace d→ℂ} (hf:Integrable f) (hfm:Measurable f) (x:HeatSpace d) :
    eta p lam*heatW (p/2) eps lam t f x≤
      (1+lam)*(∑ i,heatU2 (p/2) eps lam t f i x)-heatUT (p/2) eps lam t f x := by
  let q:=p/2
  have hF:=heatF_nonneg lam t f x
  have hQ:=heatQReal_nonneg lam t f x
  have hgrad:=heatF_grad_bound lam t hla ht hf hfm x
  have hgrad' : (∑ i,(heatF1 lam t f i x)^2)≤4*(heatF lam t f x+eps)*heatQReal lam t f x := by
    apply hgrad.trans
    exact mul_le_mul_of_nonneg_right (by linarith) hQ
  have hsub:=subcaloric_ineq hp1 hp2 hla (add_pos_of_nonneg_of_pos hF he) hQ hgrad'
  dsimp only at hsub
  unfold heatW heatUT heatU2
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  have hID:=heatF_subcaloric_identity lam t hla ht hf hfm x
  let F:=heatF lam t f x+eps
  let Q:=heatQReal lam t f x
  let S:=∑ i,heatF2 lam t f i x
  let T:=heatFT lam t f x
  let G:=∑ i,(heatF1 lam t f i x)^2
  change eta p lam*(F^(q-1)*Q)≤
      (1+lam)*(q*(q-1)*F^(q-2)*G+q*F^(q-1)*S)-q*F^(q-1)*T
  change (1+lam)*S-T=2*Q at hID
  change eta p lam*F^(q-1)*Q≤2*q*F^(q-1)*Q+(1+lam)*q*(q-1)*F^(q-2)*G at hsub
  calc
    _ ≤ 2*q*F^(q-1)*Q+(1+lam)*q*(q-1)*F^(q-2)*G := by simpa [mul_assoc] using hsub
    _ = q*F^(q-1)*(2*Q)+(1+lam)*q*(q-1)*F^(q-2)*G := by ring
    _ = _ := by rw [← hID]; ring

lemma regularized_rpow_upper {s q eps:ℝ} (hs:0≤s) (hq:0<q) (hq1:q<1) (he:0<eps) :
    (s+eps)^q-eps^q≤q*eps^(q-1)*s := by
  let g:=fun s:ℝ=>q*eps^(q-1)*s-((s+eps)^q-eps^q)
  have hder (x:ℝ) (hx:0<x) : HasDerivAt g (q*eps^(q-1)-q*(x+eps)^(q-1)) x := by
    have H := (((hasDerivAt_id x).const_mul (q*eps^(q-1))).sub
      ((((hasDerivAt_id x).add_const eps).rpow_const (p:=q) (Or.inl (by positivity :x+eps≠0))).sub_const (eps^q)))
    convert H using 1 <;> simp <;> ring
  have hg : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · apply ContinuousOn.sub (by fun_prop)
      apply ContinuousOn.sub
      · apply ContinuousOn.rpow_const (by fun_prop)
        intro x hx; left; exact ne_of_gt (add_pos_of_nonneg_of_pos hx he)
      · exact continuousOn_const
    · intro x hx
      have hx':0<x:=by simpa only [interior_Ici] using hx
      exact (hder x hx').differentiableAt.differentiableWithinAt
    · intro x hx
      have hx':0<x:=by simpa only [interior_Ici] using hx
      rw [(hder x hx').deriv]
      have h := Real.rpow_le_rpow_of_nonpos he (by linarith : eps≤x+eps) (by linarith : q-1≤0)
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left h hq.le)
  have h := hg (show 0∈Ici (0:ℝ) by simp) hs hs
  dsimp [g] at h
  simp only [mul_zero,zero_add,sub_self] at h
  linarith

lemma heatU_joint_measurable {d:ℕ} (q eps lam:ℝ) {f:HeatSpace d→ℂ} (hf:Measurable f) :
    Measurable (fun tx:ℝ×HeatSpace d=>heatU q eps lam tx.1 f tx.2) :=
  (((heatF_joint_measurable lam hf).add_const eps).pow_const q).sub_const (eps^q)
lemma heatU1_joint_measurable {d:ℕ} (q eps lam:ℝ) (i:Fin d) {f:HeatSpace d→ℂ} (hf:Measurable f) :
    Measurable (fun tx:ℝ×HeatSpace d=>heatU1 q eps lam tx.1 f i tx.2) :=
  (measurable_const.mul (((heatF_joint_measurable lam hf).add_const eps).pow_const (q-1))).mul (heatF1_joint_measurable lam i hf)
lemma heatU2_joint_measurable {d:ℕ} (q eps lam:ℝ) (i:Fin d) {f:HeatSpace d→ℂ} (hf:Measurable f) :
    Measurable (fun tx:ℝ×HeatSpace d=>heatU2 q eps lam tx.1 f i tx.2) :=
  ((measurable_const.mul (((heatF_joint_measurable lam hf).add_const eps).pow_const (q-2))).mul ((heatF1_joint_measurable lam i hf).pow_const 2)).add
    ((measurable_const.mul (((heatF_joint_measurable lam hf).add_const eps).pow_const (q-1))).mul (heatF2_joint_measurable lam i hf))
lemma heatUT_joint_measurable {d:ℕ} (q eps lam:ℝ) {f:HeatSpace d→ℂ} (hf:Measurable f) :
    Measurable (fun tx:ℝ×HeatSpace d=>heatUT q eps lam tx.1 f tx.2) :=
  (measurable_const.mul (((heatF_joint_measurable lam hf).add_const eps).pow_const (q-1))).mul (heatFT_joint_measurable lam hf)
lemma heatW_joint_measurable {d:ℕ} (q eps lam:ℝ) {f:HeatSpace d→ℂ} (hf:Measurable f) :
    Measurable (fun tx:ℝ×HeatSpace d=>heatW q eps lam tx.1 f tx.2) :=
  (((heatF_joint_measurable lam hf).add_const eps).pow_const (q-1)).mul (heatQReal_joint_measurable lam hf)

end
end R245
namespace R245
open MeasureTheory Set Filter Finset Complex ProbabilityTheory
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000

lemma heatU_L1_envelope {d:ℕ} {a b:ℝ} (ha:0<a) (hab:a≤b) (q eps lam:ℝ)
    (hq:0<q) (hq1:q<1) (he:0<eps) (hla:0≤lam)
    {f:HeatSpace d→ℂ} (hf:Integrable f) (hfm:Measurable f) :
    ∃ H:HeatSpace d→ℝ,Measurable H∧Integrable H∧(∀ y,0≤H y)∧
      (∃ B:ℝ,0≤B∧∀ y,H y≤B)∧
      ∀ t∈Icc a b,∀ y,|heatU q eps lam t f y|≤H y∧|heatUT q eps lam t f y|≤H y∧
        |heatW q eps lam t f y|≤H y∧
        ∀ i:Fin d,|heatU1 q eps lam t f i y|≤H y∧|heatU2 q eps lam t f i y|≤H y := by
  obtain ⟨G,hGm,hGi,hGn,⟨B,hB,hGb⟩,hG⟩:=heatF_L1_envelope ha hab lam hla hf hfm
  let C1:=q*eps^(q-1)
  let C2:=|q*(q-1)| *eps^(q-2)
  let C3:=eps^(q-1)
  let C:=1+C1+C2*B+C3
  have hC1:0≤C1:=by dsimp [C1]; positivity
  have hC2:0≤C2:=by dsimp [C2]; positivity
  have hC3:0≤C3:=by dsimp [C3]; positivity
  have hC:0≤C:=by dsimp [C]; positivity
  let H:=fun y=>C*G y
  refine ⟨H,measurable_const.mul hGm,hGi.const_mul C,(fun y=>mul_nonneg hC (hGn y)),
    ⟨C*B,by positivity,fun y=>mul_le_mul_of_nonneg_left (hGb y) hC⟩,?_⟩
  intro t ht y
  have hF:=heatF_nonneg lam t f y
  have hQ:=heatQReal_nonneg lam t f y
  have hFeps:0<heatF lam t f y+eps:=add_pos_of_nonneg_of_pos hF he
  have hpow1:(heatF lam t f y+eps)^(q-1)≤eps^(q-1):=
    Real.rpow_le_rpow_of_nonpos he (by linarith) (by linarith)
  have hpow2:(heatF lam t f y+eps)^(q-2)≤eps^(q-2):=
    Real.rpow_le_rpow_of_nonpos he (by linarith) (by linarith)
  have hC1' : q*(heatF lam t f y+eps)^(q-1)≤C1 := mul_le_mul_of_nonneg_left hpow1 hq.le
  have hC2' : |q*(q-1)| *(heatF lam t f y+eps)^(q-2)≤C2 := mul_le_mul_of_nonneg_left hpow2 (abs_nonneg _)
  obtain ⟨hF0,hFT,hQb,hF12⟩:=hG t ht y
  have hC1C:C1≤C:=by dsimp [C]; have h:=mul_nonneg hC2 hB; linarith
  have hC3C:C3≤C:=by dsimp [C]; have h:=mul_nonneg hC2 hB; linarith
  have hC12C:C2*B+C1≤C:=by dsimp [C]; linarith
  refine ⟨?_,?_,?_,?_⟩
  · rw [abs_of_nonneg (heatU_nonneg q eps lam t hq.le he f y)]
    unfold heatU
    calc
      _ ≤ C1*heatF lam t f y:=regularized_rpow_upper hF hq hq1 he
      _ ≤ C1*G y:=mul_le_mul_of_nonneg_left ((le_abs_self _).trans hF0) hC1
      _ ≤ H y:=mul_le_mul_of_nonneg_right hC1C (hGn y)
  · unfold heatUT
    rw [abs_mul,abs_mul,abs_of_nonneg hq.le,abs_of_nonneg (Real.rpow_nonneg hFeps.le _)]
    exact (mul_le_mul hC1' hFT (abs_nonneg _) hC1).trans (mul_le_mul_of_nonneg_right hC1C (hGn y))
  · rw [abs_of_nonneg (heatW_nonneg q eps lam t he f y)]
    unfold heatW
    exact (mul_le_mul hpow1 hQb hQ hC3).trans (mul_le_mul_of_nonneg_right hC3C (hGn y))
  · intro i
    obtain ⟨h1,h2⟩:=hF12 i
    constructor
    · unfold heatU1
      rw [abs_mul,abs_mul,abs_of_nonneg hq.le,abs_of_nonneg (Real.rpow_nonneg hFeps.le _)]
      exact (mul_le_mul hC1' h1 (abs_nonneg _) hC1).trans (mul_le_mul_of_nonneg_right hC1C (hGn y))
    · unfold heatU2
      have hsq:(heatF1 lam t f i y)^2≤B*G y := by
        rw [← sq_abs,pow_two]
        exact mul_le_mul (h1.trans (hGb y)) h1 (abs_nonneg _) hB
      calc
        _ ≤ |q*(q-1)*(heatF lam t f y+eps)^(q-2)*(heatF1 lam t f i y)^2|+
              |q*(heatF lam t f y+eps)^(q-1)*heatF2 lam t f i y| := abs_add_le _ _
        _ = (|q*(q-1)| *(heatF lam t f y+eps)^(q-2))*(heatF1 lam t f i y)^2+
              (q*(heatF lam t f y+eps)^(q-1))*|heatF2 lam t f i y| := by
          simp only [abs_mul,abs_of_nonneg hq.le,
            abs_of_nonneg (Real.rpow_nonneg hFeps.le (q-2)),
            abs_of_nonneg (Real.rpow_nonneg hFeps.le (q-1)),
            abs_of_nonneg (sq_nonneg (heatF1 lam t f i y))]
        _ ≤ C2*(B*G y)+C1*G y :=
          add_le_add (mul_le_mul hC2' hsq (sq_nonneg _) hC2) (mul_le_mul hC1' h2 (abs_nonneg _) hC1)
        _ = (C2*B+C1)*G y := by ring
        _ ≤ H y := mul_le_mul_of_nonneg_right hC12C (hGn y)

lemma heatU_integrated_laplacian_zero {d:ℕ} (q eps lam t:ℝ) (hq:0<q) (hq1:q<1)
    (he:0<eps) (hla:0≤lam) (ht:0<t) {f:HeatSpace d→ℂ} (hf:Integrable f) (hfm:Measurable f) :
    ∫ x:HeatSpace d,∑ i,heatU2 q eps lam t f i x=0 := by
  obtain ⟨H,hHm,hHi,hHn,⟨B,hB,hHb⟩,hbnd⟩:=heatU_L1_envelope ht (le_rfl:t≤t) q eps lam hq hq1 he hla hf hfm
  have hBnd (x:HeatSpace d):=hbnd t ⟨le_rfl,le_rfl⟩ x
  have hm:Measurable (heatU q eps lam t f):=
    measurable_time_section (fun tx:ℝ×HeatSpace d=>heatU q eps lam tx.1 f tx.2) (heatU_joint_measurable q eps lam hfm) t
  have hm1 (i:Fin d):Measurable (heatU1 q eps lam t f i):=
    measurable_time_section (fun tx:ℝ×HeatSpace d=>heatU1 q eps lam tx.1 f i tx.2) (heatU1_joint_measurable q eps lam i hfm) t
  have hm2 (i:Fin d):Measurable (heatU2 q eps lam t f i):=
    measurable_time_section (fun tx:ℝ×HeatSpace d=>heatU2 q eps lam tx.1 f i tx.2) (heatU2_joint_measurable q eps lam i hfm) t
  have hI:Integrable (heatU q eps lam t f):=
    hHi.mono' hm.aestronglyMeasurable (Eventually.of_forall fun x=>by rw [Real.norm_eq_abs]; exact (hBnd x).1)
  have hI2 (i:Fin d):Integrable (heatU2 q eps lam t f i):=
    hHi.mono' (hm2 i).aestronglyMeasurable (Eventually.of_forall fun x=>by rw [Real.norm_eq_abs]; exact ((hBnd x).2.2.2 i).2)
  apply integrated_laplacian_zero hm hm1 hm2 hI hI2 B B B hB hB hB
    (fun x=>(hBnd x).1.trans (hHb x))
    (fun i x=>((hBnd x).2.2.2 i).1.trans (hHb x))
    (fun i x=>((hBnd x).2.2.2 i).2.trans (hHb x))
  · intro i x h
    exact coordDeriv_recenter i (fun x=>heatU1_deriv q eps lam t he hla ht hf hfm x i) x h
  · intro i x h
    exact coordDeriv_recenter i (fun x=>heatU2_deriv q eps lam t he hla ht hf hfm x i) x h

/-- Integrated actual manuscript Eq. (5) for every positive finite
time interval, at every regularization ε>0. -/
theorem heatU_energy_interval {d:ℕ} {a b:ℝ} (ha:0<a) (hab:a≤b) (p eps lam:ℝ)
    (hp1:1<p) (hp2:p<2) (he:0<eps) (hla:0≤lam)
    {f:HeatSpace d→ℂ} (hf:Integrable f) (hfm:Measurable f) :
    eta p lam*(∫ t in a..b,∫ x:HeatSpace d,heatW (p/2) eps lam t f x)≤
      ∫ x:HeatSpace d,heatU (p/2) eps lam a f x := by
  let q:=p/2
  have hq:0<q:=by dsimp [q];linarith
  have hq1:q<1:=by dsimp [q];linarith
  obtain ⟨H,hHm,hHi,hHn,⟨B,hB,hHb⟩,hbnd⟩:=heatU_L1_envelope ha hab q eps lam hq hq1 he hla hf hfm
  have hmU (t:ℝ):Measurable (heatU q eps lam t f):=
    measurable_time_section (fun tx:ℝ×HeatSpace d=>heatU q eps lam tx.1 f tx.2) (heatU_joint_measurable q eps lam hfm) t
  have hmT (t:ℝ):Measurable (heatUT q eps lam t f):=
    measurable_time_section (fun tx:ℝ×HeatSpace d=>heatUT q eps lam tx.1 f tx.2) (heatUT_joint_measurable q eps lam hfm) t
  have hmW (t:ℝ):Measurable (heatW q eps lam t f):=
    measurable_time_section (fun tx:ℝ×HeatSpace d=>heatW q eps lam tx.1 f tx.2) (heatW_joint_measurable q eps lam hfm) t
  have hm2 (t:ℝ) (i:Fin d):Measurable (heatU2 q eps lam t f i):=
    measurable_time_section (fun tx:ℝ×HeatSpace d=>heatU2 q eps lam tx.1 f i tx.2) (heatU2_joint_measurable q eps lam i hfm) t
  have hIU (t:ℝ) (ht:t∈Icc a b):Integrable (heatU q eps lam t f):=
    hHi.mono' (hmU t).aestronglyMeasurable (Eventually.of_forall fun x=>by rw [Real.norm_eq_abs]; exact (hbnd t ht x).1)
  have hIT (t:ℝ) (ht:t∈Icc a b):Integrable (heatUT q eps lam t f):=
    hHi.mono' (hmT t).aestronglyMeasurable (Eventually.of_forall fun x=>by rw [Real.norm_eq_abs]; exact (hbnd t ht x).2.1)
  have hIW (t:ℝ) (ht:t∈Icc a b):Integrable (heatW q eps lam t f):=
    hHi.mono' (hmW t).aestronglyMeasurable (Eventually.of_forall fun x=>by rw [Real.norm_eq_abs]; exact (hbnd t ht x).2.2.1)
  have hI2 (t:ℝ) (ht:t∈Icc a b) (i:Fin d):Integrable (heatU2 q eps lam t f i):=
    hHi.mono' (hm2 t i).aestronglyMeasurable (Eventually.of_forall fun x=>by rw [Real.norm_eq_abs]; exact ((hbnd t ht x).2.2.2 i).2)
  have hpoint (t:ℝ) (ht:t∈Icc a b) :
      eta p lam*(∫ x:HeatSpace d,heatW q eps lam t f x)≤-(∫ x:HeatSpace d,heatUT q eps lam t f x) := by
    have htp:=ha.trans_le ht.1
    have hsumI:Integrable (fun x:HeatSpace d=>∑ i,heatU2 q eps lam t f i x) :=
      integrable_finset_sum _ fun i _=>hI2 t ht i
    have hi := integral_mono ((hIW t ht).const_mul (eta p lam))
      ((hsumI.const_mul (1+lam)).sub (hIT t ht))
      (fun x=>heatU_subcaloric p eps lam t hp1 hp2 he hla htp hf hfm x)
    change (∫ x:HeatSpace d,eta p lam*heatW q eps lam t f x)≤∫ x:HeatSpace d,(1+lam)*(∑ i,heatU2 q eps lam t f i x)-heatUT q eps lam t f x at hi
    rw [integral_const_mul,integral_sub (hsumI.const_mul (1+lam)) (hIT t ht),integral_const_mul,
      heatU_integrated_laplacian_zero q eps lam t hq hq1 he hla htp hf hfm,mul_zero,zero_sub] at hi
    exact hi
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 (ne_of_lt (measure_Ioc_lt_top:volume (Ioc a b)<⊤))
  have hDom : Integrable (fun z:ℝ×HeatSpace d=>H z.2) (μ.prod volume) := by
    have h1 : Integrable (fun _:ℝ=>(1:ℝ)) μ := integrable_const _
    simpa only [one_mul] using h1.mul_prod hHi
  have hAE : ∀ᵐ z:ℝ×HeatSpace d ∂μ.prod volume,z.1∈Ioc a b :=
    (Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=(volume:Measure (HeatSpace d)))).ae (ae_restrict_mem measurableSet_Ioc)
  have hJointT : Integrable (fun z:ℝ×HeatSpace d=>heatUT q eps lam z.1 f z.2) (μ.prod volume) := by
    apply hDom.mono' (heatUT_joint_measurable q eps lam hfm).aestronglyMeasurable
    filter_upwards [hAE] with z hz
    change |heatUT q eps lam z.1 f z.2|≤H z.2
    exact (hbnd z.1 ⟨hz.1.le,hz.2⟩ z.2).2.1
  have hJointW : Integrable (fun z:ℝ×HeatSpace d=>heatW q eps lam z.1 f z.2) (μ.prod volume) := by
    apply hDom.mono' (heatW_joint_measurable q eps lam hfm).aestronglyMeasurable
    filter_upwards [hAE] with z hz
    change |heatW q eps lam z.1 f z.2|≤H z.2
    exact (hbnd z.1 ⟨hz.1.le,hz.2⟩ z.2).2.2.1
  have hTime := integral_mono_ae (hJointW.integral_prod_left.const_mul (eta p lam))
    hJointT.integral_prod_left.neg
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using hpoint t ⟨ht.1.le,ht.2⟩)
  change (∫ t:ℝ,eta p lam*(∫ x:HeatSpace d,heatW q eps lam t f x) ∂μ)≤∫ t:ℝ,-(∫ x:HeatSpace d,heatUT q eps lam t f x) ∂μ at hTime
  rw [integral_const_mul,integral_neg] at hTime
  change eta p lam*(∫ t in Ioc a b,∫ x:HeatSpace d,heatW q eps lam t f x)≤
    -(∫ t in Ioc a b,∫ x:HeatSpace d,heatUT q eps lam t f x) at hTime
  rw [integral_integral_swap (f:=fun t x=>heatUT q eps lam t f x) hJointT] at hTime
  have hFTC (x:HeatSpace d) :
      (∫ t in Ioc a b,heatUT q eps lam t f x)=heatU q eps lam b f x-heatU q eps lam a f x := by
    rw [← intervalIntegral.integral_of_le hab]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht; rw [uIcc_of_le hab] at ht
      exact heatUT_deriv q eps lam t he hla (ha.trans_le ht.1) hf hfm x
    · apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
      apply (integrableOn_const (C:=H x) (ne_of_lt (measure_Ioc_lt_top:volume (Ioc a b)<⊤))).mono'
        ((heatUT_joint_measurable q eps lam hfm).comp measurable_prodMk_right).aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      change |heatUT q eps lam t f x|≤H x
      exact (hbnd t ⟨ht.1.le,ht.2⟩ x).2.1
  change eta p lam*(∫ t in Ioc a b,∫ x:HeatSpace d,heatW q eps lam t f x)≤
    -(∫ x:HeatSpace d,∫ t in Ioc a b,heatUT q eps lam t f x) at hTime
  simp_rw [hFTC] at hTime
  rw [integral_sub (hIU b ⟨hab,le_rfl⟩) (hIU a ⟨le_rfl,hab⟩)] at hTime
  rw [intervalIntegral.integral_of_le hab]
  have hterm : 0≤∫ x:HeatSpace d,heatU q eps lam b f x := integral_nonneg (fun x=>heatU_nonneg q eps lam b hq.le he f x)
  exact hTime.trans (by linarith)

end
end R245
#print axioms R245.heatU_subcaloric
#print axioms R245.heatU_energy_interval
#print axioms R245.integrated_laplacian_zero
