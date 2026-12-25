import R248.ActualCubeLaw

/-! Actual real heat semigroup derivative factorization, using the
Gaussian bridge and exact first conditional moment (prior R245 tools). -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1400000

theorem real_heat_grad_bridge {d:ℕ} {t:ℝ} (ht:0<t) (i:Fin d) (x y:R245.HeatSpace d):
    ∫ z,R245.heatDK t i x z*R245.heatKernel d t z y=R245.heatDK (2*t) i x y:=by
  let m:R245.HeatSpace d:=fun j=>(x j+y j)/2
  have hb:∀ z:R245.HeatSpace d,R245.heatKernel d t x z*R245.heatKernel d t z y=
      R245.heatKernel d (2*t) x y*R245.heatKernel d (t/2) m z:=by
    intro z
    rw [R245.heatKernel_bridge t t _ _ _ ht ht]
    have he:(fun j:Fin d=>(t*x j+t*y j)/(t+t))=m:=by funext j;dsimp [m];field_simp [ht.ne'];ring
    rw [he,show t+t=2*t by ring,show t*t/(2*t)=t/2 by field_simp [ht.ne'];ring]
  have he:∀ z:R245.HeatSpace d,R245.heatDK t i x z*R245.heatKernel d t z y=
      (R245.heatKernel d (2*t) x y/(2*t))*((z i-x i)*R245.heatKernel d (t/2) m z):=by
    intro z
    unfold R245.heatDK
    calc
      _=((z i-x i)/(2*t))*(R245.heatKernel d t x z*R245.heatKernel d t z y):=by ring
      _=_:=by rw [hb];ring
  simp_rw [he]
  rw [integral_const_mul]
  have H:∫ z:R245.HeatSpace d,(z i-x i)*R245.heatKernel d (t/2) m z=m i-x i:=by
    simp_rw [sub_mul]
    rw [integral_sub (R245.bridge_moment1_integrable _ _ _ (by positivity)) ((R245.heatKernel_integrable _ _ (by positivity)).const_mul _),
      integral_const_mul,R245.heatKernel_mass _ _ (by positivity),R245.bridge_moment1 _ _ _ (by positivity),mul_one]
  rw [H]
  unfold R245.heatDK m
  field_simp [ht.ne'];ring

theorem real_heat_DK_integrable {d:ℕ} {t:ℝ} (ht:0<t) (i:Fin d) (x:R245.HeatSpace d):
    Integrable (R245.heatDK t i x):=by
  have hM:Measurable (R245.heatDK t i x):=by unfold R245.heatDK R245.heatKernel R245.heat1;fun_prop
  apply ((R245.heatKernel_integrable (2*t) x (by positivity)).const_mul (R245.heatDKEnvelope d t)).mono' hM.aestronglyMeasurable
  exact Eventually.of_forall fun y=>by rw [Real.norm_eq_abs];exact R245.heatDK_wider_bound t ht i x y

theorem real_heat_grad_semigroup {d:ℕ} {t:ℝ} (ht:0<t) (i:Fin d)
    {f:R245.HeatSpace d→ℝ} (hf:Integrable f) (hfm:Measurable f) (x:R245.HeatSpace d):
    R245.heatR_DK t (R245.heatR t f) i x=R245.heatR_DK (2*t) f i x:=by
  let D:=R245.heatDK t i x
  let K:=fun z y:R245.HeatSpace d=>R245.heatKernel d t z y
  let B:=R245.heatPref d t
  have hB:0≤B:=(R245.heatPref_pos d ht).le
  have hD:Measurable D:=by unfold D R245.heatDK R245.heatKernel R245.heat1;fun_prop
  have hK:Measurable (Function.uncurry K):=by unfold K Function.uncurry R245.heatKernel R245.heat1;fun_prop
  have hI:Integrable (fun p:R245.HeatSpace d×R245.HeatSpace d=>D p.1*K p.1 p.2*f p.2) (volume.prod volume):=by
    apply (((real_heat_DK_integrable ht i x).norm.mul_prod hf.norm).const_mul B).mono'
      (((hD.comp measurable_fst).mul hK).mul (hfm.comp measurable_snd)).aestronglyMeasurable
    exact Eventually.of_forall fun p=>by
      change ‖D p.1*K p.1 p.2*f p.2‖≤B*(‖D p.1‖*‖f p.2‖)
      rw [norm_mul,norm_mul,Real.norm_of_nonneg (R245.heatKernel_nonneg _ _ _)]
      have H:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (R245.heatKernel_upper t ht p.1 p.2) (norm_nonneg (D p.1))) (norm_nonneg (f p.2))
      exact H.trans_eq (by dsimp [B,R245.heatPref];ring)
  unfold R245.heatR_DK
  simp only [R245.heatR,if_neg ht.ne']
  change (∫ z,D z*(∫ y,K z y*f y))=_
  simp_rw [←integral_const_mul,←mul_assoc]
  rw [integral_integral_swap (f:=fun z y=>D z*K z y*f y) hI]
  apply integral_congr_ae
  exact Eventually.of_forall fun y=>by
    dsimp only
    rw [integral_mul_const,real_heat_grad_bridge ht i x y]

theorem real_heat_reversible_pair {d:ℕ} {t:ℝ} (ht:0<t) {f g:R245.HeatSpace d→ℝ}
    (hf:Integrable f) (hfm:Measurable f) (hgm:Measurable g) {M:ℝ} (hM:0≤M) (hg:∀ x,|g x|≤M):
    ∫ x,g x*R245.heatR t f x=∫ y,f y*R245.heatR t g y:=by
  let K:=fun x y:R245.HeatSpace d=>R245.heatKernel d t x y
  have hKm:Measurable (Function.uncurry K):=by unfold K Function.uncurry R245.heatKernel R245.heat1;fun_prop
  have hP:Integrable (fun p:R245.HeatSpace d×R245.HeatSpace d=>K p.1 p.2*|f p.2|) (volume.prod volume):=by
    -- Integrability from normalized Gaussian mass, Tonelli and f ∈ L¹.
    constructor
    · exact (hKm.mul (continuous_abs.measurable.comp (hfm.comp measurable_snd))).aestronglyMeasurable
    · rw [hasFiniteIntegral_iff_norm]
      have he:∀ p:R245.HeatSpace d×R245.HeatSpace d,ENNReal.ofReal ‖K p.1 p.2*|f p.2|‖=
          ENNReal.ofReal (K p.1 p.2)*ENNReal.ofReal |f p.2|:=by
        intro p;rw [Real.norm_of_nonneg (mul_nonneg (R245.heatKernel_nonneg _ _ _) (abs_nonneg _)),ENNReal.ofReal_mul (R245.heatKernel_nonneg _ _ _)]
      simp_rw [he]
      have hM:Measurable (fun p:R245.HeatSpace d×R245.HeatSpace d=>ENNReal.ofReal (K p.1 p.2)*ENNReal.ofReal |f p.2|):=
        ((hKm.ennreal_ofReal).mul ((continuous_abs.measurable.comp (hfm.comp measurable_snd)).ennreal_ofReal))
      rw [lintegral_prod_symm _ hM.aemeasurable]
      have H:∀ y:R245.HeatSpace d,(∫⁻ x,ENNReal.ofReal (K x y)*ENNReal.ofReal |f y|)=ENNReal.ofReal |f y|:=by
        intro y
        have hm:Measurable (fun x:R245.HeatSpace d=>ENNReal.ofReal (K x y)):=by unfold K;exact ((R245.heatKernel_measurable.comp (show Measurable (fun x:R245.HeatSpace d=>(t,(x,y))) from measurable_const.prodMk (measurable_id.prodMk measurable_const))).ennreal_ofReal)
        rw [lintegral_mul_const _ hm]
        have he:∀ x:R245.HeatSpace d,K x y=R245.heatKernel d t y x:=fun x=>R245.heatKernel_symm t x y
        simp_rw [he,←ofReal_integral_eq_lintegral_ofReal (R245.heatKernel_integrable t y ht)
          (Eventually.of_forall fun x=>R245.heatKernel_nonneg _ _ _),R245.heatKernel_mass t y ht,ENNReal.ofReal_one,one_mul]
      simp_rw [H]
      simpa only [Real.norm_eq_abs] using (hasFiniteIntegral_iff_norm f).mp hf.hasFiniteIntegral
  have hI:Integrable (fun p:R245.HeatSpace d×R245.HeatSpace d=>g p.1*K p.1 p.2*f p.2) (volume.prod volume):=by
    apply (hP.const_mul M).mono'
      ((((hgm.comp measurable_fst).mul hKm).mul (hfm.comp measurable_snd)).aestronglyMeasurable)
    exact Eventually.of_forall fun p=>by
      change ‖g p.1*K p.1 p.2*f p.2‖≤M*(K p.1 p.2*|f p.2|)
      rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (R245.heatKernel_nonneg _ _ _)]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hg _) (R245.heatKernel_nonneg _ _ _)) (abs_nonneg _)).trans_eq (by ring)
  simp only [R245.heatR,if_neg ht.ne']
  change (∫ x,g x*(∫ y,K x y*f y))=∫ y,f y*(∫ x,R245.heatKernel d t y x*g x)
  simp_rw [←integral_const_mul,←mul_assoc]
  rw [integral_integral_swap (f:=fun x y=>g x*K x y*f y) hI]
  apply integral_congr_ae
  exact Eventually.of_forall fun y=>by
    apply integral_congr_ae
    exact Eventually.of_forall fun x=>by dsimp [K];rw [R245.heatKernel_symm t x y];ring

end
end R248.Actual
