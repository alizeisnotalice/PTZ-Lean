import R324.ActualHeatSquareSequenceLp
import R324.ActualShortOffsetAELimit
namespace Directional
open MeasureTheory Set Filter Complex Real ProbabilityTheory R324
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1800000

def planeProdEquiv : Plane ≃ᵐ ℝ×ℝ :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin 2=> ℝ)).toHomeomorph.toMeasurableEquiv.trans
    MeasurableEquiv.finTwoArrow
lemma planeProdEquiv_apply (x:Plane):planeProdEquiv x=(x 0,x 1):=rfl
lemma planeProdEquiv_symm_apply (p:ℝ×ℝ):planeProdEquiv.symm p=gaussianCoords p:=by
  ext i
  fin_cases i  <;>  rfl
lemma planeProdEquiv_preserving:MeasurePreserving planeProdEquiv volume volume:=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_equiv (Fin 2))
lemma gaussianCoords_preserving:MeasurePreserving gaussianCoords volume volume:=by
  exact planeProdEquiv_preserving.symm planeProdEquiv

def scalarHeat (v:ℝ≥0)(f:ℝ → ℂ)(x:ℝ):ℂ:=∫z,f (x-z) ∂gaussianReal 0 v
lemma scalarHeat_measurable (v:ℝ≥0){f:ℝ → ℂ}(hf:Measurable f):Measurable (scalarHeat v f):=
  ((hf.comp (measurable_fst.sub measurable_snd)).stronglyMeasurable.integral_prod_right' (ν:=gaussianReal 0 v)).measurable
lemma scalarHeat_bound (v:ℝ≥0){f:ℝ → ℂ}{M:ℝ}(hM:∀x,‖f x‖ ≤ M)(x:ℝ):‖scalarHeat v f x‖ ≤ M:=by
  unfold scalarHeat
  simpa using norm_integral_le_of_norm_le_const (μ:=gaussianReal 0 v) (f:=fun z:ℝ=>f (x-z)) (Eventually.of_forall fun z=>hM (x-z))
lemma scalarHeat_product (v:ℝ≥0){f g:ℝ → ℂ}(hf:Measurable f)(hg:Measurable g)(p:ℝ×ℝ):
    heatConvolution v (fun x=> f (x 0)*g (x 1)) (gaussianCoords p)=
      scalarHeat v f p.1*scalarHeat v g p.2:=by
  unfold heatConvolution planeGaussian scalarHeat
  have hmf:Measurable (fun z:Plane=> f ((gaussianCoords p-z) 0)*g ((gaussianCoords p-z) 1)):=by
    exact (hf.comp ((measurable_fst.comp planeProdEquiv.measurable).comp (measurable_const.sub measurable_id))).mul
      (hg.comp ((measurable_snd.comp planeProdEquiv.measurable).comp (measurable_const.sub measurable_id)))
  rw [integral_map gaussianCoords_measurable.aemeasurable hmf.aestronglyMeasurable]
  change (∫z:ℝ×ℝ,f (p.1-z.1)*g (p.2-z.2) ∂(gaussianReal 0 v).prod (gaussianReal 0 v))=_
  exact integral_prod_mul (μ:=gaussianReal 0 v) (ν:=gaussianReal 0 v) (fun z:ℝ=>f (p.1-z)) (fun z:ℝ=>g (p.2-z))

def scalarStrip (n:ℕ)(u:ℝ):ℂ:=
  (Icc (-(n+1:ℝ)) (n+1:ℝ)).indicator (fun _=> 1) u
lemma scalarStrip_measurable (n:ℕ):Measurable (scalarStrip n):=
  measurable_const.indicator measurableSet_Icc
lemma scalarStrip_bound (n:ℕ)(u:ℝ):‖scalarStrip n u‖ ≤ 1:=by
  unfold scalarStrip
  by_cases h:u∈Icc (-(n+1:ℝ)) (n+1:ℝ)
  · rw [indicator_of_mem h];simp
  · rw [indicator_of_notMem h];simp
lemma scalarStrip_integrable (n:ℕ):Integrable (scalarStrip n):=by
  apply (integrable_indicator_iff measurableSet_Icc).2
  exact integrableOn_const measure_Icc_lt_top.ne
lemma scalarStrip_moment (n:ℕ){p:ℝ}(hp:0 < p):
    (∫⁻u,ENNReal.ofReal (‖scalarStrip n u‖^p))=ENNReal.ofReal (2*(n+1:ℝ)):=by
  have he:∀u,ENNReal.ofReal (‖scalarStrip n u‖^p)=(Icc (-(n+1:ℝ)) (n+1:ℝ)).indicator (fun _=> 1) u:=by
    intro u
    by_cases hu:u∈Icc (-(n+1:ℝ)) (n+1:ℝ)
    · rw [scalarStrip,indicator_of_mem hu,indicator_of_mem hu];simp
    · rw [scalarStrip,indicator_of_notMem hu,indicator_of_notMem hu];simp [Real.zero_rpow hp.ne']
  simp_rw [he]
  rw [lintegral_indicator measurableSet_Icc,lintegral_const,one_mul,Measure.restrict_apply_univ,Real.volume_Icc]
  congr 1
  ring

/-- The remote transverse faces disappear in the rescaled strip interior. -/
lemma scalarStrip_heat_limit (v:ℝ≥0){u:ℝ}(hu:u∈Ioo (-1:ℝ) 1):
    Tendsto (fun n:ℕ=> scalarHeat v (scalarStrip n) ((n+1:ℝ)*u)) atTop (𝓝 1):=by
  unfold scalarHeat
  have h:=tendsto_integral_of_dominated_convergence (μ:=gaussianReal 0 v)
    (F:=fun n z=> scalarStrip n ((n+1:ℝ)*u-z)) (f:=fun _=> (1:ℂ)) (fun _=> (1:ℝ))
    (fun n=> ((scalarStrip_measurable n).comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
    (integrable_const _) (fun n=> Eventually.of_forall fun z=> scalarStrip_bound _ _)
    (Eventually.of_forall fun z=> ?_ )
  · simpa using h
  · have hδ:0 < 1-|u|:=sub_pos.mpr (abs_lt.mpr hu)
    obtain ⟨N,hN⟩:=exists_nat_gt (|z|/(1-|u|))
    have hE:∀ᶠ n:ℕ in atTop,scalarStrip n ((n+1:ℝ)*u-z)=1:=by
      filter_upwards [eventually_ge_atTop N] with n hn
      have hnR:(N:ℝ) ≤ n:=by exact_mod_cast hn
      have hh:|z| ≤ (n+1:ℝ)*(1-|u|):=by
        have H:|z| < (N:ℝ)*(1-|u|):=(div_lt_iff₀ hδ).mp hN
        exact H.le.trans (mul_le_mul_of_nonneg_right (by linarith) hδ.le)
      have hA:|((n+1:ℝ)*u-z)| ≤ n+1:=by
        calc
          _ ≤ |(n+1:ℝ)*u|+|z|:=abs_sub _ _
          _ ≤ (n+1:ℝ)*|u|+(n+1:ℝ)*(1-|u|):=by rw [abs_mul,abs_of_nonneg (by positivity:(0:ℝ) ≤ n+1)];gcongr
          _=_:=by ring
      exact indicator_of_mem (show (n+1:ℝ)*u-z∈Icc (-(n+1:ℝ)) (n+1:ℝ) from abs_le.mp hA) _
    exact tendsto_const_nhds.congr' (show (fun _ : ℕ=>(1:ℂ)) =ᶠ[atTop] _ from hE.mono (fun _ h=>h.symm))

lemma planeStrip_input {f:ℝ → ℂ}(hf:Measurable f)(hi:Integrable f)(n:ℕ):
    Integrable (fun x:Plane=> f (x 0)*scalarStrip n (x 1)):=by
  change Integrable ((fun z:ℝ×ℝ=> f z.1*scalarStrip n z.2)∘planeProdEquiv)
  exact (planeProdEquiv_preserving.integrable_comp_emb planeProdEquiv.measurableEmbedding).2
    (hi.mul_prod (scalarStrip_integrable n))
lemma planeStrip_input_moment {f:ℝ → ℂ}(hf:Measurable f)(n:ℕ){p:ℝ}(hp:0 < p):
    (∫⁻x:Plane,ENNReal.ofReal (‖f (x 0)*scalarStrip n (x 1)‖^p))=
      (∫⁻x:ℝ,ENNReal.ofReal (‖f x‖^p))*ENNReal.ofReal (2*(n+1:ℝ)):=by
  change (∫⁻x:Plane,(fun z:ℝ×ℝ=> ENNReal.ofReal (‖f z.1*scalarStrip n z.2‖^p)) (planeProdEquiv x))=_
  have hmeas:Measurable (fun z:ℝ×ℝ=>ENNReal.ofReal (‖f z.1*scalarStrip n z.2‖^p)):=(((hf.comp measurable_fst).mul ((scalarStrip_measurable n).comp measurable_snd)).norm.pow_const p).ennreal_ofReal
  have hEq:=planeProdEquiv_preserving.lintegral_comp hmeas
  rw [hEq]
  simp_rw [norm_mul,Real.mul_rpow (norm_nonneg _) (norm_nonneg _),ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
  change (∫⁻b:ℝ×ℝ,ENNReal.ofReal (‖f b.1‖^p)*ENNReal.ofReal (‖scalarStrip n b.2‖^p) ∂(volume:Measure ℝ).prod volume)=_
  rw [lintegral_prod_mul (hf.norm.pow_const p).ennreal_ofReal.aemeasurable
    ((scalarStrip_measurable n).norm.pow_const p).ennreal_ofReal.aemeasurable,scalarStrip_moment n hp]

lemma transverse_scale_lintegral {F:ℝ×ℝ → ℝ≥0∞}(hF:Measurable F){r:ℝ}(hr:0 < r):
    (∫⁻z:ℝ×ℝ,F (z.1,r*z.2))=ENNReal.ofReal r⁻¹*(∫⁻z:ℝ×ℝ,F z):=by
  change (∫⁻z:ℝ×ℝ,F (z.1,r*z.2) ∂(volume:Measure ℝ).prod volume)=ENNReal.ofReal r⁻¹*(∫⁻z:ℝ×ℝ,F z ∂(volume:Measure ℝ).prod volume)
  have hm:Measurable (fun z:ℝ×ℝ=>F (z.1,r*z.2)):=hF.comp (measurable_fst.prodMk (measurable_snd.const_mul r))
  rw [lintegral_prod (fun z:ℝ×ℝ=>F (z.1,r*z.2)) hm.aemeasurable,lintegral_prod F hF.aemeasurable]
  have he:∀x:ℝ,(∫⁻u:ℝ,F (x,r*u))=ENNReal.ofReal r⁻¹*(∫⁻u:ℝ,F (x,u)):=by
    intro x
    have hm:Measurable (fun u:ℝ=>F (x,u)):=hF.comp (measurable_const.prodMk measurable_id)
    have hm2:Measurable (fun u:ℝ=>r*u):=measurable_const.mul measurable_id
    rw [←lintegral_map hm hm2,Real.map_volume_mul_left hr.ne',
      lintegral_smul_measure,abs_of_pos (inv_pos.mpr hr),smul_eq_mul]
  simp_rw [he]
  rw [lintegral_const_mul _ hF.lintegral_prod_right']

/-- Actual scalar Gaussian square bound by transverse-strip transfer.
The constant is inherited unchanged from the fully proved planar Gaussian
martingale square bound. No scalar LP theorem is assumed. -/
theorem scalar_heat_monotone_square_Lp {N:ℕ}(t:Time N → ℝ≥0)(ht:Monotone t)
    {f:ℝ → ℂ}(hf:Measurable f)(hi:Integrable f){M p:ℝ}(hM:∀x,‖f x‖ ≤ M)(hp:1 < p):
    (∫⁻x,squareMoment (fun i:Fin N=> scalarHeat (t i.succ) f x-scalarHeat (t i.castSucc) f x) p) ≤ 
      2*2^(p/2)*heatAdaptiveLpC p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  let F:ℕ → Plane → ℂ:=fun n x=> f (x 0)*scalarStrip n (x 1)
  let B:ℕ → Plane → ℝ≥0∞:=fun n x=> squareMoment
    (fun i:Fin N=> heatConvolution (t i.succ) (F n) x-heatConvolution (t i.castSucc) (F n) x) p
  let G:ℝ → ℝ≥0∞:=fun x=> squareMoment (fun i:Fin N=> scalarHeat (t i.succ) f x-scalarHeat (t i.castSucc) f x) p
  let I:=Ioo (-1:ℝ) 1
  let H:ℕ → ℝ×ℝ → ℝ≥0∞:=fun n z=> (Set.univ ×ˢ I).indicator
    (fun z:ℝ×ℝ=> B n (gaussianCoords (z.1,(n+1:ℝ)*z.2))) z
  have hmF:∀n,Measurable (F n):=fun n=> (hf.comp (measurable_fst.comp planeProdEquiv.measurable)).mul
    ((scalarStrip_measurable n).comp (measurable_snd.comp planeProdEquiv.measurable))
  have hMF:∀n x,‖F n x‖ ≤ M:=by
    intro n x
    unfold F
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (scalarStrip_bound n _) (norm_nonneg _)).trans_eq (mul_one _) |>.trans (hM _)
  have hmB:∀n,Measurable (B n):=fun n=> squareMoment_measurable _
    (fun i=> (heatConvolution_measurable_actual _ (hmF n)).sub (heatConvolution_measurable_actual _ (hmF n))) _
  have hmG:Measurable G:=squareMoment_measurable _
    (fun i=> (scalarHeat_measurable _ hf).sub (scalarHeat_measurable _ hf)) _
  have hmH:∀n,Measurable (H n):=fun n=> ((hmB n).comp (gaussianCoords_measurable.comp
    (measurable_fst.prodMk (measurable_snd.const_mul _)))).indicator (MeasurableSet.univ.prod measurableSet_Ioo)
  have hLim:∀z:ℝ×ℝ,Tendsto (fun n=> H n z) atTop (𝓝 ((Set.univ ×ˢ I).indicator (fun z:ℝ×ℝ=> G z.1) z)):=by
    intro z
    by_cases hz:z∈Set.univ ×ˢ I
    · simp only [H,indicator_of_mem hz]
      have he:∀v:ℝ≥0,Tendsto (fun n:ℕ=> heatConvolution v (F n) (gaussianCoords (z.1,(n+1:ℝ)*z.2))) atTop (𝓝 (scalarHeat v f z.1)):=by
        intro v
        have hT:∀n,heatConvolution v (F n) (gaussianCoords (z.1,(n+1:ℝ)*z.2))=
          scalarHeat v f z.1*scalarHeat v (scalarStrip n) ((n+1:ℝ)*z.2):=
          fun n=> scalarHeat_product v hf (scalarStrip_measurable n) _
        simp_rw [hT]
        simpa using tendsto_const_nhds.mul (scalarStrip_heat_limit v hz.2)
      unfold B G squareMoment
      exact ENNReal.continuous_rpow_const.continuousAt.tendsto.comp (tendsto_finset_sum _ (fun i _=> 
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp (((he (t i.succ)).sub (he (t i.castSucc))).norm.pow 2)))
    · simp only [H,indicator_of_notMem hz]
      exact tendsto_const_nhds
  let C:=2*2^(p/2)*heatAdaptiveLpC p
  let E:=∫⁻x:ℝ,ENNReal.ofReal (‖f x‖^p)
  have hPay:∀n,(∫⁻z,H n z) ≤ 2*(C*E):=by
    intro n
    have hB:=actual_complex_heat_monotone_square_Lp t ht (hmF n) (planeStrip_input hf hi n) (hMF n) hp
    change (∫⁻x,B n x) ≤ C*(∫⁻x:Plane,ENNReal.ofReal (‖F n x‖^p)) at hB
    rw [planeStrip_input_moment hf n (by linarith)] at hB
    have hpos:0 < (n+1:ℝ):=by positivity
    calc
      _ ≤ ∫⁻z:ℝ×ℝ,B n (gaussianCoords (z.1,(n+1:ℝ)*z.2)):=by
        apply lintegral_mono
        intro z
        by_cases hz:z∈Set.univ ×ˢ I
        · simp only [H,indicator_of_mem hz];exact le_rfl
        · simp only [H,indicator_of_notMem hz];exact bot_le
      _=ENNReal.ofReal (n+1:ℝ)⁻¹*(∫⁻x:Plane,B n x):=by
        have hm:Measurable (fun z:ℝ×ℝ=>B n (gaussianCoords z)):=(hmB n).comp gaussianCoords_measurable
        rw [transverse_scale_lintegral hm hpos,gaussianCoords_preserving.lintegral_comp (hmB n)]
      _ ≤ ENNReal.ofReal (n+1:ℝ)⁻¹*(C*(E*ENNReal.ofReal (2*(n+1:ℝ)))):=mul_le_mul_left' hB _
      _=2*(C*E):=by
        rw [ENNReal.ofReal_mul (by norm_num:0 ≤ (2:ℝ)),ENNReal.ofReal_ofNat]
        rw [show ENNReal.ofReal (n+1:ℝ)⁻¹*(C*(E*(2*ENNReal.ofReal (n+1:ℝ))))=
          (ENNReal.ofReal (n+1:ℝ)⁻¹*ENNReal.ofReal (n+1:ℝ))*(2*(C*E)) by ring,
          ←ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le),inv_mul_cancel₀ hpos.ne',ENNReal.ofReal_one,one_mul]
  have hFat:=lintegral_liminf_le (μ:=volume) hmH
  have heLim:∀z:ℝ×ℝ,liminf (fun n=> H n z) atTop=(Set.univ ×ˢ I).indicator (fun z:ℝ×ℝ=> G z.1) z:=fun z=> (hLim z).liminf_eq
  simp_rw [heLim] at hFat
  have hUpper:liminf (fun n=> ∫⁻z,H n z) atTop ≤ 2*(C*E):=
    liminf_le_of_le (by isBoundedDefault) (fun b hb=>by
      obtain ⟨n,hn⟩:=hb.exists
      exact hn.trans (hPay n))
  have hProd:(∫⁻z:ℝ×ℝ,(Set.univ ×ˢ I).indicator (fun z:ℝ×ℝ=> G z.1) z)=
      (∫⁻x,G x)*2:=by
    have he:∀z:ℝ×ℝ,(Set.univ ×ˢ I).indicator (fun z:ℝ×ℝ=> G z.1) z=
        G z.1*(I.indicator (fun _=> (1:ℝ≥0∞)) z.2):=by
      intro z
      by_cases hz:z.2∈I  <;>  simp [hz]
    simp_rw [he]
    change (∫⁻z:ℝ×ℝ,G z.1*(I.indicator (fun _=>(1:ℝ≥0∞)) z.2) ∂(volume:Measure ℝ).prod volume)=_
    rw [lintegral_prod_mul hmG.aemeasurable (measurable_const.indicator measurableSet_Ioo).aemeasurable,
      lintegral_indicator measurableSet_Ioo,lintegral_const,one_mul,Measure.restrict_apply_univ]
    congr 1
    change volume (Ioo (-1:ℝ) 1)=_
    rw [Real.volume_Ioo]
    norm_num
  rw [hProd] at hFat
  apply (ENNReal.mul_le_mul_right (by norm_num:(2:ℝ≥0∞)≠0) (by norm_num)).1
  change (∫⁻x,G x)*2 ≤ (C*E)*2
  rw [mul_comm (C*E) 2]
  exact hFat.trans hUpper

end
end Directional
