import R17.L1TranslationContinuity
namespace R17
open MeasureTheory MeasureTheory.Measure Set Metric Real Filter ContinuousLinearMap
open R136
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 2500000
variable {d:ℕ} [Nonempty (Fin d)]
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Real probability mollifier acting on an arbitrary vector field. -/
def vectorMollification (F:X d→E) (n:ℕ) (x:X d):E:=
  ∫y,(shrinkingBump d n).normed volume y • F (x-y) ∂volume

lemma vectorMollification_integrable {F:X d→E} (hF:Integrable F volume) (n:ℕ):
    Integrable (vectorMollification F n) volume:=by
  let k:=(shrinkingBump d n).normed (volume:Measure (X d))
  have hkI:Integrable k volume:=(shrinkingBump d n).continuous_normed.integrable_of_hasCompactSupport
    (shrinkingBump d n).hasCompactSupport_normed
  exact hkI.integrable_convolution (lsmul ℝ ℝ (E:=E)) hF

lemma vector_mollification_error {F:X d→E} (hF:Integrable F volume)
    (n:ℕ) (x:X d):
    ENNReal.ofReal ‖vectorMollification F n x-F x‖≤
      ∫⁻y,ENNReal.ofReal ((shrinkingBump d n).normed volume y)*ENNReal.ofReal ‖F (x-y)-F x‖ ∂volume:=by
  let φ:=shrinkingBump d n
  let k:=φ.normed (volume:Measure (X d))
  have hkC:Continuous k:=φ.continuous_normed
  have hkS:HasCompactSupport k:=φ.hasCompactSupport_normed
  have hkI:Integrable k volume:=hkC.integrable_of_hasCompactSupport hkS
  have hI:Integrable (fun y=>k y • F (x-y)) volume:=
    hkS.convolutionExists_left (lsmul ℝ ℝ (E:=E)) hkC hF.locallyIntegrable x
  have hI':Integrable (fun y=>k y • F x) volume:=hkI.smul_const _
  have hE:Integrable (fun y=>k y • (F (x-y)-F x)) volume:=by
    simpa only [smul_sub] using hI.sub hI'
  have heq:vectorMollification F n x-F x=∫y,k y • (F (x-y)-F x) ∂volume:=by
    simp_rw [smul_sub]
    rw [integral_sub hI hI',integral_smul_const,φ.integral_normed,one_smul]
    rfl
  rw [heq]
  refine (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)).trans_eq ?_
  rw [ofReal_integral_eq_lintegral_ofReal hE.norm (Eventually.of_forall fun _=>norm_nonneg _)]
  apply lintegral_congr
  intro y
  rw [norm_smul,Real.norm_of_nonneg (φ.nonneg_normed (μ:=volume) y),
    ENNReal.ofReal_mul (φ.nonneg_normed (μ:=volume) y)]

/-- L1 convergence of the true vector mollification, for every
integrable vector field (no BV assumption on F). -/
theorem vectorMollification_L1_tends {F:X d→E} (hF:Integrable F volume):
    Tendsto (fun n=>∫x,‖vectorMollification F n x-F x‖ ∂volume) atTop (𝓝 0):=by
  rw [tendsto_order]
  refine ⟨fun b hb=>Eventually.of_forall fun _=>hb.trans_le (integral_nonneg fun _=>norm_nonneg _),?_⟩
  intro ε hε
  have hT:=translation_L1_tends hF
  obtain ⟨r,hr,hR⟩:=Metric.mem_nhds_iff.mp (hT.eventually (Iio_mem_nhds (show 0<ε/2 by positivity)))
  filter_upwards [((shrinkingBump_radius_tends d).eventually (Iio_mem_nhds hr))] with n hn
  let φ:=shrinkingBump d n
  let k:=φ.normed (volume:Measure (X d))
  have hkC:Continuous k:=φ.continuous_normed
  have hkI:Integrable k volume:=hkC.integrable_of_hasCompactSupport φ.hasCompactSupport_normed
  have hm:Measurable k:=hkC.measurable
  have hsub:QuasiMeasurePreserving (fun z:X d×X d=>z.1-z.2)
      ((volume:Measure (X d)).prod volume) (volume:Measure (X d)):=
    quasiMeasurePreserving_fst.comp (measurePreserving_sub_prod volume volume).quasiMeasurePreserving
  have hprod:AEMeasurable (fun z:X d×X d=>ENNReal.ofReal (k z.2)*
      ENNReal.ofReal ‖F (z.1-z.2)-F z.1‖) (volume.prod volume):=
    (hm.comp measurable_snd).ennreal_ofReal.aemeasurable.mul
      ((hF.aestronglyMeasurable.comp_quasiMeasurePreserving hsub).sub
        (hF.aestronglyMeasurable.comp_quasiMeasurePreserving quasiMeasurePreserving_fst)).norm.aemeasurable.ennreal_ofReal
  have H:(∫⁻x,ENNReal.ofReal ‖vectorMollification F n x-F x‖ ∂volume)≤ENNReal.ofReal (ε/2):=by
    calc
      _≤∫⁻x,∫⁻y,ENNReal.ofReal (k y)*ENNReal.ofReal ‖F (x-y)-F x‖ :=
        lintegral_mono fun x=>vector_mollification_error hF n x
      _=∫⁻y,∫⁻x,ENNReal.ofReal (k y)*ENNReal.ofReal ‖F (x-y)-F x‖ :=lintegral_lintegral_swap hprod
      _≤∫⁻y,ENNReal.ofReal (k y)*ENNReal.ofReal (ε/2):=by
        apply lintegral_mono
        intro y
        by_cases hy:y∈Function.support k
        · have hny:‖y‖<φ.rOut:=by
            change y∈Function.support (φ.normed volume) at hy
            rw [φ.support_normed_eq,mem_ball,dist_zero_right] at hy
            exact hy
          have hy':y∈ball (0:X d) r:=by simpa using hny.trans hn
          have hI:Integrable (fun x=>‖F (x-y)-F x‖) volume:=((hF.comp_sub_right y).sub hF).norm
          have H:(∫x,‖F (x-y)-F x‖ ∂volume)<ε/2:=hR hy'
          change (∫⁻x,ENNReal.ofReal (k y)*ENNReal.ofReal ‖F (x-y)-F x‖)≤ENNReal.ofReal (k y)*ENNReal.ofReal (ε/2)
          rw [lintegral_const_mul'' _ hI.aemeasurable.ennreal_ofReal,
            ←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _=>norm_nonneg _)]
          exact mul_le_mul_left' (ENNReal.ofReal_le_ofReal H.le) _
        · have hz:k y=0:=not_not.mp hy
          simp [hz]
      _=_:=by
        rw [lintegral_mul_const _ hm.ennreal_ofReal,
          ←ofReal_integral_eq_lintegral_ofReal hkI (Eventually.of_forall (φ.nonneg_normed (μ:=volume)))]
        change ENNReal.ofReal (∫y,φ.normed volume y)*ENNReal.ofReal (ε/2)=_
        rw [φ.integral_normed,ENNReal.ofReal_one,one_mul]
  have hi:Integrable (fun x=>‖vectorMollification F n x-F x‖) volume:=
    ((vectorMollification_integrable hF n).sub hF).norm
  rw [←ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _=>norm_nonneg _)] at H
  exact ((ENNReal.ofReal_le_ofReal_iff (by positivity:0≤ε/2)).mp H).trans_lt (by linarith)
end
end R17
