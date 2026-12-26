import Directional.ActualTubeGeometry
namespace Directional
open MeasureTheory Set Filter Metric Real
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 1700000
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

lemma tubeAvg_mul_vol (μ:Measure V)[μ.IsAddHaarMeasure] (f:V→ℝ≥0∞)
    {P:ActualTube V}(hP:tubeProper P):
    tubeAverage μ f P*μ (P.set 1)=∫⁻ y in P.set 1,f y ∂μ:=by
  unfold tubeAverage
  rw [←ENNReal.div_eq_inv_mul]
  exact ENNReal.div_mul_cancel (tube_proper_volume_nonzero μ hP) (tube_proper_volume_finite μ P)

lemma lt_tubeAverage_iff (μ:Measure V)[μ.IsAddHaarMeasure] (f:V→ℝ≥0∞)
    {P:ActualTube V}(hP:tubeProper P){a:ℝ≥0∞}:
    a<tubeAverage μ f P↔a*μ (P.set 1)<∫⁻ y in P.set 1,f y ∂μ:=by
  rw [←tubeAvg_mul_vol μ f hP]
  exact (ENNReal.mul_lt_mul_right (tube_proper_volume_nonzero μ hP) (tube_proper_volume_finite μ P)).symm

def expandedTube (P:ActualTube V) (k:ℝ):ActualTube V:=⟨P.center,k•P.displacement,k*P.radius⟩
lemma expandedTube_proper {P:ActualTube V}(hP:tubeProper P){k:ℝ}(hk:0<k):
    tubeProper (expandedTube P k):=by
  unfold tubeProper expandedTube
  simp only [norm_smul,Real.norm_eq_abs,abs_of_pos hk]
  exact ⟨mul_pos hk hP.1,mul_pos hk hP.2.1,mul_le_mul_of_nonneg_left hP.2.2 hk.le⟩

lemma expandedTube_strict {P:ActualTube V}(hP:tubeProper P){k:ℝ}(hk:1<k):
    P.set 1⊆strictTube P.center (k•P.displacement) (k*P.radius) 1:=by
  intro x hx
  have hk0:0<k:=by linarith
  change |axialParam (k•P.displacement) (x-P.center)|<1/2 ∧
    ‖transversePart (k•P.displacement) (x-P.center)‖<k*P.radius
  rw [axialParam_scale_axis hk0,transversePart_scale_axis hk0,abs_div,abs_of_pos hk0,div_lt_iff₀ hk0]
  exact ⟨hx.1.trans_lt (by linarith),hx.2.trans_lt (by nlinarith [hP.2.1])⟩

/-- All superlevel sets are open: enlargement preserves actual tubes and axes,
and its exact volume factor tends to one. Valid even for arbitrary
nonnegative inputs with infinite local integrals. -/
theorem actual_tubeMax_lowerSemicontinuous (μ:Measure V)[μ.IsAddHaarMeasure]
    (S:Set V) (f:V→ℝ≥0∞):LowerSemicontinuous (tubeMax μ S f):=by
  intro x a hx
  obtain ⟨P,hL⟩:=lt_iSup_iff.mp hx
  have hP:tubeProper P.val:=P.property.1
  have hB:= (lt_tubeAverage_iff μ f hP).mp hL
  have hAfin:a≠⊤:=ne_top_of_lt hL
  let C:=μ (P.val.set 1)
  have hCfin:C≠⊤:=tube_proper_volume_finite μ P.val
  have hcont:ContinuousAt (fun k:ℝ=>a*(ENNReal.ofReal (k^Module.finrank ℝ V)*C)) 1:=by
    exact (ENNReal.continuous_const_mul hAfin).continuousAt.comp
      ((ENNReal.continuous_mul_const hCfin).continuousAt.comp
        (ENNReal.continuous_ofReal.continuousAt.comp (continuousAt_id.pow _)))
  have hV:a*(ENNReal.ofReal ((1:ℝ)^Module.finrank ℝ V)*C)<∫⁻ y in P.val.set 1,f y ∂μ:=by
    simpa only [one_pow,ENNReal.ofReal_one,one_mul] using hB
  have he:∀ᶠ k:ℝ in 𝓝 1,a*(ENNReal.ofReal (k^Module.finrank ℝ V)*C)<∫⁻ y in P.val.set 1,f y ∂μ:=
    hcont.eventually (Iio_mem_nhds hV)
  obtain ⟨k,hkV,hk⟩:=((he.filter_mono (nhdsWithin_le_nhds:𝓝[>] (1:ℝ)≤𝓝 1)).and
    (self_mem_nhdsWithin:∀ᶠ k:ℝ in 𝓝[>] 1,1<k)).exists
  have hk0:0<k:=by linarith
  let Q:=expandedTube P.val k
  have hQ:tubeProper Q:=expandedTube_proper hP hk0
  have hsub:P.val.set 1⊆Q.set 1:=(expandedTube_strict hP hk).trans (strictTube_subset _ _ _ _)
  have hA:axisAllowed S Q.displacement:=by
    obtain ⟨u,hu,b,hb,hbe⟩:=P.property.2.1
    exact ⟨u,hu,k*b,mul_ne_zero hk0.ne' hb,by change k•P.val.displacement=(k*b)•u;rw [hbe,smul_smul]⟩
  have hQV:μ (Q.set 1)=ENNReal.ofReal (k^Module.finrank ℝ V)*C:=
    tube_dilate_volume μ _ _ _ hk0
  have hQt:a<tubeAverage μ f Q:=
    (lt_tubeAverage_iff μ f hQ).mpr ((hQV.symm ▸ hkV).trans_le (lintegral_mono_set hsub))
  have hN:strictTube Q.center Q.displacement Q.radius 1∈𝓝 x:=
    (strictTube_open _ _ _ _).mem_nhds (expandedTube_strict hP hk P.property.2.2)
  filter_upwards [hN] with y hy
  let T:{R:ActualTube V//tubeProper R ∧ axisAllowed S R.displacement ∧ y∈R.set 1}:=
    ⟨Q,hQ,hA,strictTube_subset _ _ _ _ hy⟩
  exact hQt.trans_le (le_iSup (fun R:{R:ActualTube V//tubeProper R ∧ axisAllowed S R.displacement ∧ y∈R.set 1}=>tubeAverage μ f R.val) T)

theorem actual_tubeMax_measurable (μ:Measure V)[μ.IsAddHaarMeasure] (S:Set V) (f:V→ℝ≥0∞):
    Measurable (tubeMax μ S f):=(actual_tubeMax_lowerSemicontinuous μ S f).measurable

theorem actual_tubeMax_ae_invariant (μ:Measure V) (S:Set V) {f g:V→ℝ≥0∞}(hfg:f=ᵐ[μ]g):
    tubeMax μ S f=tubeMax μ S g:=by
  funext x;unfold tubeMax
  apply iSup_congr
  intro P
  unfold tubeAverage
  rw [lintegral_congr_ae (ae_restrict_of_ae hfg)]

theorem actual_ballMax_ae_invariant {d:ℕ}(f g:EVec d→ℝ≥0∞)(hfg:f=ᵐ[volume]g):
    R136.posMax 0 f=R136.posMax 0 g:=by
  funext x
  unfold R136.posMax R136.posApertureAvg
  apply iSup_congr;intro r
  apply iSup_congr;intro y
  split_ifs
  · unfold R136.posBallAvg
    rw [lintegral_congr_ae (ae_restrict_of_ae hfg)]
  · rfl

theorem actual_ball_strong_ae {d:ℕ}[Nonempty (Fin d)] (f:EVec d→ℝ≥0∞)
    (hf:AEMeasurable f volume){p:ℝ}(hp:1<p):
    (∫⁻ x,(R136.posMax 0 f x)^p)≤ballStrongC d 0 p*(∫⁻ x,f x^p):=by
  rw [actual_ballMax_ae_invariant f (hf.mk f) hf.ae_eq_mk]
  have hI:(∫⁻ x,f x^p)=(∫⁻ x,hf.mk f x^p):=lintegral_congr_ae (hf.ae_eq_mk.fun_comp (fun t=>t^p))
  rw [hI]
  exact actual_ball_strong_measurable _ hf.measurable_mk (by norm_num) hp
end
end Directional
