import R136.BVNormalizedPolar
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000
lemma stepDatum_avg_rescale_s {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (x e:BVSpace d) (a b:ℝ) {r s:ℝ} (hr:0<r) (hs:0<s):
    posBallAvg (stepError u a b x e) x (r*s)=
      ENNReal.ofReal (∫ y in ball (0:BVSpace d) s,‖u (rescaleHomeo x r hr.ne' y)-(if y∈highHalf 0 e then b else a)‖)/volume (ball (0:BVSpace d) s):=by
  have H:=affine_posBallAvg x (0:BVSpace d) hr hs (stepError u a b x e)
  rw [rescaleHomeo_apply,smul_zero,add_zero] at H
  rw [←H]
  unfold posBallAvg
  congr 1
  simp_rw [stepDatum_rescale u x e _ a b hr]
  have hI:IntegrableOn (fun y:BVSpace d=>if y∈highHalf 0 e then b else a) (ball 0 s) volume:=by
    let μ:=volume.restrict (ball (0:BVSpace d) s)
    letI:IsFiniteMeasure μ:=⟨by unfold μ;rw [Measure.restrict_apply_univ];exact measure_ball_lt_top⟩
    refine (integrable_const (|a|+|b|)).mono'
      ((measurable_const.ite (measurableSet_highHalf 0 e) measurable_const).aestronglyMeasurable) ?_
    apply Eventually.of_forall
    intro y
    change ‖(if y∈highHalf (0:BVSpace d) e then b else a)‖≤|a|+|b|
    by_cases hy:y∈highHalf (0:BVSpace d) e <;> simp [hy,Real.norm_eq_abs,abs_nonneg]
  symm
  exact ofReal_integral_eq_lintegral_ofReal ((localIntegrable_ball (affine_localIntegrable hu x hr) 0 s).sub hI).norm
    (Eventually.of_forall fun _=>norm_nonneg _)


lemma stepDatum_L1_seq {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (x e:BVSpace d) (a b:ℝ) (hT:Tendsto (fun r:ℝ=>posBallAvg (stepError u a b x e) x r) (𝓝[>] 0) (𝓝 0))
    (r:ℕ→ℝ) (hr:∀j,0<r j) (hR:Tendsto r atTop (𝓝 0)) {s:ℝ} (hs:0<s):
    Tendsto (fun j=>∫ y in ball (0:BVSpace d) s,‖u (rescaleHomeo x (r j) (hr j).ne' y)-
      (if y∈highHalf 0 e then b else a)‖) atTop (𝓝 0):=by
  let V:=volume (ball (0:BVSpace d) s)
  have hV:0<V:=measure_ball_pos volume _ hs
  have hVt:V≠⊤:=measure_ball_lt_top.ne
  have hR':Tendsto (fun j=>r j*s) atTop (𝓝[>] (0:ℝ)):=tendsto_nhdsWithin_iff.mpr ⟨
    by simpa using hR.mul_const s,Eventually.of_forall fun j=>mul_pos (hr j) hs⟩
  have H:=((ENNReal.continuous_mul_const (a:=V) hVt).continuousAt.tendsto.comp (hT.comp hR'))
  have hF:Tendsto (fun j=>ENNReal.ofReal (∫ y in ball (0:BVSpace d) s,
    ‖u (rescaleHomeo x (r j) (hr j).ne' y)-(if y∈highHalf 0 e then b else a)‖)) atTop (𝓝 0):=by
    have HE(j:ℕ):posBallAvg (stepError u a b x e) x (r j*s)*V=
      ENNReal.ofReal (∫ y in ball (0:BVSpace d) s,‖u (rescaleHomeo x (r j) (hr j).ne' y)-
        (if y∈highHalf 0 e then b else a)‖):=by
      rw [stepDatum_avg_rescale_s hu x e a b (hr j) hs]
      exact ENNReal.div_mul_cancel hV.ne' hVt
    simpa only [zero_mul] using H.congr HE
  have HT:=(ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hF
  simpa only [Function.comp_def,ENNReal.toReal_ofReal (integral_nonneg fun _=>norm_nonneg _),ENNReal.toReal_zero] using HT

end
end R136
