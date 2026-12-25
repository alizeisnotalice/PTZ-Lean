import R136.TruncationKernel
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1700000

lemma smoothKernel_ball_integral {d:ℕ} {u:BVSpace d→ℝ} (G:PolarGradient univ u)
    (n:ℕ) (c:BVSpace d) {r R:ℝ} (hR:r+(shrinkingBump d n).rOut  ≤  R):
    (∫⁻ x in ball c r,smoothKernel G n x)  ≤  G.mass (ball c R):=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  let φ:=shrinkingBump d n
  unfold smoothKernel
  have hm:Measurable (fun z:BVSpace d×BVSpace d=>ENNReal.ofReal (φ.normed volume (z.1-z.2))):=
    (((φ.contDiff_normed (μ:=volume) (n:=0)).continuous.measurable.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have H(y:BVSpace d):(∫⁻ x in ball c r,ENNReal.ofReal (φ.normed volume (x-y)))  ≤  (ball c R).indicator (fun _=>1) y:=by
    by_cases hy:y∈ball c R
    · rw [indicator_of_mem hy]
      exact (lintegral_mono' (Measure.restrict_le_self) (le_refl _)).trans_eq (normedBump_shift_integral n y)
    · rw [indicator_of_notMem hy]
      apply le_of_eq
      have Hz:∀ᵐ x ∂volume.restrict (ball c r),ENNReal.ofReal (φ.normed volume (x-y))=0 :=by
        filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_ball (x:=c) (ε:=r))] with x hx
        have hker:φ.normed volume (x-y)=0 :=by
          by_contra hn
          have H':x-y∈Function.support (φ.normed volume):=hn
          rw [φ.support_normed_eq,mem_ball,dist_zero_right,←dist_eq_norm,dist_comm] at H'
          apply hy
          exact (dist_triangle y x c).trans_lt (by linarith [show dist x c< r from hx,show r+φ.rOut  ≤  R from hR])
        simp [hker]
      exact (lintegral_congr_ae Hz).trans lintegral_zero
  exact (lintegral_mono H).trans_eq (by rw [lintegral_indicator measurableSet_ball];simp)

/-- Starting points and their translates both remain in the same ball. -/
def translationDomain {d:ℕ} (c v:BVSpace d) (r:ℝ):Set (BVSpace d):=
  ball c r ∩ (fun x=>x+v) ⁻¹' (ball c r)

lemma translationDomain_measurable {d:ℕ} (c v:BVSpace d) (r:ℝ):MeasurableSet (translationDomain c v r):=
  measurableSet_ball.inter (measurableSet_ball.preimage (measurable_id.add measurable_const))

lemma translationDomain_segment {d:ℕ} (c v:BVSpace d) (r:ℝ) {x:BVSpace d} (hx:x∈translationDomain c v r)
    {t:ℝ} (ht:t∈Icc (0:ℝ) 1): x+t•v∈ball c r:=by
  have H: (1-t)•x+t•(x+v)∈ball c r:= (convex_ball c r) hx.1 hx.2 (by linarith [ht.2]) ht.1 (by ring)
  rw [smul_add,←add_assoc,←add_smul,sub_add_cancel,one_smul] at H
  exact H

lemma smooth_translation_local {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (n:ℕ) (c v:BVSpace d) {r R:ℝ}
    (hR:r+(shrinkingBump d n).rOut  ≤  R):
    (∫⁻ x in translationDomain c v r,ENNReal.ofReal |mollification u n (x+v)-mollification u n x|)  ≤ 
      ENNReal.ofReal ‖v‖*G.mass (ball c R) :=by
  let D:=translationDomain c v r
  calc
    _ ≤ ∫⁻ x in D,∫⁻ t in Ioc (0:ℝ) 1,ENNReal.ofReal ‖v‖*smoothKernel G n (x+t•v):=
      lintegral_mono fun x=>smooth_pointwise_translation hu G n x v
    _=∫⁻ t in Ioc (0:ℝ) 1,∫⁻ x in D,ENNReal.ofReal ‖v‖*smoothKernel G n (x+t•v):=by
      apply lintegral_lintegral_swap
      exact (measurable_const.mul ((smoothKernel_measurable G n).comp
        (measurable_fst.add (measurable_snd.smul measurable_const)))).aemeasurable
    _ ≤ ∫⁻ t in Ioc (0:ℝ) 1,ENNReal.ofReal ‖v‖*G.mass (ball c R) :=by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with t ht
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply mul_le_mul_left'
      have hM:Measurable (smoothKernel G n):=smoothKernel_measurable G n
      have hD:MeasurableSet D:=translationDomain_measurable c v r
      have hsub:D⊆(fun x:BVSpace d=>x+t•v) ⁻¹' ball c r:=
        fun _ hx=>translationDomain_segment c v r hx ⟨ht.1.le,ht.2⟩
      calc
        _ ≤ ∫⁻ x in (fun x:BVSpace d=>x+t•v) ⁻¹' ball c r,smoothKernel G n (x+t•v):=
          lintegral_mono' (Measure.restrict_mono hsub (le_refl _)) (le_refl _)
        _=∫⁻ x in ball c r,smoothKernel G n x:=by
          have hP:MeasurableSet ((fun x:BVSpace d=>x+t•v) ⁻¹' ball c r):=measurableSet_ball.preimage (measurable_id.add measurable_const)
          rw [←lintegral_indicator hP,←lintegral_indicator measurableSet_ball]
          have eq:(fun x:BVSpace d=>((fun x:BVSpace d=>x+t•v) ⁻¹' ball c r).indicator
            (fun x=>smoothKernel G n (x+t•v)) x)=fun x=>((ball c r).indicator (smoothKernel G n)) (x+t•v):=by
            funext x
            by_cases hx:x+t•v∈ball c r
            · rw [indicator_of_mem (show x∈(fun x:BVSpace d=>x+t•v) ⁻¹' ball c r from hx),indicator_of_mem hx]
            · rw [indicator_of_notMem (show x∉(fun x:BVSpace d=>x+t•v) ⁻¹' ball c r from hx),indicator_of_notMem hx]
          rw [eq]
          exact (measurePreserving_add_right volume (t•v)).lintegral_comp (hM.indicator measurableSet_ball)
        _ ≤ _:=smoothKernel_ball_integral G n c hR
    _=_:=by rw [setLIntegral_const,Real.volume_Ioc];simp

/-- Local translation bound with outer radius R (open ball). -/
theorem bv_translation_local {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (c v:BVSpace d) {r R:ℝ} (hR:r<R):
    (∫⁻ x in translationDomain c v r,ENNReal.ofReal |u (x+v)-u x|) ≤ ENNReal.ofReal ‖v‖*G.mass (ball c R) :=by
  let F:ℕ→BVSpace d→ℝ≥0∞:=fun n x=>ENNReal.ofReal |mollification u n (x+v)-mollification u n x|
  have hm(n:ℕ):Measurable (F n):=by
    exact (((mollification_continuous hu n).comp (continuous_id.add continuous_const)).sub
      (mollification_continuous hu n)).abs.measurable.ennreal_ofReal
  have ha:=mollification_ae_tends hu
  have ha':∀ᵐ x ∂volume,Tendsto (fun n=>mollification u n (x+v)) atTop (𝓝 (u (x+v))) :=
    (measurePreserving_add_right volume v).quasiMeasurePreserving.ae ha
  have hlim:∀ᵐ x ∂volume,liminf (fun n=>F n x) atTop=ENNReal.ofReal |u (x+v)-u x| :=by
    filter_upwards [ha,ha'] with x hx hx'
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hx'.sub hx).abs).liminf_eq
  have hlim':(fun x=>liminf (fun n=>F n x) atTop)=ᵐ[volume.restrict (translationDomain c v r)]fun x=>ENNReal.ofReal |u (x+v)-u x| :=ae_restrict_of_ae hlim
  have hSmall:∀ᶠ n:ℕ in atTop,r+(shrinkingBump d n).rOut  ≤  R:=by
    filter_upwards [(shrinkingBump_radius_tends d).eventually (Iio_mem_nhds (by linarith:0<R-r))] with n hn
    linarith
  calc
    _ = ∫⁻ x in translationDomain c v r,liminf (fun n=>F n x) atTop :=lintegral_congr_ae hlim'.symm
    _  ≤  liminf (fun n=>∫⁻ x in translationDomain c v r,F n x) atTop :=lintegral_liminf_le hm
    _  ≤  _:=liminf_le_of_le (h:=fun b hb=>by
      obtain ⟨n,hn,hs⟩:=(hb.and hSmall).exists
      exact hn.trans (smooth_translation_local hu G n c v hs))

end
end R136
