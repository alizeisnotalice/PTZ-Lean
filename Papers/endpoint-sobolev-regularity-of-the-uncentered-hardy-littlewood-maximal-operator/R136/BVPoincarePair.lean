import R136.BVLocalTranslation
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1500000

lemma ball_pair_integral {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (c:BVSpace d) {r R:ℝ} (hr:0< r) (hR:r<R):
    (∫⁻ x in ball c r,∫⁻ y in ball c r,ENNReal.ofReal |u y-u x|) ≤
      volume (ball (0:BVSpace d) (2*r)) * (ENNReal.ofReal (2*r)*G.mass (ball c R)):=by
  let B:=ball c r
  let E:=fun z:BVSpace d×BVSpace d=>ENNReal.ofReal |u (z.1+z.2)-u z.1|
  have hq:QuasiMeasurePreserving (fun z:BVSpace d×BVSpace d=>z.1+z.2)
      ((volume:Measure (BVSpace d)).prod volume) (volume:Measure (BVSpace d)):=
    quasiMeasurePreserving_fst.comp (measurePreserving_add_prod volume volume).quasiMeasurePreserving
  have hE:AEMeasurable E (volume.prod volume):=
    ((hu.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving hq).sub
      (hu.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving quasiMeasurePreserving_fst)).abs.ennreal_ofReal
  have hB:MeasurableSet B:=measurableSet_ball
  let K:Set (BVSpace d×BVSpace d):={z|z.1∈B ∧ z.1+z.2∈B}
  have hK:MeasurableSet K:=(hB.preimage measurable_fst).inter (hB.preimage (measurable_fst.add measurable_snd))
  have hfun:AEMeasurable (K.indicator E) (volume.prod volume):=hE.indicator hK
  have eq1(x:BVSpace d):(∫⁻ y in B,ENNReal.ofReal |u y-u x|)=
      (∫⁻ v in (fun v:BVSpace d=>x+v) ⁻¹' B,ENNReal.ofReal |u (x+v)-u x|):=by
    have hP:MeasurableSet ((fun v:BVSpace d=>x+v) ⁻¹' B):=hB.preimage (measurable_const.add measurable_id)
    rw [←lintegral_indicator hB,←lintegral_indicator hP]
    let f:=B.indicator (fun y:BVSpace d=>ENNReal.ofReal |u y-u x|)
    have hm:AEMeasurable f volume:=((hu.aestronglyMeasurable.aemeasurable.sub aemeasurable_const).abs.ennreal_ofReal).indicator hB
    have hf:(fun v:BVSpace d=>((fun v:BVSpace d=>x+v) ⁻¹' B).indicator (fun v=>ENNReal.ofReal |u (x+v)-u x|) v)=f ∘ (fun v=>x+v):=by
      funext v
      change ((fun v:BVSpace d=>x+v) ⁻¹' B).indicator (fun v=>ENNReal.ofReal |u (x+v)-u x|) v=B.indicator (fun y=>ENNReal.ofReal |u y-u x|) (x+v)
      by_cases hv:x+v∈B
      · rw [indicator_of_mem (show v∈(fun v:BVSpace d=>x+v) ⁻¹' B from hv),indicator_of_mem hv]
      · rw [indicator_of_notMem (show v∉(fun v:BVSpace d=>x+v) ⁻¹' B from hv),indicator_of_notMem hv]
    rw [hf]
    exact ((measurePreserving_add_left volume x).lintegral_comp_emb (MeasurableEquiv.addLeft x).measurableEmbedding f).symm
  calc
    _=∫⁻ x in B,∫⁻ v in (fun v:BVSpace d=>x+v) ⁻¹' B,E (x,v):=by
      apply lintegral_congr
      exact eq1
    _=∫⁻ x,∫⁻ v,K.indicator E (x,v):=by
      rw [←lintegral_indicator hB]
      apply lintegral_congr
      intro x
      have hP:MeasurableSet ((fun v:BVSpace d=>x+v) ⁻¹' B):=hB.preimage (measurable_const.add measurable_id)
      by_cases hx:x∈B
      · rw [indicator_of_mem hx,←lintegral_indicator hP]
        apply lintegral_congr
        intro v
        by_cases hv:x+v∈B
        · rw [indicator_of_mem (show v∈(fun v:BVSpace d=>x+v) ⁻¹' B from hv),indicator_of_mem (show (x,v)∈K from ⟨hx,hv⟩)]
        · rw [indicator_of_notMem (show v∉(fun v:BVSpace d=>x+v) ⁻¹' B from hv),indicator_of_notMem (show (x,v)∉K from fun h=>hv h.2)]
      · rw [indicator_of_notMem hx]
        have H:(fun v:BVSpace d=>K.indicator E (x,v))=fun _=>0:=by
          funext v;rw [indicator_of_notMem (show (x,v)∉K from fun h=>hx h.1)]
        rw [H,lintegral_zero]
    _=∫⁻ v,∫⁻ x,K.indicator E (x,v):=lintegral_lintegral_swap hfun
    _=∫⁻ v,∫⁻ x in translationDomain c v r,ENNReal.ofReal |u (x+v)-u x|:=by
      apply lintegral_congr
      intro v
      rw [←lintegral_indicator (translationDomain_measurable c v r)]
      apply lintegral_congr
      intro x
      by_cases hx:x∈translationDomain c v r
      · rw [indicator_of_mem hx,indicator_of_mem (show (x,v)∈K from hx)]
      · rw [indicator_of_notMem hx,indicator_of_notMem (show (x,v)∉K from hx)]
    _≤∫⁻ v,(ball (0:BVSpace d) (2*r)).indicator (fun _=>ENNReal.ofReal (2*r)*G.mass (ball c R)) v:=by
      apply lintegral_mono
      intro v
      by_cases hv:v∈ball (0:BVSpace d) (2*r)
      · rw [indicator_of_mem hv]
        refine (bv_translation_local hu G c v hR).trans ?_
        apply mul_le_mul_right'
        have H:‖v‖<2*r:=by simpa [mem_ball,dist_zero_right] using hv
        exact ENNReal.ofReal_le_ofReal H.le
      · rw [indicator_of_notMem hv]
        have hEmpty:translationDomain c v r=∅:=by
          apply eq_empty_iff_forall_notMem.mpr
          intro x hx
          apply hv
          rw [mem_ball,dist_zero_right]
          have hx1:dist x c< r:=hx.1
          have hx2:dist (x+v) c< r:=hx.2
          have H:=dist_triangle (x+v) c x
          rw [show dist (x+v) x=‖v‖ by rw [dist_eq_norm];congr 1;abel,dist_comm c x] at H
          linarith
        change (∫⁻ x in translationDomain c v r,ENNReal.ofReal |u (x+v)-u x|) ≤ 0
        rw [hEmpty,Measure.restrict_empty,lintegral_zero_measure]
    _=_:=by rw [lintegral_indicator measurableSet_ball,setLIntegral_const,mul_comm]

end
end R136
