import R17.CubeTranslationLocal
namespace R17
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap R136
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1500000

lemma cube_pair_integral {d:ℕ}[Nonempty (Fin d)] {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (c:BVSpace d) {r R:ℝ} (hr:0< r) (hR:r<R):
    (∫⁻ x in openCube c r,∫⁻ y in openCube c r,ENNReal.ofReal |u y-u x|) ≤
      volume (openCube (0:BVSpace d) (2*r)) * (ENNReal.ofReal ((d:ℝ)*(2*r))*G.mass (openCube c R)):=by
  let B:=openCube c r
  let E:=fun z:BVSpace d×BVSpace d=>ENNReal.ofReal |u (z.1+z.2)-u z.1|
  have hq:QuasiMeasurePreserving (fun z:BVSpace d×BVSpace d=>z.1+z.2)
      ((volume:Measure (BVSpace d)).prod volume) (volume:Measure (BVSpace d)):=
    quasiMeasurePreserving_fst.comp (measurePreserving_add_prod volume volume).quasiMeasurePreserving
  have hE:AEMeasurable E (volume.prod volume):=
    ((hu.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving hq).sub
      (hu.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving quasiMeasurePreserving_fst)).abs.ennreal_ofReal
  have hB:MeasurableSet B:=openCube_measurable c r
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
    _=∫⁻ v,∫⁻ x in cubeTranslationDomain c v r,ENNReal.ofReal |u (x+v)-u x|:=by
      apply lintegral_congr
      intro v
      rw [←lintegral_indicator (cubeTranslationDomain_measurable c v r)]
      apply lintegral_congr
      intro x
      by_cases hx:x∈cubeTranslationDomain c v r
      · rw [indicator_of_mem hx,indicator_of_mem (show (x,v)∈K from hx)]
      · rw [indicator_of_notMem hx,indicator_of_notMem (show (x,v)∉K from hx)]
    _≤∫⁻ v,(openCube (0:BVSpace d) (2*r)).indicator (fun _=>ENNReal.ofReal ((d:ℝ)*(2*r))*G.mass (openCube c R)) v:=by
      apply lintegral_mono
      intro v
      by_cases hv:v∈openCube (0:BVSpace d) (2*r)
      · rw [indicator_of_mem hv]
        refine (bv_cube_translation_local hu G c v hR).trans ?_
        apply mul_le_mul_right'
        have H:‖v‖≤(d:ℝ)*(2*r):=by
          refine (euclidean_norm_le_coord_sum v).trans ?_
          calc
            _≤∑ i:Fin d,2*r:=Finset.sum_le_sum fun i _=>by simpa using (hv i).le
            _=_:=by simp
        exact ENNReal.ofReal_le_ofReal H
      · rw [indicator_of_notMem hv]
        have hEmpty:cubeTranslationDomain c v r=∅:=by
          apply eq_empty_iff_forall_notMem.mpr
          intro x hx
          apply hv
          intro i
          have h1:=hx.1 i
          have h2:=hx.2 i
          change |x i-c i|<r at h1
          change |(x+v) i-c i|<r at h2
          simp only [PiLp.add_apply] at h2
          have HH:=abs_sub (x i+v i-c i) (x i-c i)
          rw [show x i+v i-c i-(x i-c i)=v i by ring] at HH
          simp only [PiLp.zero_apply,sub_zero]
          linarith
        change (∫⁻ x in cubeTranslationDomain c v r,ENNReal.ofReal |u (x+v)-u x|) ≤ 0
        rw [hEmpty,Measure.restrict_empty,lintegral_zero_measure]
    _=_:=by rw [lintegral_indicator (openCube_measurable _ _),setLIntegral_const,mul_comm]

end
end R17
