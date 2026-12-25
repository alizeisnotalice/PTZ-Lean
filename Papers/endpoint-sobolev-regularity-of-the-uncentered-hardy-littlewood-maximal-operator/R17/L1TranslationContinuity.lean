import R17.JointValueBV
import Mathlib.MeasureTheory.Function.ContinuousMapDense
namespace R17
open MeasureTheory Set Metric Real Filter ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 2400000
variable {d:ℕ} [Nonempty (Fin d)]
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- L1 continuity of genuine translations for compact continuous
vector-valued inputs. A fixed compact majorant controls the whole
neighborhood of zero, independent of the translation parameter. -/
lemma compact_translation_L1_tends {f:X d→E} (hf:Continuous f)(hS:HasCompactSupport f):
    Tendsto (fun v:X d=>∫x,‖f (x-v)-f x‖ ∂volume) (𝓝 0) (𝓝 0):=by
  obtain ⟨R,hR⟩:=(Metric.isBounded_iff_subset_closedBall (0:X d)).mp hS.isBounded
  obtain ⟨B,hB⟩:=hS.exists_bound_of_continuous hf
  have hB0:0≤B:=(norm_nonneg _).trans (hB 0)
  let T:=closedBall (0:X d) (R+1)
  have hDom:Integrable (T.indicator (fun _=>(2*B:ℝ))) volume:=integrable_indicator_iff measurableSet_closedBall |>.mpr
    (integrableOn_const measure_closedBall_lt_top.ne)
  have hI:∀v:X d,Integrable (fun x=>‖f (x-v)-f x‖) volume:=fun v=>
    (((hf.integrable_of_hasCompactSupport hS).comp_sub_right v).sub
      (hf.integrable_of_hasCompactSupport hS)).norm
  have H:Tendsto (fun v:X d=>∫x,‖f (x-v)-f x‖ ∂volume) (𝓝 0)
      (𝓝 (∫x:X d,(0:ℝ) ∂volume)):=by
    apply tendsto_integral_filter_of_dominated_convergence (T.indicator (fun _=>2*B))
    · exact Eventually.of_forall fun v=>(hI v).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds (0:X d) one_pos] with v hv
      apply Eventually.of_forall
      intro x
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      by_cases hx:x∈T
      · rw [indicator_of_mem hx]
        exact (norm_sub_le _ _).trans (by linarith [hB (x-v),hB x])
      · rw [indicator_of_notMem hx]
        have hx':R+1<‖x‖:=by simpa [T] using hx
        have hv':‖v‖<1:=by simpa using hv
        have hzero:f x=0:=by
          by_contra hn
          have hh:‖x‖≤R:=by simpa using hR (subset_tsupport _ hn)
          linarith
        have hzero':f (x-v)=0:=by
          by_contra hn
          have hh:‖x-v‖≤R:=by simpa using hR (subset_tsupport _ hn)
          have H:=norm_sub_le x v
          have H':‖x‖≤‖x-v‖+‖v‖:=by simpa using norm_add_le (x-v) v
          linarith
        simp [hzero,hzero']
    · exact hDom
    · exact Eventually.of_forall fun x=>by
        have hC:Continuous (fun v:X d=>‖f (x-v)-f x‖):=((hf.comp (continuous_const.sub continuous_id)).sub continuous_const).norm
        simpa using (hC.continuousAt (x:=(0:X d))).tendsto
  simpa using H

/-- Arbitrary actual integrable vector field: translations tend to the
identity in L1. The proof uses Mathlib's true compact-continuous density
theorem, not a smoothness or BV assumption on the vector field. -/
theorem translation_L1_tends {f:X d→E} (hf:Integrable f volume):
    Tendsto (fun v:X d=>∫x,‖f (x-v)-f x‖ ∂volume) (𝓝 0) (𝓝 0):=by
  rw [tendsto_order]
  refine ⟨fun b hb=>Eventually.of_forall fun _=>hb.trans_le (integral_nonneg fun _=>norm_nonneg _),?_⟩
  intro ε hε
  obtain ⟨g,hgS,herr,hgc,hgi⟩:=hf.exists_hasCompactSupport_integral_sub_le (show 0<ε/4 by positivity)
  filter_upwards [(compact_translation_L1_tends hgc hgS).eventually (Iio_mem_nhds (show 0<ε/4 by positivity))] with v hv
  have hft:Integrable (fun x=>f (x-v)) volume:=hf.comp_sub_right v
  have hgt:Integrable (fun x=>g (x-v)) volume:=hgi.comp_sub_right v
  have hA:Integrable (fun x=>‖f (x-v)-g (x-v)‖) volume:=(hft.sub hgt).norm
  have hM:Integrable (fun x=>‖g (x-v)-g x‖) volume:=(hgt.sub hgi).norm
  have hB:Integrable (fun x=>‖g x-f x‖) volume:=(hgi.sub hf).norm
  have hErr: (∫x,‖f (x-v)-g (x-v)‖ ∂volume)=∫x,‖f x-g x‖ ∂volume:=by
    exact integral_sub_right_eq_self (fun x=>‖f x-g x‖) v
  have hErr':(∫x,‖g x-f x‖ ∂volume)=∫x,‖f x-g x‖ ∂volume:=by simp_rw [norm_sub_rev (g _)]
  have H:(∫x,‖f (x-v)-f x‖ ∂volume)≤
      (∫x,‖f (x-v)-g (x-v)‖ ∂volume)+(∫x,‖g (x-v)-g x‖ ∂volume)+(∫x,‖g x-f x‖ ∂volume):=by
    have hI:Integrable (fun x=>‖f (x-v)-g (x-v)‖+‖g (x-v)-g x‖) volume:=hA.add hM
    rw [←integral_add hA hM,←integral_add hI hB]
    apply integral_mono (hft.sub hf).norm ((hA.add hM).add hB)
    intro x
    change ‖f (x-v)-f x‖≤‖f (x-v)-g (x-v)‖+‖g (x-v)-g x‖+‖g x-f x‖
    have H1:=norm_add_le (f (x-v)-g (x-v)) (g (x-v)-f x)
    rw [sub_add_sub_cancel] at H1
    have H2:=norm_add_le (g (x-v)-g x) (g x-f x)
    rw [sub_add_sub_cancel] at H2
    linarith
  rw [hErr,hErr'] at H
  linarith

end
end R17
