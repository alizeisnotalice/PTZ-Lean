import R136.BVStepTraceTail
import R136.BVHalfspaceFlux
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

lemma stepTail_rescale_ratio {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ}
    (hm:Measurable u) (x e:BVSpace d) (a b δ:ℝ) {r:ℝ} (hr:0<r):
    volume {y:BVSpace d|y∈ball 0 1 ∧ δ≤|u (rescaleHomeo x r hr.ne' y)-stepReal a b e y|}/unitVolume d=
      volume (stepTail u x e a b δ r)/volume (ball x r):=by
  let T:=rescaleHomeo x r hr.ne'
  let S:=stepTail u x e a b δ r
  have hS:MeasurableSet S:=measurableSet_ball.inter
    (measurableSet_le measurable_const ((hm.sub (measurable_const.ite (measurableSet_highHalf x e) measurable_const)).abs))
  have hEq:T ⁻¹' S={y:BVSpace d|y∈ball 0 1 ∧ δ≤|u (T y)-stepReal a b e y|}:=by
    ext y
    have hB:T y∈ball x r↔y∈ball 0 1:=by
      have H:=rescaleHomeo_ball_preimage x (0:BVSpace d) hr 1
      rw [rescaleHomeo_apply,smul_zero,add_zero,mul_one] at H
      exact Set.ext_iff.mp H y
    have hE:T y∈highHalf x e↔y∈highHalf (0:BVSpace d) e:=by
      unfold T highHalf
      simp only [mem_setOf_eq,rescaleHomeo_apply,add_sub_cancel_left,_root_.sub_zero,real_inner_smul_left]
      exact mul_pos_iff_of_pos_left hr
    change T y∈ball x r ∧ δ≤|u (T y)-(if T y∈highHalf x e then b else a)|↔
      y∈ball 0 1 ∧ δ≤|u (T y)-stepReal a b e y|
    simp only [hB,hE,stepReal]
  have hVol:=congrArg (fun μ:Measure (BVSpace d)=>μ S) (rescaleHomeo_map_volume x hr)
  change Measure.map T volume S=(ENNReal.ofReal (r^d))⁻¹ • volume S at hVol
  rw [Measure.map_apply T.continuous.measurable hS,smul_eq_mul,hEq] at hVol
  rw [hVol,volume_ball_scale x hr]
  have hr0:ENNReal.ofReal (r^d)≠0:=ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hr _)
  simp only [div_eq_mul_inv]
  rw [ENNReal.mul_inv (Or.inl hr0) (Or.inl ENNReal.ofReal_ne_top)]
  ac_rfl

/-- Two step templates agreeing with one actual datum in density
coincide almost everywhere on the unit ball. This is exact, including
degenerate constant templates and all orientations. -/
theorem two_step_density_models_equal {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ}
    (hm:Measurable u) (x e f:BVSpace d) (a b c D:ℝ)
    (hA:∀δ:ℝ,0<δ→Tendsto (fun r:ℝ=>volume (stepTail u x e a b δ r)/volume (ball x r)) (𝓝[>] 0) (𝓝 0))
    (hB:∀δ:ℝ,0<δ→Tendsto (fun r:ℝ=>volume (stepTail u x f c D δ r)/volume (ball x r)) (𝓝[>] 0) (𝓝 0)):
    stepReal a b e=ᵐ[volume.restrict (ball (0:BVSpace d) 1)]stepReal c D f:=by
  let E:=fun δ:ℝ=>{y:BVSpace d|y∈ball 0 1 ∧ δ≤|stepReal a b e y-stepReal c D f y|}
  have hZ(δ:ℝ)(hδ:0<δ):volume (E δ)=0:=by
    let η:=δ/2
    have hη:0<η:=by unfold η;positivity
    have HT:Tendsto (fun r:ℝ=>volume (stepTail u x e a b η r)/volume (ball x r)+
      volume (stepTail u x f c D η r)/volume (ball x r)) (𝓝[>] 0) (𝓝 0):=by simpa only [add_zero] using (hA η hη).add (hB η hη)
    have H:∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),volume (E δ)/unitVolume d≤volume (stepTail u x e a b η r)/volume (ball x r)+
      volume (stepTail u x f c D η r)/volume (ball x r):=by
      filter_upwards [self_mem_nhdsWithin] with r hr
      let T:=rescaleHomeo x r hr.ne'
      let A:={y:BVSpace d|y∈ball 0 1 ∧ η≤|u (T y)-stepReal a b e y|}
      let B:={y:BVSpace d|y∈ball 0 1 ∧ η≤|u (T y)-stepReal c D f y|}
      have hSub:E δ⊆A∪B:=by
        intro y hy
        by_cases h:η≤|u (T y)-stepReal a b e y|
        · exact Or.inl ⟨hy.1,h⟩
        · right
          refine ⟨hy.1,?_⟩
          have H:|stepReal a b e y-stepReal c D f y|≤|u (T y)-stepReal a b e y|+|u (T y)-stepReal c D f y|:=by
            calc
              _=|(stepReal a b e y-u (T y))+(u (T y)-stepReal c D f y)|:=congrArg abs (by ring)
              _≤_:= (abs_add_le _ _).trans_eq (by rw [abs_sub_comm (stepReal a b e y)])
          unfold η at *
          linarith [hy.2,lt_of_not_ge h]
      rw [←stepTail_rescale_ratio hm x e a b η hr,←stepTail_rescale_ratio hm x f c D η hr,←ENNReal.add_div]
      exact ENNReal.div_le_div_right ((measure_mono hSub).trans (measure_union_le _ _)) _
    have h0:volume (E δ)/unitVolume d=0:=le_antisymm (ge_of_tendsto HT H) (zero_le _)
    exact (ENNReal.div_eq_zero_iff.mp h0).resolve_right (unitVolume_ne_top d)
  change ∀ᵐ y ∂volume.restrict (ball (0:BVSpace d) 1),stepReal a b e y=stepReal c D f y
  rw [ae_iff]
  have hEq:{y:BVSpace d|¬stepReal a b e y=stepReal c D f y}∩ball 0 1⊆⋃ k:ℕ,E (1/((k:ℝ)+1)):=by
    intro y hy
    have hpos:0 < |stepReal a b e y-stepReal c D f y| := abs_pos.mpr (sub_ne_zero.mpr hy.1)
    obtain ⟨k,hk⟩:=exists_nat_one_div_lt hpos
    exact mem_iUnion.mpr ⟨k,hy.2,hk.le⟩
  rw [Measure.restrict_apply' measurableSet_ball]
  exact measure_mono_null hEq (measure_iUnion_null fun k=>hZ _ (by positivity))

/-- An actual strong step limit and a candidate step limit in density
force the latter to be a genuine strong L1 step limit at all radii. -/
theorem upgrade_step_density_to_strong {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ}
    (hm:Measurable u) (hu:LocallyIntegrable u volume) (x e f:BVSpace d) (a b c D:ℝ)
    (hA:Tendsto (fun r:ℝ=>posBallAvg (stepError u a b x e) x r) (𝓝[>] 0) (𝓝 0))
    (hB:∀δ:ℝ,0<δ→Tendsto (fun r:ℝ=>volume (stepTail u x f c D δ r)/volume (ball x r)) (𝓝[>] 0) (𝓝 0)):
    Tendsto (fun r:ℝ=>posBallAvg (stepError u c D x f) x r) (𝓝[>] 0) (𝓝 0):=by
  have hEq:=two_step_density_models_equal hm x e f a b c D
    (fun δ hδ=>stepTail_tends_zero hm x e a b hδ hA) hB
  apply hA.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [stepDatum_avg_rescale hu x e a b hr,stepDatum_avg_rescale hu x f c D hr]
  congr 2
  apply integral_congr_ae
  filter_upwards [hEq] with y hy
  change stepReal a b e y=stepReal c D f y at hy
  change ‖u (rescaleHomeo x r hr.ne' y)-stepReal a b e y‖=
    ‖u (rescaleHomeo x r hr.ne' y)-stepReal c D f y‖
  rw [hy]

end
end R136
