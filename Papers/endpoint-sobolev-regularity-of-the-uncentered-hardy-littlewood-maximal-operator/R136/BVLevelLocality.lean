import R136.BVLevelLocalityAction
import R136.ActualGoodBlowupSelection
import Mathlib.Geometry.Manifold.PartitionOfUnity
open scoped Manifold ContDiff
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap Function
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000

/-- Smooth compact cutoff between a compact set and any open neighborhood. -/
lemma compact_smooth_cutoff {d:ℕ} {K D:Set (BVSpace d)} (hK:IsCompact K) (hD:IsOpen D) (hKD:K⊆D):
    ∃ φ:BVSpace d→ℝ,ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ⊆D ∧
      (∀ x,0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x∈K,φ x=1):=by
  obtain ⟨δ,hδ,hδsub⟩:=hK.exists_cthickening_subset_open hD hKD
  obtain ⟨ε,hε,hεK⟩:=hK.exists_isCompact_cthickening
  let r:=min δ ε
  have hr:0<r:=lt_min hδ hε
  have hX:IsCompact (cthickening r K):=hεK.of_isClosed_subset isClosed_cthickening (cthickening_mono (min_le_right _ _) _)
  have hXD:cthickening r K⊆D:=(cthickening_mono (min_le_left _ _) _).trans hδsub
  obtain ⟨φ,hφ,hRange,hSupport,hOne⟩:=exists_msmooth_support_eq_eq_one_iff (𝓘(ℝ,BVSpace d))
    (isOpen_thickening (δ:=r) (E:=K)) hK.isClosed (self_subset_thickening hr K)
  have hs:tsupport φ⊆cthickening r K:=by
    unfold tsupport;rw [hSupport];exact closure_thickening_subset_cthickening r K
  exact ⟨φ,hφ.contDiff,hX.of_isClosed_subset isClosed_closure hs,hs.trans hXD,fun x=>hRange (mem_range_self x),fun x hx=>(hOne x).mp hx⟩

lemma polar_inner_integrable {d:ℕ} {u:BVSpace d→ℝ} (G:PolarGradient univ u) (v:BVSpace d):
    Integrable (fun x=>@inner ℝ _ _ (G.polar x) v) G.mass:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  apply (integrable_const ‖v‖).mono' (G.polar_measurable.aestronglyMeasurable.inner aestronglyMeasurable_const)
  filter_upwards [G.polar_unit] with x hx
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm (G.polar x) v).trans_eq (by rw [hx,one_mul])

lemma compact_test_inner_error {d:ℕ} {u:BVSpace d→ℝ} (G:PolarGradient univ u) (v:BVSpace d)
    {K D:Set (BVSpace d)} (hK:MeasurableSet K) (hD:MeasurableSet D) (hKD:K⊆D)
    (φ:BVSpace d→ℝ) (hφ:Continuous φ) (hφK:HasCompactSupport φ)
    (hs:tsupport φ⊆D) (hb:∀ x,0 ≤ φ x ∧ φ x ≤ 1) (hOne:∀ x∈K,φ x=1):
    |(∫ x,φ x*@inner ℝ _ _ (G.polar x) v ∂G.mass)-(∫ x in K,@inner ℝ _ _ (G.polar x) v ∂G.mass)| ≤ 
      ‖v‖*(G.mass (D\K)).toReal:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  let f:=fun x=>@inner ℝ _ _ (G.polar x) v
  have hI:Integrable f G.mass:=polar_inner_integrable G v
  rw [←integral_indicator hK,←integral_sub (polar_test_integrable G φ hφ hφK v) (hI.indicator hK),←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have H:‖v‖*(G.mass (D\K)).toReal=∫ x,(D\K).indicator (fun _=>‖v‖) x ∂G.mass:=by
    rw [integral_indicator (hD.diff hK),integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ,mul_comm]
  rw [H]
  apply integral_mono_ae ((polar_test_integrable G φ hφ hφK v).sub (hI.indicator hK)).norm
    ((integrable_const _).indicator (hD.diff hK))
  filter_upwards [G.polar_unit] with x hx
  change ‖φ x*f x-K.indicator f x‖ ≤ (D\K).indicator (fun _=>‖v‖) x
  by_cases hKx:x∈K
  · rw [hOne x hKx,indicator_of_mem hKx,one_mul,_root_.sub_self,norm_zero,indicator_of_notMem (fun h=>h.2 hKx)]
  · by_cases hDx:x∈D
    · rw [indicator_of_notMem hKx,indicator_of_mem (show x∈D\K from ⟨hDx,hKx⟩),sub_zero,norm_mul,Real.norm_of_nonneg (hb x).1]
      refine (mul_le_mul_of_nonneg_right (hb x).2 (norm_nonneg _)).trans ?_
      rw [one_mul,Real.norm_eq_abs]
      exact (abs_real_inner_le_norm (G.polar x) v).trans_eq (by rw [hx,one_mul])
    · have hz:φ x=0:=image_eq_zero_of_notMem_tsupport (fun h=>hDx (hs h))
      simp [indicator_of_notMem hKx,indicator_of_notMem (show x∉D\K from fun h=>hDx h.1),hz]

lemma polar_integral_zero_on_compact_level {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) {A K:Set (BVSpace d)}
    (hA:MeasurableSet A) (ha:∀ x∈A,strongApproxValue u x 0) (hK:IsCompact K) (hKA:K⊆A) (v:BVSpace d):
    (∫ x in K,@inner ℝ _ _ (G.polar x) v ∂G.mass)=0:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have H:∀ ε:ℝ,0<ε→|∫ x in K,@inner ℝ _ _ (G.polar x) v ∂G.mass| ≤ 3*‖v‖*ε:=by
    intro ε hε
    obtain ⟨D,hKD,hD,hDt,hDdiff⟩:=hK.measurableSet.exists_isOpen_diff_lt (μ:=G.mass)
      (measure_ne_top _ _) (ENNReal.ofReal_ne_zero_iff.mpr hε)
    obtain ⟨φ,hφ,hφK,hs,hb,hOne⟩:=compact_smooth_cutoff hK hD hKD
    have HA:=level_zero_action_bound hu G hA hD.measurableSet ha φ hφ hφK hs (fun x=>by rw [abs_of_nonneg (hb x).1];exact (hb x).2) v
    have HB:=compact_test_inner_error G v hK.measurableSet hD.measurableSet hKD φ hφ.continuous hφK hs hb hOne
    have HA':(G.mass (D\A)).toReal ≤ ε:=by
      have HH:G.mass (D\A) ≤ G.mass (D\K):=measure_mono (Set.diff_subset_diff_right hKA)
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (HH.trans hDdiff.le)).trans_eq (ENNReal.toReal_ofReal hε.le)
    have HB':(G.mass (D\K)).toReal ≤ ε:=(ENNReal.toReal_mono ENNReal.ofReal_ne_top hDdiff.le).trans_eq (ENNReal.toReal_ofReal hε.le)
    let X : ℝ := ∫ x,φ x*@inner ℝ _ _ (G.polar x) v ∂G.mass
    let Y : ℝ := ∫ x in K,@inner ℝ _ _ (G.polar x) v ∂G.mass
    change |Y| ≤ 3*‖v‖*ε
    change |X| ≤ 2*‖v‖*(G.mass (D\A)).toReal at HA
    change |X-Y| ≤ ‖v‖*(G.mass (D\K)).toReal at HB
    have HC : |Y| ≤ |X|+|X-Y| := by
      calc
        |Y| = |X+(Y-X)| := congrArg abs (by ring)
        _ ≤ |X|+|Y-X| := abs_add_le _ _
        _ = |X|+|X-Y| := by rw [abs_sub_comm Y X]
    nlinarith [mul_le_mul_of_nonneg_left HA' (show 0 ≤ 2*‖v‖ by positivity),
      mul_le_mul_of_nonneg_left HB' (norm_nonneg v)]
  have H0:|∫ x in K,@inner ℝ _ _ (G.polar x) v ∂G.mass| ≤ 0:=by
    have HT:Tendsto (fun n:ℕ=>3*‖v‖*(1/((n:ℝ)+1))) atTop (𝓝 0):=by
      simpa using ((tendsto_const_nhds (x:=3*‖v‖)).mul tendsto_one_div_add_atTop_nhds_zero_nat)
    refine ge_of_tendsto' HT ?_
    intro n
    exact H (1/((n:ℝ)+1)) (by positivity)

  exact abs_eq_zero.mp (le_antisymm H0 (abs_nonneg _))

/-- Genuine BV diffuse locality at level zero, from clipping and real
compact test approximation, with no coarea or BV structure assumption. -/
theorem actualBV_mass_zero_strongLevel {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) {A:Set (BVSpace d)}
    (hA:MeasurableSet A) (ha:∀ x∈A,strongApproxValue u x 0):G.mass A=0:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  by_contra h
  obtain ⟨K,hKA,hK,hKpos⟩:=hA.exists_lt_isCompact (zero_lt_iff.mpr h)
  have hAll(S:Set (BVSpace d)) (hS:IsCompact S):(∫ x in S,G.polar x ∂G.mass.restrict K)=0:=by
    rw [Measure.restrict_restrict hS.measurableSet]
    apply ext_inner_left ℝ
    intro v
    rw [←integral_inner ((polarGradient_integrable G).integrableOn) v,inner_zero_right]
    calc
      (∫ x in S∩K,@inner ℝ _ _ v (G.polar x) ∂G.mass) =
          ∫ x in S∩K,@inner ℝ _ _ (G.polar x) v ∂G.mass :=
        integral_congr_ae (Eventually.of_forall fun x=>(real_inner_comm v (G.polar x)).symm)
      _=0:=polar_integral_zero_on_compact_level hu G hA ha (hS.inter_right hK.isClosed) (inter_subset_right.trans hKA) v
  have H:=ae_eq_zero_of_forall_setIntegral_isCompact_eq_zero ((polarGradient_integrable G).integrableOn (s:=K)) hAll
  letI:NeBot (ae (G.mass.restrict K)):=measure_restrict_neBot G.mass hKpos
  obtain ⟨x,hx,hxunit⟩:=(H.and (ae_restrict_of_ae G.polar_unit)).exists
  change G.polar x=0 at hx
  rw [hx,norm_zero] at hxunit
  norm_num at hxunit

end
end R136
