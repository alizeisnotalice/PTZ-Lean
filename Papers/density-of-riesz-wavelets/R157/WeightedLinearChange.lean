import R157.ActualLatticeDensity
import R157.ActualWeightedDensity
namespace R157
open Set Filter MeasureTheory
open scoped ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 1100000
variable {d:ℕ}

/-- Exact pushforward of an actual weighted measure under an arbitrary
invertible real linear map. No Euclidean-only normalization assumption. -/
theorem weighted_map_aut (B:Aut (d+1))(w:X (d+1)→ℝ≥0∞):
    Measure.map B (volume.withDensity w)=
      ENNReal.ofReal ((detAbs B)⁻¹) • volume.withDensity (fun y=>w (B⁻¹ y)):=by
  ext s hs
  rw [Measure.map_apply B.continuous.measurable hs,withDensity_apply w (B.continuous.measurable hs)]
  rw [←lintegral_indicator (B.continuous.measurable hs)]
  have hEq:(B ⁻¹' s).indicator w=(s.indicator (fun y=>w (B⁻¹ y))) ∘ B:=by
    funext x
    by_cases hx:B x∈s
    · rw [Set.indicator_of_mem (show x∈B ⁻¹' s from hx)]
      simp only [Function.comp_apply,Set.indicator_of_mem hx,←aut_mul_apply,inv_mul_cancel]
      rfl
    · rw [Set.indicator_of_notMem (show x∉B ⁻¹' s from hx)]
      simp only [Function.comp_apply,Set.indicator_of_notMem hx]
  rw [hEq]
  change (∫⁻ x, s.indicator (fun y=>w (B⁻¹ y)) (B x))= _
  rw [←(aut_measurableEmbedding B).lintegral_map,map_volume_aut,lintegral_smul_measure,lintegral_indicator hs,
    Measure.smul_apply,withDensity_apply _ hs]
lemma weighted_linear_comp_norm (B:Aut (d+1))(w:X (d+1)→ℝ≥0∞)
    {g:X (d+1)→ℂ}(hg:Measurable g){p:ℝ}(hp:0<p):
    eLpNorm (g∘B) (ENNReal.ofReal p) (volume.withDensity w)=
      ENNReal.ofReal ((detAbs B)⁻¹)^(1/p)*eLpNorm g (ENNReal.ofReal p)
      (volume.withDensity (fun y=>w (B⁻¹ y))):=by
  rw [←eLpNorm_map_measure hg.aestronglyMeasurable B.continuous.measurable.aemeasurable,weighted_map_aut]
  rw [eLpNorm_smul_measure_of_ne_zero_of_ne_top (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top]
  simp [ENNReal.toReal_ofReal hp.le]
lemma weighted_transformed_locally_finite (B:Aut (d+1))(w:X (d+1)→ℝ≥0∞)
    (hW:∀K:Set (X (d+1)),IsCompact K→(volume.withDensity w) K<⊤):
    ∀K:Set (X (d+1)),IsCompact K→(volume.withDensity (fun y=>w (B⁻¹ y))) K<⊤:=by
  intro K hK
  have h:=hW (B ⁻¹' K) (by
    have H:B ⁻¹' K=(B⁻¹:Aut (d+1)) '' K:=by
      ext x
      exact ⟨fun h=>⟨B x,h,by rw [←aut_mul_apply,inv_mul_cancel];rfl⟩,
        fun ⟨y,hy,he⟩=>by change B x∈K;rw [←he,←aut_mul_apply,mul_inv_cancel];exact hy⟩
    rw [H]
    exact hK.image B.symm.continuous)
  have hMap:=congrArg (fun μ:Measure (X (d+1))=>μ K) (weighted_map_aut B w)
  simp only [Measure.map_apply B.continuous.measurable hK.measurableSet,Measure.smul_apply,smul_eq_mul] at hMap
  have hPos:0<ENNReal.ofReal ((detAbs B)⁻¹):=ENNReal.ofReal_pos.mpr (inv_pos.mpr (detAbs_pos B))
  by_contra! H
  have Htop:(volume.withDensity (fun y=>w (B⁻¹ y))) K=⊤:=top_le_iff.mp H
  rw [hMap,Htop,ENNReal.mul_top hPos.ne'] at h
  exact (lt_irrefl _ h)
end
end R157
