import Directional.ActualBorsukUlam
import Directional.ActualDyadicLocalization
import Directional.ActualAxisEquivalence
import Directional.ActualTubeStrong
namespace Directional
open Set MeasureTheory Finset
open scoped ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 2500000

/-- Source structural proposition, now with actual Borsuk--Ulam. -/
theorem actual_finite_complexity {η:ℝ}(hη:0<η)(R:ℕ):
    ∀ d:ℕ,∃ C:ℕ,∀ S:Set (EVec d),adaptiveWeight η S≤(R:ℕ∞) → Complexity d C S:=
  actual_complexity_of_oddZero hη R (fun d k hk=>Borsuk.actual_oddSphereZero hk)

def dimensionLocalizationC (D:ℕ)(p:ℝ):ℝ:=2+∑ d∈Finset.range (D+1),max 1 (actualPRC d p)
lemma dimensionLocalizationC_ge_two (D:ℕ)(p:ℝ):2≤dimensionLocalizationC D p:=
  le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _=>zero_le_one.trans (le_max_left ..)))
lemma dimensionLocalizationC_ge (D:ℕ)(p:ℝ){d:ℕ}(hd:d≤D):actualPRC d p≤dimensionLocalizationC D p:=by
  have H:max 1 (actualPRC d p)≤∑ j∈Finset.range (D+1),max 1 (actualPRC j p):=
    Finset.single_le_sum (f:=fun j=>max 1 (actualPRC j p)) (fun j _=>zero_le_one.trans (le_max_left ..)) (Finset.mem_range.mpr (show d<D+1 by omega))
  unfold dimensionLocalizationC
  linarith [le_max_right (1:ℝ) (actualPRC d p)]
theorem dimensionLocalization_actual (D:ℕ){p:ℝ}(hp:1<p):
    ∀ d,2≤d→d≤D→FiniteLocalization d p (dimensionLocalizationC D p):=by
  intro d hd hD S hS C hC hz hs
  exact actual_strong_line_const_mono S (by linarith)
    (mul_nonneg (by linarith [actualPRC_ge_one (by omega:0<d) hp]) (by linarith))
    (mul_le_mul_of_nonneg_right (dimensionLocalizationC_ge D p hD) (by linarith))
    (actual_dyadic_localization (by omega:0<d) hp S hS C hC hz hs)

/-- Full genuine analytic theorem on a normalized direction family,
uniform over the dimension, exponent, tolerance and adaptive rank. -/
theorem actual_theorem_D_sphere {D:ℕ}(hD:2≤D){η p:ℝ}(hη:0<η)(hp:1<p)(R:ℕ):
    ∃ C>0, ∀ S:Set (EVec D),(∀u∈S,‖u‖=1)→adaptiveWeight η S≤(R:ℕ∞)→
      S.Countable ∧
      StrongEnergy (lineMax S) volume p C ∧ StrongEnergy (tubeMax volume S) volume p C ∧
      UniformStrongLine volume S p C ∧ UniformStrongTube volume S p C :=by
  obtain ⟨b,hb⟩:=actual_finite_complexity hη R D
  let K:=dimensionLocalizationC D p
  let L:=complexityStrongC p K b
  let T:=tubeStrongC D p L
  have hK:2≤K:=dimensionLocalizationC_ge_two D p
  have hL:1≤L:=complexityStrongC_ge_one hp (by linarith) b
  have hT:0≤T:=by unfold T tubeStrongC;positivity
  refine ⟨max L T,by exact lt_of_lt_of_le (by linarith:0<L) (le_max_left ..),?_⟩
  intro S hS hR
  have hRank:HasFiniteRank η S:=fun he=>by rw [he] at hR; exact (not_le_of_gt (ENat.coe_lt_top R)) hR
  have hc:=finiteRank_sphere_countable hη S hS hRank
  have hLine:StrongEnergy (lineMax S) volume p L:=actual_complexity_strong_of_localization hp hK
    (dimensionLocalization_actual D hp) le_rfl hc (hb S hR)
  letI:Nonempty (Fin D):=⟨⟨0,by omega⟩⟩
  have hTube:StrongEnergy (tubeMax volume S) volume p T:=actual_strong_tube_of_line S hp (by linarith) hLine
  let C:=max L T
  have hLineC:StrongEnergy (lineMax S) volume p C:=actual_strong_line_const_mono S (by linarith)
    (by linarith) (le_max_left ..) hLine
  have hTubeC:StrongEnergy (tubeMax volume S) volume p C:=by
    intro f hf hE
    obtain ⟨hM,hBound⟩:=hTube f hf hE
    exact ⟨hM,hBound.trans (mul_le_mul_right' (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow hT (le_max_right ..) (by linarith))) _)⟩
  refine ⟨hc,hLineC,hTubeC,?_ ,?_⟩
  · intro W hW
    exact actual_strong_line_subset hW W.finite_toSet.countable (by linarith) hLineC
  · intro W hW
    intro f hf hE
    obtain ⟨hM,hB⟩:=hTubeC f hf hE
    exact ⟨(actual_tubeMax_measurable volume (↑W:Set (EVec D)) f).aemeasurable,
      (lintegral_mono (fun x=>ENNReal.rpow_le_rpow (tubeMax_mono volume hW f x) (by linarith))).trans hB⟩

/-- Source D for arbitrary nonzero representatives, including an
uncountable collection of multiples of the same axes. Countability
means the actual normalized axis family, not its arbitrary speeds. -/
theorem actual_theorem_D {D:ℕ}(hD:2≤D){η p:ℝ}(hη:0<η)(hη1:η<1/2)(hp:1<p)(R:ℕ):
    ∃ C>0, ∀ S:Set (EVec D),(∀u∈S,u≠0)→adaptiveWeight η S≤(R:ℕ∞)→
      (unitAxes S).Countable ∧
      StrongEnergy (lineMax S) volume p C ∧ StrongEnergy (tubeMax volume S) volume p C ∧
      UniformStrongLine volume S p C ∧ UniformStrongTube volume S p C:=by
  obtain ⟨C,hC,h⟩:=actual_theorem_D_sphere hD hη hp R
  refine ⟨C,hC,?_⟩
  intro S hS hR
  have hc:=axisCover_unitAxes hS
  obtain ⟨hCount,hLine,hTube,_,_⟩:=h (unitAxes S) (unitAxes_norm hS) (axisCover_rank_le hc.2 hR)
  rw [←axisCover_line_eq hc.1 hc.2] at hLine
  rw [←axisCover_tube_eq volume hc.1 hc.2] at hTube
  refine ⟨hCount,hLine,hTube,fun W hW=>actual_strong_line_subset hW W.finite_toSet.countable (by linarith) hLine,?_⟩
  intro W hW f hf hE
  exact ⟨(actual_tubeMax_measurable volume _ f).aemeasurable,
    (lintegral_mono (fun x=>ENNReal.rpow_le_rpow (tubeMax_mono volume hW f x) (by linarith))).trans (hTube f hf hE).2⟩

/-- Both p-norm estimates in D sum, with the same constant for every
finite subfamily and full family as the preceding exact energy statement. -/
def actualLpNorm {D:ℕ}(p:ℝ)(f:EVec D→ℝ≥0∞):ℝ≥0∞:=(∫⁻ x,f x^p)^(1/p)
lemma strongEnergy_norm {D:ℕ}(T:(EVec D→ℝ≥0∞)→EVec D→ℝ≥0∞)
    {p C:ℝ}(hp:0<p)(hC:0≤C)(h:StrongEnergy T volume p C)
    (f:EVec D→ℝ≥0∞)(hf:AEMeasurable f volume)(hfin:(∫⁻ x,f x^p)≠⊤):
    actualLpNorm p (T f)≤ENNReal.ofReal C*actualLpNorm p f:=by
  unfold actualLpNorm
  have H:=ENNReal.rpow_le_rpow (h f hf hfin).2 (by positivity:0≤1/p)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),←ENNReal.ofReal_rpow_of_nonneg hC hp.le,
    ←ENNReal.rpow_mul,show p*(1/p)=1 by field_simp,ENNReal.rpow_one] at H
  exact H

theorem actual_theorem_D_sum {D:ℕ}(hD:2≤D){η p:ℝ}(hη:0<η)(hη1:η<1/2)(hp:1<p)(R:ℕ):
    ∃ C>0,∀ S:Set (EVec D),(∀ u∈S,u≠0)→adaptiveWeight η S≤(R:ℕ∞)→
      (unitAxes S).Countable ∧ ∀ (f:EVec D→ℝ≥0∞),AEMeasurable f volume→(∫⁻ x,f x^p)≠⊤→
      actualLpNorm p (lineMax S f)+actualLpNorm p (tubeMax volume S f)≤ENNReal.ofReal C*actualLpNorm p f:=by
  obtain ⟨C,hC,h⟩:=actual_theorem_D hD hη hη1 hp R
  refine ⟨2*C,by positivity,?_⟩
  intro S hS hR
  obtain ⟨hCc,hL,hT,_,_⟩:=h S hS hR
  refine ⟨hCc,?_⟩
  intro f hf hfin
  calc
    _≤ENNReal.ofReal C*actualLpNorm p f+ENNReal.ofReal C*actualLpNorm p f:=
      add_le_add (strongEnergy_norm _ (by linarith) hC.le hL f hf hfin)
        (strongEnergy_norm _ (by linarith) hC.le hT f hf hfin)
    _=ENNReal.ofReal (2*C)*actualLpNorm p f:=by rw [←add_mul,←ENNReal.ofReal_add hC.le hC.le];ring_nf
end
end Directional
