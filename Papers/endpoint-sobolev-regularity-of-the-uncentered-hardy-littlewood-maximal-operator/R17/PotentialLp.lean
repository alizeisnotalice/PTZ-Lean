import R17.PotentialCancellation
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

namespace R17
open MeasureTheory Set Real Filter Metric
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2200000

variable {Y:Type*} [MeasurableSpace Y] (μ:Measure Y)

def realMomentNorm (p:ℝ) (f:Y→ℝ):ℝ≥0∞ :=
    (∫⁻ y,ENNReal.ofReal (|f y|^p) ∂μ)^(1/p)

lemma realMomentNorm_eq {p:ℝ} (hp:0<p) (f:Y→ℝ):
    realMomentNorm μ p f=eLpNorm f (ENNReal.ofReal p) μ := by
  unfold realMomentNorm
  rw [eLpNorm_eq_lintegral_rpow_enorm (by simp [hp]) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le]
  simp_rw [←ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le,←Real.norm_eq_abs,ofReal_norm_eq_enorm]

theorem realMomentNorm_sum_le {J:Type*} [Fintype J] {f:J→Y→ℝ}
    (hf:∀j, AEStronglyMeasurable (f j) μ) {p:ℝ} (hp:1≤p):
    realMomentNorm μ p (fun y=>∑ j,f j y) ≤ ∑ j,realMomentNorm μ p (f j) := by
  have hp0:0<p:=(by norm_num:(0:ℝ)<1).trans_le hp
  simp_rw [realMomentNorm_eq μ hp0]
  have H := eLpNorm_sum_le (μ:=μ) (s:=Finset.univ)
    (p:=ENNReal.ofReal p) (fun j _=>hf j) (by exact_mod_cast (ENNReal.ofReal_le_ofReal hp))
  have he:(fun y=>∑ j,f j y)=(∑ j,f j):=by funext y;rw [Finset.sum_apply]
  rwa [he]

variable {d:ℕ} [Nonempty (Fin d)]

lemma realMomentNorm_pair_measurable {ψ β:X d→ℝ} (hψ:Measurable ψ) (hβm:Measurable β) (i:Fin d):
    Measurable (fun x=>∫ y,potentialCoord ψ i x y*β y ∂volume) := by
  exact (((potentialCoord_measurable hψ i).mul (hβm.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
    (ν:=volume)).measurable

theorem potentialCoord_pair_size_Lp {ψ β:X d→ℝ} (hψ:Measurable ψ)
    (hβm:Measurable β) (hβ:Integrable β volume) {B R:ℝ}
    (hB:0≤B) (hR:0<R) (hS:tsupport ψ⊆closedBall 0 R)
    (hbound:∀x,|ψ x|≤B) (hβS:Function.support β⊆closedBall 0 R)
    (hd:1≤d) (i:Fin d) :
    let p:=potentialExponent d
    realMomentNorm (volume.restrict (closedBall (0:X d) R)) p
      (fun x=>∫ y,potentialCoord ψ i x y*β y ∂volume)≤
      (potentialSizeMomentConstant d B R)^(1/p)*ENNReal.ofReal (∫ y,|β y| ∂volume) := by
  let p:=potentialExponent d
  have hp:0<p:=(by norm_num:(0:ℝ)<1).trans (potentialExponent_gt_one hd)
  unfold realMomentNorm
  have H:=ENNReal.rpow_le_rpow (potentialCoord_pair_size hψ hβm hβ hB hR hS hbound hβS hd i) (show 0≤1/p by positivity)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (show 0≤1/p by positivity),←ENNReal.rpow_mul,
    show p*(1/p)=1 by field_simp,ENNReal.rpow_one] at H
  exact H

theorem potentialCoord_pair_cancel_Lp {ψ β:X d→ℝ} {L:ℝ≥0} (hψ:LipschitzWith L ψ)
    (hβm:Measurable β) (hβ:Integrable β volume) (h0:∫ y,β y ∂volume=0)
    {B R T D:ℝ} (hB:0≤B) (hR:0<R) (hS:tsupport ψ⊆closedBall 0 R)
    (hb:∀x,|ψ x|≤B) {S:Set (X d)} (hSm:MeasurableSet S)
    (hβS:Function.support β⊆S) (hSb:S⊆closedBall 0 R)
    (hT:0≤T) (hβb:∀y,|β y|≤T) (hD:0≤D) (z₀:X d) (hdiam:∀y∈S,‖y-z₀‖≤D)
    (hd:1≤d) (i:Fin d) :
    let p:=potentialExponent d
    realMomentNorm (volume.restrict (closedBall (0:X d) R)) p
      (fun x=>∫ y,potentialCoord ψ i x y*β y ∂volume)≤
      (potentialMomentConstant d B (L:ℝ) R)^(1/p)*ENNReal.ofReal (Real.sqrt D)*
        ENNReal.ofReal (∫ y,|β y| ∂volume) := by
  let p:=potentialExponent d
  have hp:0<p:=(by norm_num:(0:ℝ)<1).trans (potentialExponent_gt_one hd)
  unfold realMomentNorm
  have H:=ENNReal.rpow_le_rpow (potentialCoord_pair_cancel hψ hβm hβ h0 hB hR hS hb hSm
    hβS hSb hT hβb hD z₀ hdiam hd i) (show 0≤1/p by positivity)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (show 0≤1/p by positivity),←ENNReal.rpow_mul,
    show p*(1/p)=1 by field_simp,ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (show 0≤1/p by positivity),
    ←ENNReal.ofReal_rpow_of_nonneg hD (by positivity:0≤p/2),
    ←ENNReal.rpow_mul,show p/2*(1/p)=1/2 by field_simp <;> ring,
    ENNReal.ofReal_rpow_of_nonneg hD (by norm_num),←Real.sqrt_eq_rpow] at H
  exact H

end
end R17
