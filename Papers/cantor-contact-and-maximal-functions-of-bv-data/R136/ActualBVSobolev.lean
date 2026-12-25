import R136.BVMollificationEnergy
import R136.ActualBoxBV
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1700000

def bvSobolevExponent (d:ℕ):ℝ:=Real.conjExponent (d:ℝ)

lemma bvSobolevExponent_pos {d:ℕ} (hd:2≤d):0<bvSobolevExponent d:=by
  have h:Real.HolderConjugate (d:ℝ) (bvSobolevExponent d):=
    .conjExponent (by exact_mod_cast (show 1<d by omega))
  exact h.symm.pos

lemma bvSobolevExponent_eq {d:ℕ} (hd:2≤d):bvSobolevExponent d=(d:ℝ)/(d-1):=by
  exact (Real.HolderConjugate.conjExponent (show 1<(d:ℝ) by exact_mod_cast (show 1<d by omega))).conjugate_eq

def bvSobolevConstant (d:ℕ):ℝ≥0∞:=
  max 1 (lintegralPowLePowLIntegralFDerivConst (volume:Measure (BVSpace d)) (bvSobolevExponent d))

lemma bvSobolevConstant_pos (d:ℕ):0<bvSobolevConstant d:=
  zero_lt_one.trans_le (le_max_left _ _)
lemma bvSobolevConstant_finite (d:ℕ):bvSobolevConstant d≠⊤:=by
  unfold bvSobolevConstant
  exact max_ne_top ENNReal.one_ne_top ENNReal.coe_ne_top

/-- Actual BV Sobolev inequality for a compactly supported locally
integrable datum with a genuine finite polar gradient. It follows by
kernel-verified smooth Gagliardo-Nirenberg, BV mollification, and Fatou. -/
theorem actualBV_compact_sobolev {d:ℕ} (hd:2≤d)
    {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume) (hK:HasCompactSupport u)
    (G:PolarGradient univ u):
    (∫⁻ x,ENNReal.ofReal |u x| ^ bvSobolevExponent d)≤
      bvSobolevConstant d*(G.mass univ)^bvSobolevExponent d:=by
  let p:=bvSobolevExponent d
  have hp:0<p:=bvSobolevExponent_pos hd
  have hpC:Real.HolderConjugate (Module.finrank ℝ (BVSpace d)) p:=by
    rw [finrank_euclideanSpace_fin]
    exact .conjExponent (by exact_mod_cast (show 1<d by omega))
  let F:=fun j x=>ENNReal.ofReal |mollification u j x| ^ p
  have hSmooth(j:ℕ):ContDiff ℝ 1 (mollification u j):=
    (shrinkingBump d j).hasCompactSupport_normed.contDiff_convolution_right (lsmul ℝ ℝ) hu (shrinkingBump d j).contDiff_normed
  have hCompact(j:ℕ):HasCompactSupport (mollification u j):=
    hK.convolution (lsmul ℝ ℝ) (shrinkingBump d j).hasCompactSupport_normed
  have hMeas(j:ℕ):Measurable (F j):=(hSmooth j).continuous.abs.measurable.ennreal_ofReal.pow_const p
  have hLimit:∀ᵐ x ∂volume,liminf (fun j=>F j x) atTop=ENNReal.ofReal |u x| ^ p:=by
    filter_upwards [mollification_ae_tends hu] with x hx
    have H:=((ENNReal.continuous_rpow_const (y:=p)).continuousAt.tendsto.comp
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx.abs))
    exact H.liminf_eq
  have hUpper(j:ℕ):(∫⁻ x,F j x)≤bvSobolevConstant d*(G.mass univ)^p:=by
    have H:=lintegral_pow_le_pow_lintegral_fderiv (volume:Measure (BVSpace d)) (hSmooth j) (hCompact j) hpC
    simp only [←ofReal_norm_eq_enorm,Real.norm_eq_abs] at H
    refine H.trans ?_
    apply mul_le_mul (le_max_right _ _) (ENNReal.rpow_le_rpow (mollification_total_energy hu G j) hp.le) (zero_le _) (zero_le _)
  calc
    _ = ∫⁻ x,liminf (fun j=>F j x) atTop:=lintegral_congr_ae (hLimit.mono fun _ h=>h.symm)
    _ ≤ liminf (fun j=>∫⁻ x,F j x) atTop:=lintegral_liminf_le hMeas
    _≤_:=liminf_le_of_le (h:=fun b hb=>by obtain ⟨j,hj⟩:=hb.exists;exact hj.trans (hUpper j))

/-- The global compact-set isoperimetric estimate for actual indicator BV. -/
theorem actual_compact_isoperimetric {d:ℕ} (hd:2≤d) {E:Set (BVSpace d)}
    (hE:MeasurableSet E) (hK:HasCompactSupport (setIndicator E))
    (G:PolarGradient univ (setIndicator E)):
    (volume E)^(1/bvSobolevExponent d)≤
      (bvSobolevConstant d)^(1/bvSobolevExponent d)*G.mass univ:=by
  have H:=actualBV_compact_sobolev hd (setIndicator_localIntegrable hE) hK G
  let p:=bvSobolevExponent d
  have hp:0<p:=bvSobolevExponent_pos hd
  have hEq:(fun x=>ENNReal.ofReal |setIndicator E x| ^ p)=E.indicator (fun _=>(1:ℝ≥0∞)):=by
    funext x
    unfold setIndicator
    by_cases hx:x∈E <;> simp [hx,ENNReal.zero_rpow_of_pos hp]
  change (∫⁻ x,ENNReal.ofReal |setIndicator E x| ^ p)≤bvSobolevConstant d*(G.mass univ)^p at H
  rw [hEq,lintegral_indicator hE,setLIntegral_one] at H
  have HH:=ENNReal.rpow_le_rpow H (show 0≤1/p by positivity)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity:0≤1/p),←ENNReal.rpow_mul,
    show p*(1/p)=1 by field_simp [hp.ne'],ENNReal.rpow_one] at HH
  exact HH

end
end R136
