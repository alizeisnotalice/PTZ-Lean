import R324.ActualPlanarAllRadiiJumpL2
import R324.ActualLlogLAnnularTailVariation
import R324.ActualShortErrorVariation
import R324.ActualCircularEnergyClass
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 2300000
def planarUnitVariationBudget (q:ℝ):ℝ≥0∞:=4*(ENNReal.ofReal ((variationScale q*longUnitJumpBudget)^2)+5*shortUnitBudget^2)
lemma planarUnitVariationBudget_ne_top (q:ℝ):planarUnitVariationBudget q≠⊤:=by
  unfold planarUnitVariationBudget
  apply ENNReal.mul_ne_top (by norm_num)
  apply ENNReal.add_ne_top.mpr
  exact ⟨ENNReal.ofReal_ne_top,ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top (by
    unfold shortUnitBudget
    exact ENNReal.mul_ne_top shortAtomConstant_ne_top (ENNReal.add_ne_top.mpr ⟨by norm_num,ENNReal.ofReal_ne_top⟩)))⟩
lemma planarUnitVariationBudget_pos (q:ℝ):0<planarUnitVariationBudget q:=by
  unfold planarUnitVariationBudget
  have h:=longUnitJumpBudget_pos
  have hv:=variationScale_pos q
  exact pos_iff_ne_zero.mpr (mul_ne_zero (by norm_num) (ne_of_gt ((ENNReal.ofReal_pos.mpr (show 0<(variationScale q*longUnitJumpBudget)^2 by positivity)).trans_le le_self_add)))

theorem actual_planar_unit_variation_all_radii_class_L2 {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0)(hMod:orliczModular circleProb K 1≤1)
    {N:ℕ}(r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i)(R:ℝ)(hR:∀i,r i≤R)
    {f:Plane→ℂ}(hf:FourierFunctionClass f){J q:ℝ}(hJ:0<J)(hq:2<q)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (J^2)):
    (∫⁻x,(finiteVariationPower (fun i:Time N=>euclideanPlaneAnnulus K f (r i) R x) q)^(2/q))≤
      planarUnitVariationBudget q*ENNReal.ofReal (J^2):=by
  have hFin:=hMod.trans_lt ENNReal.one_lt_top
  have hK:=orlicz_g_integrable hmK (by norm_num:0<(1:ℝ)) hFin
  obtain ⟨M,hM⟩:=hf.bounded
  let k:=fun i=>dyadicFloor (r i)
  have hk:Monotone k:=fun i j hij=>dyadicFloor_mono (hr0 i) (hr hij)
  let a:=k 0
  let b:=k (Fin.last N)+1
  let S:=Finset.Ico a b
  have hS:∀i,k i∈S:=fun i=>Finset.mem_Ico.mpr ⟨hk (Fin.zero_le _),lt_of_le_of_lt (hk (Fin.le_last _)) (by unfold b;omega)⟩
  let B:ℝ:=(2:ℝ)^b
  have hB:∀i,r i≤B:=by
    intro i
    have hb:dyadicFloor (r i)+1≤b:=show k i+1≤k (Fin.last N)+1 from add_le_add_right (hk (Fin.le_last i)) 1
    exact (dyadicFloor_bounds (hr0 i)).2.le.trans (zpow_le_zpow_right₀ (by norm_num) hb)
  let long:Plane→Time N→ℂ:=fun x i=>annularTail K S (k i) f x
  let short:Plane→Time N→ℂ:=fun x i=>radialShortError K f (r i) x
  let U:Plane→ℝ≥0∞:=fun x=>(finiteVariationPower (long x) q)^(2/q)
  let V:Plane→ℝ≥0∞:=fun x=>∑j∈S,spatialCircularEnergy K ((2:ℝ)^j) f x
  have hU:Measurable U:=(finiteVariationPower_measurable _ (fun i=>(hf.annularTail hmK hK S (k i)).continuous.measurable) _).pow_const _
  have hV:Measurable V:=S.measurable_sum (fun j _=>spatialCircularEnergy_measurable hmK hf.continuous.measurable _)
  have he:∀x i,euclideanPlaneAnnulus K f (r i) B x=long x i-short x i:=by
    intro x i
    unfold long short radialShortError S
    change euclideanPlaneAnnulus K f (r i) B x=annularTail K (Finset.Ico a b) (k i) f x-
      euclideanPlaneAnnulus K f ((2:ℝ)^(k i)) (r i) x
    rw [actual_annularTail_Ico_eq hmK hK hf.continuous.measurable hM x (Finset.mem_Ico.mp (hS i)).1 (Finset.mem_Ico.mp (hS i)).2.le]
    unfold B
    rw [←actual_radial_annulus_add hmK hK hf.continuous.measurable hM x (show 0<(2:ℝ)^(k i) by positivity) (dyadicFloor_bounds (hr0 i)).1 (hB i)]
    ring
  have hPt:∀x,(finiteVariationPower (fun i=>euclideanPlaneAnnulus K f (r i) R x) q)^(2/q)≤4*(U x+5*V x):=by
    intro x
    have hD:∀i j:Time N,i<j→‖euclideanPlaneAnnulus K f (r j) R x-euclideanPlaneAnnulus K f (r i) R x‖=
      ‖euclideanPlaneAnnulus K f (r j) B x-euclideanPlaneAnnulus K f (r i) B x‖:=by
      intro i j hij
      have h1:=actual_radial_annulus_add hmK hK hf.continuous.measurable hM x (hr0 i) (hr hij.le) (hR j)
      have h2:=actual_radial_annulus_add hmK hK hf.continuous.measurable hM x (hr0 i) (hr hij.le) (hB j)
      rw [←h1,←h2]
      congr 1
      ring
    rw [finiteVariationPower_congr_differences _ _ q hD]
    have h:=finiteVariationSquared_triangle_gate (fun i=>euclideanPlaneAnnulus K f (r i) B x) (long x) (short x) hq.le
      (fun i j=>by
        change ‖euclideanPlaneAnnulus K f (r j) B x-euclideanPlaneAnnulus K f (r i) B x‖≤_
        rw [he x i,he x j,show long x j-short x j-(long x i-short x i)=(long x j-long x i)-(short x j-short x i) by ring]
        exact norm_sub_le _ _)
    exact h.trans (mul_le_mul_left' (add_le_add_left (actual_shortError_variation_pointwise hmK hK hf.continuous.measurable hM r hr hr0 S hS x hq.le) _) _)
  refine (lintegral_mono hPt).trans ?_
  rw [lintegral_const_mul _ (hU.add (measurable_const.mul hV)),lintegral_add_left hU,lintegral_const_mul _ hV]
  have hLong:(∫⁻x,U x)≤ENNReal.ofReal ((variationScale q*longUnitJumpBudget*J)^2):=by
    refine (actual_LlogL_annularTail_variation_L2_monotone hmK hK hZero hFin S k hk hq hf hJ hInput).trans ?_
    apply ENNReal.ofReal_le_ofReal
    refine pow_le_pow_left₀ (mul_nonneg (variationScale_pos q).le (by unfold angularTotalJumpBudget;have hlog:=Real.log_pos (by norm_num:1<(2:ℝ));positivity)) ?_ 2
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (angularTotalJumpBudget_unit hMod hJ) (variationScale_pos q).le
  have hShort:(∫⁻x,V x)≤shortUnitBudget^2*ENNReal.ofReal (J^2):=
    (actual_LlogL_unit_short_energy_class hmK hZero hMod S hf).trans (mul_le_mul_left' hInput _)
  refine (mul_le_mul_left' (add_le_add hLong (mul_le_mul_left' hShort 5)) 4).trans_eq ?_
  have hE:ENNReal.ofReal ((variationScale q*longUnitJumpBudget*J)^2)=ENNReal.ofReal ((variationScale q*longUnitJumpBudget)^2)*ENNReal.ofReal (J^2):=by
    rw [←ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    ring
  rw [hE]
  unfold planarUnitVariationBudget
  ring
end
end R324
