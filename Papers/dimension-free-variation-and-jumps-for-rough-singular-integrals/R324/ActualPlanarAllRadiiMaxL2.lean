import R324.ActualLlogLAnnularTailMax
import R324.ActualPlanarRawJumpL2
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 2300000

def finiteAnnulusMaxSq (K:Circle→ℂ)(f:Plane→ℂ){N:ℕ}(r:Time N→ℝ)(x:Plane):ℝ≥0∞:=
  Finset.univ.sup (fun p:Interval N=>ENNReal.ofReal (‖euclideanPlaneAnnulus K f (r p.1) (r p.2) x‖^2))

def planarUnitMaxBudget:ℝ≥0∞:=8*(ENNReal.ofReal (longUnitJumpBudget^2)+shortUnitBudget^2)
lemma planarUnitMaxBudget_finite:planarUnitMaxBudget≠⊤:=by
  unfold planarUnitMaxBudget
  apply ENNReal.mul_ne_top (by norm_num)
  have hS:shortUnitBudget≠⊤:=by
    unfold shortUnitBudget
    exact ENNReal.mul_ne_top shortAtomConstant_ne_top (ENNReal.add_ne_top.mpr ⟨by norm_num,ENNReal.ofReal_ne_top⟩)
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.pow_ne_top hS⟩
lemma planarUnitMaxBudget_pos:0<planarUnitMaxBudget:=by
  unfold planarUnitMaxBudget
  have h:=longUnitJumpBudget_pos
  exact pos_iff_ne_zero.mpr (mul_ne_zero (by norm_num) (ne_of_gt ((ENNReal.ofReal_pos.mpr (show 0<longUnitJumpBudget^2 by positivity)).trans_le le_self_add)))

/-- Strong L² maximal of every finite set of actual physical truncation
pairs, both inner and outer endpoints varying. No weak-jump replacement. -/
theorem actual_planar_unit_max_all_pairs_class_L2 {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0)(hMod:orliczModular circleProb K 1≤1)
    {N:ℕ}(r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i)
    {f:Plane→ℂ}(hf:FourierFunctionClass f){J:ℝ}(hJ:0<J)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (J^2)):
    (∫⁻x,finiteAnnulusMaxSq K f r x)≤planarUnitMaxBudget*ENNReal.ofReal (J^2):=by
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
  let U:Plane→ℝ≥0∞:=fun x=>finiteMaxSq (long x)
  let V:Plane→ℝ≥0∞:=fun x=>∑j∈S,spatialCircularEnergy K ((2:ℝ)^j) f x
  have hU:Measurable U:=finiteMaxSq_measurable _ (fun i=>(hf.annularTail hmK hK S (k i)).continuous.measurable)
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
  have hSMax:∀x,finiteMaxSq (short x)≤V x:=by
    intro x
    apply finiteMaxSq_le
    intro i
    exact (radialShortError_one hmK hf.continuous.measurable (hr0 i) x).trans
      (Finset.single_le_sum (f:=fun j=>spatialCircularEnergy K ((2:ℝ)^j) f x) (fun _ _=>bot_le) (hS i))
  have hNeg:∀x,finiteMaxSq (fun i=>-short x i)=finiteMaxSq (short x):=fun x=>by simp only [finiteMaxSq,norm_neg]
  have hTail:∀x,finiteMaxSq (fun i=>euclideanPlaneAnnulus K f (r i) B x)≤2*(U x+V x):=by
    intro x
    simp_rw [he,sub_eq_add_neg]
    refine (finiteMaxSq_add (long x) (fun i=>-short x i)).trans ?_
    rw [hNeg x]
    exact mul_le_mul_left' (add_le_add_left (hSMax x) _) _
  have hPt:∀x,finiteAnnulusMaxSq K f r x≤8*(U x+V x):=by
    intro x
    unfold finiteAnnulusMaxSq
    apply Finset.sup_le
    intro p hp
    by_cases h:p.1≤p.2
    · have hEq:=actual_radial_annulus_add hmK hK hf.continuous.measurable hM x (hr0 p.1) (hr h) (hB p.2)
      rw [show euclideanPlaneAnnulus K f (r p.1) (r p.2) x=euclideanPlaneAnnulus K f (r p.1) B x-euclideanPlaneAnnulus K f (r p.2) B x by rw [←hEq];ring]
      let z:=fun i:Time N=>euclideanPlaneAnnulus K f (r i) B x
      have hh:‖z p.1-z p.2‖^2≤2*(‖z p.1‖^2+‖z p.2‖^2):=
        (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans (by nlinarith only [sq_nonneg (‖z p.1‖-‖z p.2‖)])
      refine (ENNReal.ofReal_le_ofReal hh).trans ?_
      rw [ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat,ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      refine (mul_le_mul_left' (add_le_add (finiteMaxSq_ge z p.1) (finiteMaxSq_ge z p.2)) 2).trans ?_
      exact (mul_le_mul_left' (add_le_add (hTail x) (hTail x)) 2).trans_eq (by ring)
    · have hRr:r p.2≤r p.1:=hr (le_of_not_ge h)
      have hEmpty:Set.Ioc (r p.1) (r p.2)=∅:=Set.Ioc_eq_empty (not_lt_of_ge hRr)
      simp [euclideanPlaneAnnulus,weightedRadialIntegral,hEmpty]
  refine (lintegral_mono hPt).trans ?_
  rw [lintegral_const_mul _ (hU.add hV),lintegral_add_left hU]
  have hLong:(∫⁻x,U x)≤ENNReal.ofReal ((longUnitJumpBudget*J)^2):=
    (actual_LlogL_annularTail_max_L2_monotone hmK hK hZero hFin S k hk hf hJ hInput).trans
      (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by unfold angularTotalJumpBudget;have hlog:=Real.log_pos (by norm_num:1<(2:ℝ));positivity)
        (angularTotalJumpBudget_unit hMod hJ) 2))
  have hShort:(∫⁻x,V x)≤shortUnitBudget^2*ENNReal.ofReal (J^2):=
    (actual_LlogL_unit_short_energy_class hmK hZero hMod S hf).trans (mul_le_mul_left' hInput _)
  refine (mul_le_mul_left' (add_le_add hLong hShort) 8).trans_eq ?_
  have hE:ENNReal.ofReal ((longUnitJumpBudget*J)^2)=ENNReal.ofReal (longUnitJumpBudget^2)*ENNReal.ofReal (J^2):=by
    rw [←ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    ring
  rw [hE]
  unfold planarUnitMaxBudget
  ring
end
end R324
