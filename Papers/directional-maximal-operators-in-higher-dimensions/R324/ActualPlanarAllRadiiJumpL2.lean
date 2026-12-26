import R324.ActualPhysicalShellError
import R324.ActualAnnularMonotoneJump
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 2300000

def longUnitJumpBudget:ℝ:=42000*(8*(2+annularGeom.toReal)+(14+annularGeom.toReal)*(2*(1+(Real.log 2)⁻¹)+64))
lemma longUnitJumpBudget_pos:0<longUnitJumpBudget:=by
  unfold longUnitJumpBudget
  have h:=Real.log_pos (by norm_num:1<(2:ℝ))
  positivity
lemma angularTotalJumpBudget_unit {K:Circle→ℂ}(hMod:orliczModular circleProb K 1≤1){J:ℝ}(hJ:0<J):
    angularTotalJumpBudget K J≤longUnitJumpBudget*J:=by
  have hM: (orliczModular circleProb K 1).toReal≤1:=by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hMod
  unfold angularTotalJumpBudget longUnitJumpBudget
  have hlog:=Real.log_pos (by norm_num:1<(2:ℝ))
  have h:=mul_le_mul_of_nonneg_left hM (show 0≤2*(1+(Real.log 2)⁻¹) by positivity)
  calc
    _≤42000*J*(8*(2+annularGeom.toReal)+(14+annularGeom.toReal)*(2*(1+(Real.log 2)⁻¹)+64)):=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_right (h.trans_eq (mul_one _)) _) (by positivity)) _
    _=_:=by ring

def planarUnitJumpBudget:ℝ≥0∞:=4*(ENNReal.ofReal (48*longUnitJumpBudget^2)+5*shortUnitBudget^2)
lemma planarUnitJumpBudget_finite:planarUnitJumpBudget≠⊤:=by
  unfold planarUnitJumpBudget
  apply ENNReal.mul_ne_top (by norm_num)
  apply ENNReal.add_ne_top.mpr
  exact ⟨ENNReal.ofReal_ne_top,ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top (by
    unfold shortUnitBudget
    exact ENNReal.mul_ne_top shortAtomConstant_ne_top (ENNReal.add_ne_top.mpr ⟨by norm_num,ENNReal.ofReal_ne_top⟩)))⟩

/-- Genuine all finite positive radial samples, arbitrary monotone
(not just dyadic), actual mean-zero unit LlogL kernel, Schwartz data.
Long heat-offset argument and short radial square budget are combined
with the exact same physical outer truncation radius. -/
theorem actual_planar_unit_jump_all_radii_L2 {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0)(hMod:orliczModular circleProb K 1≤1)
    {N:ℕ}(r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i)(R:ℝ)(hR:∀i,r i≤R)
    (f:SchwartzMap Plane ℂ){J lam:ℝ}(hJ:0<J)(hlam:0<lam)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (J^2)):
    ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (fun i:Time N=>euclideanPlaneAnnulus K f (r i) R x) lam:ℝ≥0∞))≤
      planarUnitJumpBudget*ENNReal.ofReal (J^2):=by
  have hFin:=hMod.trans_lt ENNReal.one_lt_top
  have hK:=orlicz_g_integrable hmK (by norm_num:0<(1:ℝ)) hFin
  have hf:=fourierFunction_schwartz f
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
  let U:Plane→ℝ≥0∞:=fun x=>(finiteJumpCount (long x) (lam/2):ℝ≥0∞)
  let V:Plane→ℝ≥0∞:=fun x=>∑j∈S,spatialCircularEnergy K ((2:ℝ)^j) f x
  have hU:Measurable U:=jumpCount_ennreal_measurable _ (fun i=>(hf.annularTail hmK hK S (k i)).continuous.measurable) _
  have hV:Measurable V:=S.measurable_sum (fun j _=>spatialCircularEnergy_measurable hmK f.continuous.measurable _)
  have he:∀x i,euclideanPlaneAnnulus K f (r i) B x=long x i-short x i:=by
    intro x i
    unfold long short radialShortError S
    change euclideanPlaneAnnulus K f (r i) B x=annularTail K (Finset.Ico a b) (k i) f x-
      euclideanPlaneAnnulus K f ((2:ℝ)^(k i)) (r i) x
    rw [actual_annularTail_Ico_eq hmK hK f.continuous.measurable hM x (Finset.mem_Ico.mp (hS i)).1 (Finset.mem_Ico.mp (hS i)).2.le]
    unfold B
    rw [←actual_radial_annulus_add hmK hK f.continuous.measurable hM x (show 0<(2:ℝ)^(k i) by positivity) (dyadicFloor_bounds (hr0 i)).1 (hB i)]
    ring
  have hNeg:∀x,finiteJumpCount (fun i=>-short x i) (lam/2)=finiteJumpCount (short x) (lam/2):=by
    intro x
    unfold finiteJumpCount
    congr 1
    apply Finset.filter_congr
    intro T hT
    unfold FiniteJumpFamily
    simp_rw [show ∀a b:ℂ,-a- -b=-(a-b) by intro a b;ring,norm_neg]
  let c:=ENNReal.ofReal ((lam/2)^2)
  have hPt:∀x,c*(finiteJumpCount (fun i=>euclideanPlaneAnnulus K f (r i) R x) lam:ℝ≥0∞)≤c*U x+5*V x:=by
    intro x
    rw [actual_radial_tail_jump_invariance hmK hK f.continuous.measurable hM x r hr hr0 R B hR hB lam]
    simp_rw [he]
    have h:=finiteJumpCount_add (long x) (fun i=>-short x i) (lam/2) (lam/2)
    rw [show lam/2+lam/2=lam by ring,hNeg x] at h
    have h':(finiteJumpCount (fun i=>long x i-short x i) lam:ℝ≥0∞)≤
      U x+(finiteJumpCount (short x) (lam/2):ℝ≥0∞):=by
      change (finiteJumpCount (fun i=>long x i-short x i) lam:ℝ≥0∞)≤
        (finiteJumpCount (long x) (lam/2):ℝ≥0∞)+(finiteJumpCount (short x) (lam/2):ℝ≥0∞)
      exact_mod_cast (by simpa only [sub_eq_add_neg] using h)
    refine (mul_le_mul_left' h' c).trans ?_
    rw [mul_add]
    exact add_le_add_left (actual_shortError_jump_pointwise hmK hK f.continuous.measurable hM r hr hr0 S hS x (show 0<lam/2 by positivity)) _
  have hMe:Measurable (fun x:Plane=>(finiteJumpCount (fun i=>euclideanPlaneAnnulus K f (r i) R x) lam:ℝ≥0∞)):=by
    apply jumpCount_ennreal_measurable
    intro i
    simp_rw [actual_euclideanPlaneAnnulus_eq hmK hK f.continuous.measurable hM (hr0 i) (hR i)]
    exact (planeAnnulus_measurable hmK (f.continuous.measurable.comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin 2=>ℝ)).symm.continuous.measurable) (r i) R).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin 2=>ℝ)).continuous.measurable
  have hJoin:c*(∫⁻x,(finiteJumpCount (fun i=>euclideanPlaneAnnulus K f (r i) R x) lam:ℝ≥0∞))≤
      c*(∫⁻x,U x)+5*(∫⁻x,V x):=by
    rw [←lintegral_const_mul _ hMe,←lintegral_const_mul _ hU,←lintegral_const_mul _ hV,
      ←lintegral_add_left (measurable_const.mul hU)]
    exact lintegral_mono hPt
  have hLong:c*(∫⁻x,U x)≤ENNReal.ofReal (48*(longUnitJumpBudget*J)^2):=
    (actual_LlogL_annularTail_jump_L2_monotone hmK hK hZero hFin S k hk hf hJ (by positivity) hInput).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold angularTotalJumpBudget;have hlog:=Real.log_pos (by norm_num:1<(2:ℝ));positivity)
        (angularTotalJumpBudget_unit hMod hJ) 2) (by norm_num)))
  have hShort:(∫⁻x,V x)≤shortUnitBudget^2*ENNReal.ofReal (J^2):=
    (actual_LlogL_unit_short_energy hmK hZero hMod S f).trans (mul_le_mul_left' hInput _)
  have hLambda:ENNReal.ofReal (lam^2)=4*c:=by
    unfold c
    rw [←ENNReal.ofReal_ofNat (n:=4),←ENNReal.ofReal_mul (by norm_num:0≤(4:ℝ))]
    congr 1
    ring
  rw [hLambda,mul_assoc]
  refine (mul_le_mul_left' hJoin 4).trans ((mul_le_mul_left' (add_le_add hLong (mul_le_mul_left' hShort 5)) 4).trans_eq ?_)
  have hE:ENNReal.ofReal (48*(longUnitJumpBudget*J)^2)=ENNReal.ofReal (48*longUnitJumpBudget^2)*ENNReal.ofReal (J^2):=by
    rw [←ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [hE]
  unfold planarUnitJumpBudget
  ring
end
end R324
