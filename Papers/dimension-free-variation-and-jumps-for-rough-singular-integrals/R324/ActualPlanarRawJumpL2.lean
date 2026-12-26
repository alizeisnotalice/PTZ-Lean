import R324.ActualPlanarBoundedJumpL2
import R324.ActualDimFreeJumpTransfer
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate BigOperators
noncomputable section
set_option maxHeartbeats 2400000

theorem actual_planar_unit_jump_raw_L2 {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0)(hMod:orliczModular circleProb K 1≤1)
    {N:ℕ}(r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i)(R:ℝ)(hR:∀i,r i≤R)
    {g:Vec 2→ℂ}(hmg:Measurable g){M:ℝ}(hM:∀x,‖g x‖≤M)
    {lam:ℝ}(hlam:0<lam):
    ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (fun i:Time N=>planeAnnulus K g (r i) R x) lam:ℝ≥0∞))≤
      planarUnitJumpBudget*(∫⁻x,ENNReal.ofReal (‖g x‖^2)):=by
  let e:Plane≃Vec 2:=WithLp.equiv 2 (Fin 2→ℝ)
  have hMP:MeasurePreserving e (volume:Measure Plane) (volume:Measure (Vec 2)):=PiLp.volume_preserving_equiv (Fin 2)
  let f:Plane→ℂ:=fun x=>g (e x)
  have hmf:Measurable f:=hmg.comp hMP.measurable
  have hfB:∀x,‖f x‖≤M:=fun x=>hM _
  have hK:=orlicz_g_integrable hmK (by norm_num:0<(1:ℝ)) (hMod.trans_lt ENNReal.one_lt_top)
  have he:∀i x,euclideanPlaneAnnulus K f (r i) R x=planeAnnulus K g (r i) R (e x):=by
    intro i x
    rw [actual_euclideanPlaneAnnulus_eq hmK hK hmf hfB (hr0 i) (hR i)]
    congr 1
  have h:=actual_planar_unit_jump_bounded_L2 hmK hZero hMod r hr hr0 R hR hmf hfB hlam
  simp_rw [he] at h
  let F:Vec 2→ℝ≥0∞:=fun x=>(finiteJumpCount (fun i=>planeAnnulus K g (r i) R x) lam:ℝ≥0∞)
  let G:Vec 2→ℝ≥0∞:=fun x=>ENNReal.ofReal (‖g x‖^2)
  have hF:Measurable F:=jumpCount_ennreal_measurable _ (fun i=>planeAnnulus_measurable hmK hmg (r i) R) _
  have hG:Measurable G:=hmg.norm.pow_const 2 |>.ennreal_ofReal
  change ENNReal.ofReal (lam^2)*(∫⁻x:Plane,F (e x))≤planarUnitJumpBudget*(∫⁻x:Plane,G (e x)) at h
  rw [←lintegral_map hF hMP.measurable,←lintegral_map hG hMP.measurable,hMP.map_eq] at h
  exact h

def planarJumpC2:ℝ:=Real.sqrt planarUnitJumpBudget.toReal
lemma planarUnitJumpBudget_pos:0<planarUnitJumpBudget:=by
  unfold planarUnitJumpBudget
  have h:=longUnitJumpBudget_pos
  exact pos_iff_ne_zero.mpr (mul_ne_zero (by norm_num) (ne_of_gt ((ENNReal.ofReal_pos.mpr (show 0<48*longUnitJumpBudget^2 by positivity)).trans_le le_self_add)))
lemma planarJumpC2_pos:0<planarJumpC2:=
  Real.sqrt_pos.mpr (ENNReal.toReal_pos planarUnitJumpBudget_pos.ne' planarUnitJumpBudget_finite)
lemma planarJumpC2_squared:ENNReal.ofReal (planarJumpC2^2)=planarUnitJumpBudget:=by
  unfold planarJumpC2
  rw [Real.sq_sqrt ENNReal.toReal_nonneg,ENNReal.ofReal_toReal planarUnitJumpBudget_finite]

lemma planeAnnulus_kernel_smul (K:Circle→ℂ)(g:Vec 2→ℂ)(c:ℝ)(u v:ℝ)(x:Vec 2):
    planeAnnulus (fun z=>c•K z) g u v x=c•planeAnnulus K g u v x:=by
  unfold planeAnnulus
  simp_rw [smul_mul_assoc,integral_smul]

/-- The exact literal all-bounded-measurable planar jump proposition
at p=2, every positive admissible Luxemburg scale, discharged rather
than used as a premise in the dimension-free transfer. -/
theorem actual_PlanarFiniteJumpAt_two:PlanarFiniteJumpAt 1 planarJumpC2:=by
  intro N r R hr hR K g hmK hmg hZero hB A u hA hu hMod
  obtain ⟨M,hM⟩:=hB
  let c:=A⁻¹
  have hc:0<c:=inv_pos.mpr hA
  let Q:Circle→ℂ:=fun z=>c•K z
  have hmQ:Measurable Q:=measurable_const.smul hmK
  have hQ0:∫z,Q z ∂circleProb=0:=by unfold Q;rw [integral_smul,hZero,smul_zero]
  have hQM:orliczModular circleProb Q 1≤1:=by
    unfold orliczModular at *
    simpa only [Q,c,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hA),div_one,div_eq_mul_inv,inv_one,mul_one,mul_comm] using hMod
  have h:=actual_planar_unit_jump_raw_L2 hmQ hQ0 hQM r hr (fun i=>(hR i).1) R (fun i=>(hR i).2.le) hmg hM
    (show 0<u*c by positivity)
  have he:∀x i,planeAnnulus Q g (r i) R x=c•planeAnnulus K g (r i) R x:=fun x i=>planeAnnulus_kernel_smul K g c _ _ _
  simp_rw [he,finiteJumpCount_smul _ hc,show u*c/c=u by field_simp] at h
  let U:ℝ≥0∞:=∫⁻x,(finiteJumpCount (fun i=>planeAnnulus K g (r i) R x) u:ℝ≥0∞)
  let F:ℝ≥0∞:=∫⁻x,ENNReal.ofReal (‖g x‖^2)
  change ENNReal.ofReal ((u*c)^2)*U≤planarUnitJumpBudget*F at h
  simp only [ENNReal.rpow_one,mul_one,Real.rpow_two]
  change U≤ENNReal.ofReal ((planarJumpC2*A/u)^2)*F
  have hp:0<ENNReal.ofReal ((u*c)^2):=ENNReal.ofReal_pos.mpr (by positivity)
  apply (ENNReal.mul_le_mul_left hp.ne' ENNReal.ofReal_ne_top).1
  rw [←mul_assoc,←ENNReal.ofReal_mul (sq_nonneg _)]
  have he' : (u*c)^2*(planarJumpC2*A/u)^2=planarJumpC2^2:=by unfold c;field_simp <;> ring
  rw [he',planarJumpC2_squared]
  exact h

/-- Unconditional dimension-free p=2 finite jump on actual O(d) frame
average, with explicit common constants; arbitrary bounded measurable
input and mean-zero LlogL angular kernel. -/
theorem actual_dim_free_finite_jump_L2 {n N:ℕ}
    (r:Time N→ℝ)(R:ℝ)(hr:Monotone r)(hR:∀i,0<r i∧r i<R)
    {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0){M:ℝ}(hM:∀x,‖f x‖≤M)
    {A L lam:ℝ}(hA:0<A)(hL:0<L)(hlam:0<lam)
    (hMod:orliczModular (sphereLaw n) Ω A≤1)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume)≤ENNReal.ofReal (L^2)):
    positiveMoment volume 1 (fun x=>(finiteJumpCount (fun i=>angularTruncation Ω f (r i) R x) (4*lam):ℝ≥0∞))≤
      ENNReal.ofReal ((4*planarJumpC2*A*L/lam)^2)*geometricJumpFactor 1 1:=by
  simpa only [min_self,mul_one,Real.rpow_two] using actual_dim_free_finite_jump_transfer (r:=1) (s:=1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) planarJumpC2_pos actual_PlanarFiniteJumpAt_two
    r R hr hR hmΩ hmf hZero hM hA hL hlam hMod (by simpa only [mul_one,Real.rpow_two] using hInput)
end
end R324
