import R324.ActualRadiiGaugeGeometry
import R324.ActualContinuumMJV
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3500000
variable {N:ℕ}
def planarDyadicMomentC (kind:Fin 3)(p q:ℝ):ℝ≥0∞:=
  4^(p/2)*2^(p/2)*(longLlogLNormMomentC kind p q+shortMomentC p)
lemma planarDyadicMomentC_finite (kind:Fin 3){p q:ℝ}(hp:1<p)(hq:2<q):planarDyadicMomentC kind p q≠⊤:=by
  unfold planarDyadicMomentC
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num))
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num)))
    (ENNReal.add_ne_top.mpr ⟨longLlogLNormMomentC_finite kind hp hq,shortMomentC_finite hp⟩)
theorem actual_planar_unit_dyadic_outer_Lp {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0)(hMod:orliczModular circleProb K 1≤1)
    (kind:Fin 3)(r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i)
    {f:Plane→ℂ}(hf:BoundedData volume f){p q lam:ℝ}(hp:1<p)(hq:2<q)(hlam:0<lam):
    (∫⁻x,(pathNorm kind q lam (fun i=>euclideanPlaneAnnulus K f (r i) ((2:ℝ)^(dyadicFloor (r (Fin.last N))+1)) x))^p)≤
      planarDyadicMomentC kind p q*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  have hK:Integrable K circleProb:=orlicz_g_integrable hmK (by norm_num) (hMod.trans_lt ENNReal.one_lt_top)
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
  let L:=fun x i=>annularTail K S (k i) f x
  let F:=fun x i=>radialShortError K f (r i) x
  have hML:∀i,Measurable (fun x=>L x i):=fun i=>annularTail_measurable_actual hmK hK S (k i) hf.1
  have hMF:∀i,Measurable (fun x=>F x i):=fun i=>
    euclideanPlaneAnnulus_measurable hmK hK hf.1 hf.2.2.choose_spec.2 (by positivity)
  have he:∀x i,euclideanPlaneAnnulus K f (r i) B x=L x i-F x i:=by
    intro x i
    unfold L F radialShortError S
    change euclideanPlaneAnnulus K f (r i) B x=annularTail K (Finset.Ico a b) (k i) f x-
      euclideanPlaneAnnulus K f ((2:ℝ)^(k i)) (r i) x
    rw [actual_annularTail_Ico_eq hmK hK hf.1 hf.2.2.choose_spec.2 x (Finset.mem_Ico.mp (hS i)).1 (Finset.mem_Ico.mp (hS i)).2.le]
    unfold B
    rw [←actual_radial_annulus_add hmK hK hf.1 hf.2.2.choose_spec.2 x (show 0<(2:ℝ)^(k i) by positivity) (dyadicFloor_bounds (hr0 i)).1 (hB i)]
    ring
  change (∫⁻x,(pathNorm kind q lam (fun i=>euclideanPlaneAnnulus K f (r i) B x))^p)≤_
  simp_rw [he]
  refine (lintegral_mono (fun x=>pathNorm_split_power kind q lam p (L x) (F x) hq (by linarith))).trans ?_
  have hmL:Measurable (fun x=>(pathNorm kind q (lam/2) (L x))^p):=(pathNorm_measurable _ _ _ _ hML).pow_const _
  have hmF:Measurable (fun x=>(pathNorm kind q (lam/2) (F x))^p):=(pathNorm_measurable _ _ _ _ hMF).pow_const _
  rw [lintegral_const_mul _ (hmL.add hmF),lintegral_add_left hmL]
  exact (mul_le_mul_left' (add_le_add
    (actual_longLlogL_monotone_bounded_Lp hmK hZero hMod kind S k hk hf hp hq (by positivity:0<lam/2))
    (actual_shortGauge_Lp hmK hZero hMod kind r hr hr0 hf hp hq (by positivity:0<lam/2))) _).trans_eq (by unfold planarDyadicMomentC;ring)
lemma pathNorm_dropLast_sub (kind:Fin 3)(q lam:ℝ)(a:Time (N+1)→ℂ)(hq:2<q)(hlam:0<lam):
    pathNorm kind q lam (fun i:Time N=>a i.castSucc-a (Fin.last (N+1)))≤2*pathNorm kind q lam a:=by
  have he:Monotone (fun i:Time N=>i.castSucc):=fun _ _ hij=>Fin.castSucc_le_castSucc_iff.mpr hij
  fin_cases kind
  · change pathNorm 0 q lam (fun i:Time N=>a i.castSucc-a (Fin.last (N+1)))≤2*pathNorm 0 q lam a
    simp_rw [pathNorm_max]
    apply finiteMaxPower_le
    intro i
    rw [Real.rpow_one]
    refine (ENNReal.ofReal_le_ofReal (norm_sub_le _ _)).trans ?_
    rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    exact (add_le_add (by simpa [Real.rpow_one] using finiteMaxPower_ge a 1 i.castSucc)
      (by simpa [Real.rpow_one] using finiteMaxPower_ge a 1 (Fin.last (N+1)))).trans_eq (by ring)
  · change pathNorm 1 q lam (fun i:Time N=>a i.castSucc-a (Fin.last (N+1)))≤2*pathNorm 1 q lam a
    unfold pathNorm longGaugeSq
    simp only [if_neg (by decide:(1:Fin 3)≠0),if_pos rfl]
    rw [finiteVariationPower_congr_differences _ (fun i:Time N=>a i.castSucc) q (fun i j _=>by
      rw [show a j.castSucc-a (Fin.last (N+1))-(a i.castSucc-a (Fin.last (N+1)))=a j.castSucc-a i.castSucc by ring])]
    exact (ENNReal.rpow_le_rpow (ENNReal.rpow_le_rpow
      (finiteVariationPower_monotone_reindex a (fun i:Time N=>i.castSucc) he (by linarith:0<q))
      (by positivity)) (by norm_num:0≤(1/2:ℝ))).trans (le_mul_of_one_le_left' (by norm_num))
  · change pathNorm 2 q lam (fun i:Time N=>a i.castSucc-a (Fin.last (N+1)))≤2*pathNorm 2 q lam a
    simp_rw [pathNorm_jump]
    rw [finiteJumpCount_congr_differences _ (fun i:Time N=>a i.castSucc) lam (fun i j _=>by
      rw [show a j.castSucc-a (Fin.last (N+1))-(a i.castSucc-a (Fin.last (N+1)))=a j.castSucc-a i.castSucc by ring])]
    have hJ: (finiteJumpCount (fun i:Time N=>a i.castSucc) lam:ℝ≥0∞)≤(finiteJumpCount a lam:ℝ≥0∞):=by
      exact_mod_cast (finiteJumpCount_monotone_subsequence a (fun i:Time N=>i.castSucc) he hlam)
    exact (ENNReal.rpow_le_rpow (mul_le_mul_left' hJ _) (by norm_num:0≤(1/2:ℝ))).trans (le_mul_of_one_le_left' (by norm_num))
def planarAllRadiiMomentC (kind:Fin 3)(p q:ℝ):ℝ≥0∞:=2^p*planarDyadicMomentC kind p q
lemma planarAllRadiiMomentC_finite (kind:Fin 3){p q:ℝ}(hp:1<p)(hq:2<q):planarAllRadiiMomentC kind p q≠⊤:=
  ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num)) (planarDyadicMomentC_finite kind hp hq)
/-- Actual every positive real sample radius, a common arbitrary outer
radius R, bounded integrable planar data, unit mean-zero LlogL kernel. -/
theorem actual_planar_unit_all_radii_Lp {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0)(hMod:orliczModular circleProb K 1≤1)
    (kind:Fin 3)(r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i)(R:ℝ)(hR:∀i,r i≤R)
    {f:Plane→ℂ}(hf:BoundedData volume f){p q lam:ℝ}(hp:1<p)(hq:2<q)(hlam:0<lam):
    (∫⁻x,(pathNorm kind q lam (fun i=>euclideanPlaneAnnulus K f (r i) R x))^p)≤
      planarAllRadiiMomentC kind p q*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  have hK:Integrable K circleProb:=orlicz_g_integrable hmK (by norm_num) (hMod.trans_lt ENNReal.one_lt_top)
  let t:Time (N+1)→ℝ:=Fin.snoc r R
  have ht:Monotone t:=by
    intro i j hij
    revert hij
    refine Fin.lastCases ?_ (fun j=>?_) j
    · intro _
      refine Fin.lastCases ?_ (fun i=>?_) i
      · exact le_rfl
      · unfold t;rw [Fin.snoc_castSucc,Fin.snoc_last];exact hR i
    · intro hij
      revert hij
      refine Fin.lastCases ?_ (fun i=>?_) i
      · intro h;exact ((not_le_of_gt (Fin.castSucc_lt_last j)) h).elim
      · intro h;unfold t;rw [Fin.snoc_castSucc,Fin.snoc_castSucc];exact hr (Fin.castSucc_le_castSucc_iff.mp h)
  have ht0:∀i,0<t i:=by
    intro i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · unfold t;rw [Fin.snoc_last];exact (hr0 0).trans_le (hR 0)
    · unfold t;rw [Fin.snoc_castSucc];exact hr0 j
  let B:ℝ:=(2:ℝ)^(dyadicFloor (t (Fin.last (N+1)))+1)
  let a:=fun x i=>euclideanPlaneAnnulus K f (t i) B x
  have hB:R≤B:=by unfold B t;rw [Fin.snoc_last];exact (dyadicFloor_bounds ((hr0 0).trans_le (hR 0))).2.le
  have he:∀x i,euclideanPlaneAnnulus K f (r i) R x=a x i.castSucc-a x (Fin.last (N+1)):=by
    intro x i
    unfold a t
    rw [Fin.snoc_castSucc,Fin.snoc_last,←actual_radial_annulus_add hmK hK hf.1 hf.2.2.choose_spec.2 x (hr0 i) (hR i) hB]
    ring
  have hm:∀i,Measurable (fun x=>a x i):=fun i=>euclideanPlaneAnnulus_measurable hmK hK hf.1 hf.2.2.choose_spec.2 (ht0 i)
  have hmG:Measurable (fun x=>(pathNorm kind q lam (a x))^p):=(pathNorm_measurable _ _ _ _ $ hm).pow_const _
  simp_rw [he]
  refine (lintegral_mono (fun x=>ENNReal.rpow_le_rpow (pathNorm_dropLast_sub kind q lam (a x) hq hlam) (by linarith:0≤p))).trans ?_
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith:0≤p)]
  rw [lintegral_const_mul _ hmG]
  exact (mul_le_mul_left' (actual_planar_unit_dyadic_outer_Lp hmK hZero hMod kind t ht ht0 hf hp hq hlam) _).trans_eq
    (by unfold planarAllRadiiMomentC;ring)
end
end R324
