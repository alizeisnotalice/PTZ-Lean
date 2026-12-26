import R324.ActualLlogLLongLp
import R324.ActualLlogLShortMVJ
import R324.ActualPlanarBoundedJumpL2
import R324.ActualAnnularMonotoneJump
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3500000
variable {N M:ℕ}
lemma pathNorm_monotone_reindex (kind:Fin 3)(q lam:ℝ)(a:Time N→ℂ)(e:Time M→Time N)(he:Monotone e)
    (hq:2<q)(hlam:0<lam):
    pathNorm kind q lam (fun i=>a (e i))≤pathNorm kind q lam a:=by
  unfold pathNorm
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  unfold longGaugeSq
  split_ifs
  · exact finiteMaxSq_le _ (fun i=>finiteMaxSq_ge a (e i))
  · exact ENNReal.rpow_le_rpow (finiteVariationPower_monotone_reindex a e he (by linarith)) (by positivity)
  · exact mul_le_mul_left' (by exact_mod_cast finiteJumpCount_monotone_subsequence a e he hlam) _
lemma actual_longLlogL_monotone_bounded_Lp {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0)(hMod:orliczModular circleProb K 1≤1)
    (kind:Fin 3)(S:Finset ℤ)(l:Time N→ℤ)(hl:Monotone l){f:Plane→ℂ}(hf:BoundedData volume f)
    {p q lam:ℝ}(hp:1<p)(hq:2<q)(hlam:0<lam):
    (∫⁻x,(pathNorm kind q lam (fun i=>annularTail K S (l i) f x))^p)≤
      longLlogLNormMomentC kind p q*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  let M:ℕ:=(l (Fin.last N)-l 0).toNat
  have hM:(M:ℤ)=l (Fin.last N)-l 0:=Int.toNat_of_nonneg (sub_nonneg.mpr (hl (Fin.zero_le _)))
  let L:Time M→ℤ:=fun i=>l 0+(i.1:ℤ)
  have hL:StrictMono L:=by intro i j hij;change l 0+(i.1:ℤ)<l 0+(j.1:ℤ);exact add_lt_add_left (by exact_mod_cast hij) _
  have h1:∀i:Time N,0≤l i-l 0:=fun i=>sub_nonneg.mpr (hl (Fin.zero_le _))
  have h2:∀i:Time N,l i-l 0≤M:=fun i=>by rw [hM];exact sub_le_sub_right (hl (Fin.le_last _)) _
  let e:Time N→Time M:=fun i=>⟨(l i-l 0).toNat,by have h:=h2 i;omega⟩
  have he:Monotone e:=by intro i j hij;apply Fin.le_iff_val_le_val.mpr;exact Int.toNat_le_toNat (sub_le_sub_right (hl hij) _)
  have hEq:∀i,L (e i)=l i:=by
    intro i
    change l 0+((l i-l 0).toNat:ℤ)=l i
    rw [Int.toNat_of_nonneg (h1 i)];ring
  have h:=actual_longLlogL_bounded_Lp hmK hZero hMod kind S L hL hf hp hq hlam
  refine (lintegral_mono (fun x=>ENNReal.rpow_le_rpow ?_ (by linarith:0≤p))).trans h
  simp_rw [←hEq]
  exact pathNorm_monotone_reindex kind q lam (fun i=>annularTail K S (L i) f x) e he hq hlam
lemma pathNorm_neg (kind:Fin 3)(q lam:ℝ)(a:Time N→ℂ)(hq:2<q):
    pathNorm kind q lam (fun i=>-a i)=pathNorm kind q lam a:=by
  unfold pathNorm longGaugeSq
  split_ifs
  · simp [finiteMaxSq]
  · unfold finiteVariationPower
    simp_rw [show ∀x y:ℂ,-x- -y=-(x-y) by intro x y;ring,norm_neg]
  · rw [finiteJumpCount_neg_actual]
lemma pathNorm_split_power (kind:Fin 3)(q lam p:ℝ)(a b:Time N→ℂ)(hq:2<q)(hp:0<p):
    (pathNorm kind q lam (fun i=>a i-b i))^p≤
      4^(p/2)*2^(p/2)*((pathNorm kind q (lam/2) a)^p+(pathNorm kind q (lam/2) b)^p):=by
  have h:=longGaugeSq_split kind q lam a (fun i=>-b i) hq
  simp only [←sub_eq_add_neg] at h
  have hNeg:longGaugeSq kind q (lam/2) (fun i=>-b i)=longGaugeSq kind q (lam/2) b:=by
    unfold longGaugeSq
    split_ifs
    · simp [finiteMaxSq]
    · unfold finiteVariationPower
      simp_rw [show ∀x y:ℂ,-x- -y=-(x-y) by intro x y;ring,norm_neg]
    · rw [finiteJumpCount_neg_actual]
  rw [hNeg] at h
  unfold pathNorm
  simp_rw [←ENNReal.rpow_mul,show (1/2:ℝ)*p=p/2 by ring]
  have hh:=ENNReal.rpow_le_rpow h (by positivity:0≤p/2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)] at hh
  exact hh.trans ((mul_le_mul_left' (ennreal_rpow_add_coarse _ _ (by positivity:0≤p/2)) _).trans_eq (by ring))
def shortMomentC (p:ℝ):ℝ≥0∞:=(1+5^(p/2))*(shortLpUnitBudget p)^p
lemma shortMomentC_finite {p:ℝ}(hp:1<p):shortMomentC p≠⊤:=by
  unfold shortMomentC
  exact ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨by norm_num,ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num)⟩)
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) (shortLpUnitBudget_finite hp))
lemma actual_shortGauge_Lp {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0)(hMod:orliczModular circleProb K 1≤1)
    (kind:Fin 3)(r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i){f:Plane→ℂ}(hf:BoundedData volume f)
    {p q lam:ℝ}(hp:1<p)(hq:2<q)(hlam:0<lam):
    (∫⁻x,(pathNorm kind q lam (fun i=>radialShortError K f (r i) x))^p)≤
      shortMomentC p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  obtain ⟨hM,hV,hJ⟩:=actual_LlogL_unit_short_MVJ_all_p hmK hZero hMod hf.1 hf.2.2.choose_spec.2 hp hq.le hlam r hr hr0
  have hA:(shortLpUnitBudget p)^p≤shortMomentC p:=by unfold shortMomentC;exact le_mul_of_one_le_left' le_self_add
  have hB:5^(p/2)*(shortLpUnitBudget p)^p≤shortMomentC p:=by unfold shortMomentC;exact mul_le_mul_right' le_add_self _
  fin_cases kind
  · change (∫⁻x,(pathNorm 0 q lam (fun i=>radialShortError K f (r i) x))^p)≤_
    unfold pathNorm longGaugeSq
    simp only [if_pos rfl,←ENNReal.rpow_mul,show (1/2:ℝ)*p=p/2 by ring]
    exact hM.trans (mul_le_mul_right' hA _)
  · change (∫⁻x,(pathNorm 1 q lam (fun i=>radialShortError K f (r i) x))^p)≤_
    simp_rw [pathNorm_var _ _ _ hq]
    exact hV.trans (mul_le_mul_right' hB _)
  · change (∫⁻x,(pathNorm 2 q lam (fun i=>radialShortError K f (r i) x))^p)≤_
    simp_rw [pathNorm_pow_jump]
    exact hJ.trans (mul_le_mul_right' hB _)
end
end R324
