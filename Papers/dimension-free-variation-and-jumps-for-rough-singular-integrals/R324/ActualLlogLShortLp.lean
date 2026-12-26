import R324.ActualShortAngularLinearity
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3400000
def shortLpModularBudget (K:Circle→ℂ)(p:ℝ):ℝ≥0∞:=
  32*shortLinearNormC p*(3+ENNReal.ofReal (1+(Real.log 2)⁻¹)*orliczModular circleProb K 1)
def shortLpUnitBudget (p:ℝ):ℝ≥0∞:=
  32*shortLinearNormC p*(3+ENNReal.ofReal (1+(Real.log 2)⁻¹))
lemma shortLpUnitBudget_finite {p:ℝ}(hp:1<p):shortLpUnitBudget p≠⊤:=
  ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (shortLinearNormC_finite hp))
    (ENNReal.add_ne_top.mpr ⟨by norm_num,ENNReal.ofReal_ne_top⟩)
theorem actual_short_Lp_cutoff_modular {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (n:ℕ)(S:Finset ℤ){f:Plane→ℂ}(hmf:Measurable f){M p:ℝ}(hM:∀x,‖f x‖≤M)(hp:1<p):
    positiveMoment volume p (shortVectorRoot (angularAtom K (angularCutoff K n)) S (fun _=>f))≤
      shortLpModularBudget K p*(∫⁻x,ENNReal.ofReal (‖f x‖^p))^(1/p):=by
  let A:Option (Fin n)→Circle→ℂ:=angularPiece K
  let Q:=angularAtom K (angularCutoff K n)
  have hmA:∀i,Measurable (A i):=fun i=>angularPiece_measurable hmK i
  have hA:∀i,Integrable (A i) circleProb:=fun i=>angularPiece_integrable hmK hK i
  have he:Q=fun z=>∑i:Option (Fin n),A i z:=by
    funext z
    rw [Fintype.sum_option]
    change Q z=angularAtom K (angularLowBand K) z+∑m:Fin n,angularAtom K (angularDyadicBand K m.val) z
    rw [Fin.sum_univ_eq_sum_range (fun m:ℕ=>angularAtom K (angularDyadicBand K m) z)]
    exact angularAtom_cutoff_eq hmK hK n z
  let F:=fun i=>shortVectorRoot (A i) S (fun _=>f)
  have hPt:∀x,shortVectorRoot Q S (fun _=>f) x≤∑i:Option (Fin n),F i x:=by
    rw [he]
    exact fun x=>shortVectorRoot_kernel_sum_le Finset.univ A hmA hA S hmf hM x
  have hh:positiveMoment volume p (shortVectorRoot Q S (fun _=>f))≤∑i:Option (Fin n),positiveMoment volume p (F i):=
    (positiveMoment_mono volume (by linarith) hPt).trans (positiveMoment_finset_sum volume (by linarith) Finset.univ F
      (fun i=>shortVectorRoot_measurable (hmA i) S (fun _=>hmf)))
  refine hh.trans ?_
  rw [Fintype.sum_option]
  change positiveMoment volume p (shortVectorRoot (angularAtom K (angularLowBand K)) S (fun _=>f))+
    ∑i:Fin n,positiveMoment volume p (shortVectorRoot (angularAtom K (angularDyadicBand K i.val)) S (fun _=>f))≤_
  rw [Fin.sum_univ_eq_sum_range (fun m:ℕ=>positiveMoment volume p (shortVectorRoot (angularAtom K (angularDyadicBand K m)) S (fun _=>f)))]
  let C:=shortLinearNormC p
  let J:ℝ≥0∞:=(∫⁻x,ENNReal.ofReal (‖f x‖^p))^(1/p)
  have hL:=actual_lowBand_short_Lp hmK hK S hmf hM hp
  have hD:=Finset.sum_le_sum (s:=Finset.range n) (fun m _=>actual_dyadicBand_short_Lp hmK hK m S hmf hM hp)
  rw [←Finset.sum_mul,←Finset.mul_sum,Finset.sum_add_distrib] at hD
  have hGe:∑m∈Finset.range n,((2:ℝ≥0∞)⁻¹)^m≤2:=by
    refine (ENNReal.sum_le_tsum (Finset.range n)).trans_eq ?_
    rw [ENNReal.tsum_geometric]
    norm_num
  have hMod:=angularDyadic_modular_sum hmK hK (Finset.range n)
  refine (add_le_add hL (hD.trans (mul_le_mul_right' (mul_le_mul_left' (add_le_add hMod hGe) _) _))).trans ?_
  change 4*C*J+32*C*(ENNReal.ofReal (1+(Real.log 2)⁻¹)*orliczModular circleProb K 1+2)*J≤_
  calc
    _≤32*C*J+32*C*(ENNReal.ofReal (1+(Real.log 2)⁻¹)*orliczModular circleProb K 1+2)*J:=
      add_le_add_right (mul_le_mul_right' (mul_le_mul_right' (by norm_num) _) _) _
    _=_:=by unfold shortLpModularBudget C J;ring

theorem actual_short_Lp_LlogL {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0)(hMod:orliczModular circleProb K 1≤1)
    (S:Finset ℤ){f:Plane→ℂ}(hmf:Measurable f){M p:ℝ}(hM:∀x,‖f x‖≤M)(hp:1<p):
    (∫⁻x,(∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) f x)^2)^(p/2))≤
      (shortLpUnitBudget p)^p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  have hK:Integrable K circleProb:=orlicz_g_integrable hmK (by norm_num) (hMod.trans_lt ENNReal.one_lt_top)
  let Q:=fun n=>angularAtom K (angularCutoff K n)
  let F:=fun n x=>(shortVectorRoot (Q n) S (fun _=>f) x)^p
  have hmF:∀n,Measurable (F n):=fun n=>(shortVectorRoot_measurable (angularAtom_measurable hmK (angularCutoff_measurable hmK n)) _ (fun _=>hmf)).pow_const _
  have hB:shortLpModularBudget K p≤shortLpUnitBudget p:=by
    unfold shortLpModularBudget shortLpUnitBudget
    exact mul_le_mul_left' (add_le_add_left (mul_le_of_le_one_right' hMod) _) _
  have hPt:∀x,(∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) f x)^2)^(p/2)≤liminf (fun n=>F n x) atTop:=by
    intro x
    have h:=shortVectorRoot_cutoff_tendsto hmK hK hZero S hmf hM x
    have hP:=(ENNReal.continuous_rpow_const (y:=p)).continuousAt.tendsto.comp h
    change _≤liminf (fun n=>F n x) atTop
    have he:(shortVectorRoot K S (fun _=>f) x)^p=(∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) f x)^2)^(p/2):=by
      unfold shortVectorRoot
      rw [←ENNReal.rpow_mul,show (1/2:ℝ)*p=p/2 by ring]
    rw [←he]
    exact hP.liminf_eq.ge
  refine (lintegral_mono hPt).trans ((lintegral_liminf_le hmF).trans ?_)
  have hBd:∀n,(∫⁻x,F n x)≤(shortLpUnitBudget p)^p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
    intro n
    have hh:=(actual_short_Lp_cutoff_modular hmK hK n S hmf hM hp).trans (mul_le_mul_right' hB _)
    unfold positiveMoment at hh
    rw [if_pos hp.le] at hh
    have hP:=ENNReal.rpow_le_rpow hh (by linarith:0≤p)
    rw [←ENNReal.rpow_mul,show (1/p)*p=1 by field_simp [ne_of_gt (by linarith:0<p)],ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (by linarith:0≤p),←ENNReal.rpow_mul,
      show 1/p*p=1 by field_simp [ne_of_gt (by linarith:0<p)],ENNReal.rpow_one] at hP
    exact hP
  exact (liminf_le_liminf (Eventually.of_forall hBd)).trans_eq (liminf_const _)
end
end R324
