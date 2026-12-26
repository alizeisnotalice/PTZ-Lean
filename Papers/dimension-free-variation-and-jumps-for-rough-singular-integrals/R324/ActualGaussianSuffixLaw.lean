import R324.ActualGaussianPathJump
namespace R324
open MeasureTheory ProbabilityTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {n:ℕ}

def suffixShift (z:Fin (n+1)→Plane)(k:ℕ):Plane:=∑i:Fin (n+1),if k ≤ i.val then z i else 0
lemma suffixShift_measurable (k:ℕ):Measurable (fun z:Fin (n+1)→Plane=>suffixShift z k):=
  Finset.univ.measurable_sum (fun i _=>by by_cases hi:k ≤ i.val <;> simp [hi,measurable_pi_apply,measurable_const])
lemma prefix_add_suffix (z:Fin (n+1)→Plane)(k:ℕ):prefixShift z k+suffixShift z k=∑i:Fin (n+1),z i:=by
  unfold prefixShift suffixShift
  rw [←Finset.sum_filter]
  have he:Finset.univ.filter (fun i:Fin (n+1)=>k ≤ i.val)=Finset.univ.filter (fun i:Fin (n+1)=>¬i.val < k):=by
    ext i
    simp
  rw [he,Finset.sum_filter_add_sum_filter_not]
lemma prefixShift_full (z:Fin (n+1)→Plane):prefixShift z (n+1)=∑i:Fin (n+1),z i:=by
  unfold prefixShift
  rw [Finset.filter_eq_self.mpr (fun i _=>i.isLt)]
lemma suffixShift_full (z:Fin (n+1)→Plane):suffixShift z (n+1)=0:=by
  unfold suffixShift
  apply Finset.sum_eq_zero
  intro i hi
  rw [if_neg (not_le_of_gt i.isLt)]

lemma actual_suffix_variance (s:ℕ→ℝ≥0)(hs:Antitone s){k:ℕ}(hk:k ≤ n+1):
    (∑i:Fin (n+1),if k ≤ i.val then s i.val-s (i.val+1) else 0)=s k-s (n+1):=by
  apply NNReal.coe_injective
  simp only [NNReal.coe_sum,NNReal.coe_sub (hs (Nat.le_succ _)),NNReal.coe_sub (hs hk)]
  have he:∀i:Fin (n+1),((if k ≤ i.val then s i.val-s (i.val+1) else 0:ℝ≥0):ℝ)=
      if k ≤ i.val then (s i.val:ℝ)-(s (i.val+1):ℝ) else 0:=by
    intro i
    split_ifs <;> simp [NNReal.coe_sub (hs (Nat.le_succ _))]
  simp_rw [he]
  have hR:=Fin.sum_univ_eq_sum_range (n:=n+1) (fun i:ℕ=>if k ≤ i then (s i:ℝ)-(s (i+1):ℝ) else 0)
  rw [hR]
  have hSplit:(∑i∈Finset.range (n+1),if k ≤ i then (s i:ℝ)-(s (i+1):ℝ) else 0)=
      (∑i∈Finset.Ico k (n+1),((s i:ℝ)-(s (i+1):ℝ))):=by
    rw [←Finset.sum_filter]
    have hh:(Finset.range (n+1)).filter (fun i=>k ≤ i)=Finset.Ico k (n+1):=by ext i;simp [and_comm]
    rw [hh]
  rw [hSplit]
  have hNeg:∀i:ℕ,(s i:ℝ)-(s (i+1):ℝ)=-((s (i+1):ℝ)-(s i:ℝ)):=fun i=>by ring
  have he2:(∑i∈Finset.Ico k (n+1),((s i:ℝ)-(s (i+1):ℝ)))=-(∑i∈Finset.Ico k (n+1),((s (i+1):ℝ)-(s i:ℝ))):=by
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [he2]
  rw [Finset.sum_Ico_eq_sub _ hk,Finset.sum_range_sub (fun i:ℕ=>(s i:ℝ)) (n+1),Finset.sum_range_sub (fun i:ℕ=>(s i:ℝ)) k]
  ring

/-- Actual suffix of a finite independent Gaussian path has exactly
the correct remaining variance, by product characteristic functions. -/
theorem actual_gaussian_suffix_law (s:ℕ→ℝ≥0)(hs:Antitone s){k:ℕ}(hk:k ≤ n+1):
    Measure.map (fun z:Fin (n+1)→Plane=>suffixShift z k) (gaussianNoise n s)=planeGaussian (s k-s (n+1)):=by
  haveI:IsProbabilityMeasure (Measure.map (fun z:Fin (n+1)→Plane=>suffixShift z k) (gaussianNoise n s)):=
    isProbabilityMeasure_map (suffixShift_measurable k).aemeasurable
  apply Measure.ext_of_charFun
  funext ξ
  rw [charFun_apply,integral_map (suffixShift_measurable k).aemeasurable (by fun_prop),planeGaussian_charFun]
  have hE:∀z:Fin (n+1)→Plane,cexp (↑⟪suffixShift z k,ξ⟫*I)=
      ∏i:Fin (n+1),if k ≤ i.val then cexp (↑⟪z i,ξ⟫*I) else 1:=by
    intro z
    unfold suffixShift
    rw [sum_inner]
    push_cast
    rw [Finset.sum_mul,Complex.exp_sum]
    apply Finset.prod_congr rfl
    intro i hi
    split_ifs <;> simp
  simp_rw [hE]
  unfold gaussianNoise
  let g:Fin (n+1)→Plane→ℂ:=fun i x=>if k ≤ i.val then cexp (↑⟪x,ξ⟫*I) else 1
  change (∫x:Fin (n+1)→Plane,∏i,g i (x i) ∂Measure.pi (gaussianSteps s))=_
  rw [integral_fintype_prod_eq_prod (Fin (n+1)) g]
  unfold g
  have hE2:∀i:Fin (n+1),(∫x:Plane,(if k ≤ i.val then cexp (↑⟪x,ξ⟫*I) else 1) ∂gaussianSteps s i)=
      cexp ((-(if k ≤ i.val then s i.val-s (i.val+1) else 0:ℝ≥0):ℝ)*‖ξ‖^2/2):=by
    intro i
    by_cases hi:k ≤ i.val
    · simp_rw [if_pos hi]
      exact (planeGaussian_charFun (s i.val-s (i.val+1)) ξ).trans (by rw [Complex.ofReal_exp];push_cast;ring)
    · simp [hi]
  simp_rw [hE2,←Complex.exp_sum]
  rw [Complex.ofReal_exp]
  congr 1
  have hA:=actual_suffix_variance (n:=n) s hs hk
  have hSum:∑i:Fin (n+1),(((if k ≤ i.val then s i.val-s (i.val+1) else 0:ℝ≥0):ℝ):ℂ)=
      ((s k-s (n+1):ℝ≥0):ℂ):=by
    exact_mod_cast hA
  push_cast
  rw [←Finset.sum_div,←Finset.sum_mul,Finset.sum_neg_distrib,hSum]
end
end R324
