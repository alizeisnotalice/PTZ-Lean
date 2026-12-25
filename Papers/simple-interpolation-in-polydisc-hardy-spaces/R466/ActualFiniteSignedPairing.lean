import R466.ActualFiniteInterpolation
namespace R466
open MeasureTheory Set Metric Filter Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
universe u

def signedKernelIntegral {κ:Type u} [Fintype κ] {d:ℕ} (q:ℝ) (z:κ→Fin d→ℂ) (ε:SignFamily κ):ℝ:=
  ∫ ξ,‖signedSynthesis (fun i=>hardyNormalizedKernel (z i) ξ) ε‖^q ∂torusMeasure d

theorem signedKernelIntegral_nonneg {κ:Type u} [Fintype κ] {d:ℕ} (q:ℝ) (z:κ→Fin d→ℂ)
    (ε:SignFamily κ):0≤signedKernelIntegral q z ε:=
  integral_nonneg (fun _=>Real.rpow_nonneg (norm_nonneg _) _)

theorem signed_pairing_bound {κ:Type u} [Fintype κ] {d:ℕ} {p q:ℝ} [Fact (1≤p)]
    (hpq:p.HolderConjugate q) (z:κ→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1)
    (ε:SignFamily κ) (f:HardySpace d p) (hf:∀ i,f.val (z i)=(↑(signValue ε i):ℂ)):
    (∑ i,hardyWeight (z i))≤‖f‖*(signedKernelIntegral q z ε)^(1/q):=by
  obtain ⟨hp,hq,hPQ,hInv⟩:=holder_exponents hpq
  let A:ℝ:=∑ i,hardyWeight (z i)
  have hA:0≤A:=Finset.sum_nonneg (fun i _=>(hardyWeight_pos _ (hz i)).le)
  let a:κ→ℂ:=fun i=>(↑(signValue ε i):ℂ)*(↑(hardyWeight (z i)):ℂ)
  have hpair:∑ i,a i*f.val (z i)=(↑A:ℂ):=by
    unfold a A
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hf i,mul_right_comm,←Complex.ofReal_mul,←pow_two,signValue_sq,Complex.ofReal_one,one_mul]
  obtain ⟨t,ht,ht1,hzt⟩:=finite_nodes_radius z (fun i j=>hz i j)
  have H:∀ n:ℕ,A≤‖f‖*(∫ ξ,‖finiteCauchySynthesis (approachingRadius t n) z a ξ‖^q ∂torusMeasure d)^(1/q):=by
    intro n
    obtain ⟨hR,hR1,hRb⟩:=approachingRadius_bounds t ht ht1 n
    let R:HardyRadius:=⟨approachingRadius t n,hR,hR1⟩
    have hBound:=actual_finite_cauchy_holder hpq f R z
      (fun i j=>lt_of_le_of_lt (hzt i j) (by change t<approachingRadius t n;linarith)) a
    rwa [hpair,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hA] at hBound
  have Hlim:=((finiteCauchy_integral_tendsto q (by linarith) z a t ht ht1 hzt).rpow_const
    (p:=1/q) (Or.inr (by positivity))).const_mul ‖f‖
  have Hbound:A≤‖f‖*(∫ ξ,‖finiteCauchySynthesis 1 z a ξ‖^q ∂torusMeasure d)^(1/q):=
    ge_of_tendsto Hlim (Eventually.of_forall H)
  have he:∀ ξ,finiteCauchySynthesis 1 z a ξ=(starRingEnd ℂ) (signedSynthesis (fun i=>hardyNormalizedKernel (z i) ξ) ε):=by
    intro ξ
    rw [finiteCauchySynthesis,signedSynthesis,map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_mul,Complex.conj_ofReal,hardyNormalized_eq_weight_szego,map_mul,Complex.conj_ofReal,conj_szegoKernel]
    unfold a
    rw [mul_assoc]
  simpa only [he,Complex.norm_conj,signedKernelIntegral,A] using Hbound

theorem sum_hardyWeight_pos {κ:Type u} [Fintype κ] [Nonempty κ] {d:ℕ}
    (z:κ→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1):0<∑ i,hardyWeight (z i):=by
  exact Finset.sum_pos (fun i _=>hardyWeight_pos _ (hz i)) Finset.univ_nonempty

/-- Infimum over actual finite interpolants: no assumed cost attainment. -/
theorem signed_cost_pairing {κ:Type u} [Fintype κ] [Nonempty κ] {d:ℕ} (hd:0<d)
    {p q:ℝ} [Fact (1≤p)] (hpq:p.HolderConjugate q) (z:κ→Fin d→ℂ)
    (hz:∀ i,z i∈polydisc d 1) (hinj:Function.Injective z) (ε:SignFamily κ):
    0<signedCost (p:=p) z ε ∧
      (∑ i,hardyWeight (z i))≤signedCost (p:=p) z ε*(signedKernelIntegral q z ε)^(1/q):=by
  let A:ℝ:=∑ i,hardyWeight (z i)
  let G:ℝ:=(signedKernelIntegral q z ε)^(1/q)
  have hA:0<A:=sum_hardyWeight_pos z hz
  have hG0:0≤G:=Real.rpow_nonneg (signedKernelIntegral_nonneg q z ε) _
  have hG:0<G:=by
    by_contra! h
    have he:G=0:=le_antisymm h hG0
    obtain ⟨f,hf⟩:=finite_hardy_interpolation hd (p:=p) z hz hinj (fun i=>(↑(signValue ε i):ℂ))
    have H:A≤‖f‖*G:=signed_pairing_bound hpq z hz ε f hf
    rw [he,mul_zero] at H
    linarith
  have H:A/G≤signedCost (p:=p) z ε:=by
    apply le_csInf (signedCostSet_nonempty hd z hz hinj ε)
    rintro r ⟨f,hf,rfl⟩
    exact (div_le_iff₀ hG).mpr (signed_pairing_bound hpq z hz ε f hf)
  exact ⟨(div_pos hA hG).trans_le H,(div_le_iff₀ hG).mp H⟩

theorem signed_cost_lower_of_bound {κ:Type u} [Fintype κ] [Nonempty κ] {d:ℕ} (hd:0<d)
    {p q:ℝ} [Fact (1≤p)] (hpq:p.HolderConjugate q) (z:κ→Fin d→ℂ)
    (hz:∀ i,z i∈polydisc d 1) (hinj:Function.Injective z) (ε:SignFamily κ)
    (C:ℝ) (hC:0<C)
    (hCost:signedCost (p:=p) z ε≤C*(∑ i,hardyWeight (z i))^(1/p)):
    C^(-q)*(∑ i,hardyWeight (z i))≤signedKernelIntegral q z ε:=by
  obtain ⟨hp,hq,hPQ,hInv⟩:=holder_exponents hpq
  let A:ℝ:=∑ i,hardyWeight (z i)
  let G:ℝ:=(signedKernelIntegral q z ε)^(1/q)
  have hA:0<A:=sum_hardyWeight_pos z hz
  have hG:0≤G:=Real.rpow_nonneg (signedKernelIntegral_nonneg q z ε) _
  have H:A≤C*A^(1/p)*G:=(signed_cost_pairing hd hpq z hz hinj ε).2.trans
    (mul_le_mul_of_nonneg_right hCost hG)
  have he:A^(1/p)*A^(1/q)=A:=by rw [←Real.rpow_add hA,hInv,Real.rpow_one]
  have K:A^(1/q)≤C*G:=le_of_mul_le_mul_left (by rw [he,←mul_assoc,mul_comm _ C];exact H)
    (Real.rpow_pos_of_pos hA _)
  have K':C⁻¹*A^(1/q)≤G:=by
    rw [←div_eq_inv_mul]
    exact (div_le_iff₀ hC).mpr (by rw [mul_comm];exact K)
  have hq0:0<q:=by linarith
  have K'' := Real.rpow_le_rpow (mul_nonneg (inv_nonneg.mpr hC.le) (Real.rpow_nonneg hA.le _)) K' hq0.le
  unfold G at K''
  rw [Real.mul_rpow (inv_nonneg.mpr hC.le) (Real.rpow_nonneg hA.le _),Real.inv_rpow hC.le,
    ←Real.rpow_neg hC.le,←Real.rpow_mul hA.le,one_div_mul_cancel hq0.ne',Real.rpow_one,
    ←Real.rpow_mul (signedKernelIntegral_nonneg q z ε),one_div_mul_cancel hq0.ne',Real.rpow_one] at K''
  exact K''

end
end R466
