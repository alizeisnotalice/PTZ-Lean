import R466.ActualDualLimit
namespace R466
open MeasureTheory Set Metric Filter Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
universe u

def szegoKernel {d:ℕ} (z:Fin d→ℂ) (ξ:Fin d→Torus1):ℂ:=
  ∏ j,(1-(starRingEnd ℂ) (z j)*circlePoint (ξ j))⁻¹

theorem conj_one_szego (w:ℂ) (ξ:Torus1):
    (starRingEnd ℂ) ((1-(starRingEnd ℂ) w*circlePoint ξ)⁻¹)=cauchyKernel 1 w ξ:=by
  simp [cauchyKernel]

theorem conj_szegoKernel {d:ℕ} (z:Fin d→ℂ) (ξ:Fin d→Torus1):
    (starRingEnd ℂ) (szegoKernel z ξ)=∏ j,cauchyKernel 1 (z j) (ξ j):=by
  rw [szegoKernel,map_prod]
  exact Finset.prod_congr rfl (fun j _=>conj_one_szego (z j) (ξ j))

def finiteSzegoSynthesis {ι:Type u} [Fintype ι] {d:ℕ} (p:ℝ) (z:ι→Fin d→ℂ)
    (c:ι→ℂ) (ξ:Fin d→Torus1):ℂ:=
  ∑ i,c i*(↑(hardyWeight (z i)^(1/p)):ℂ)*szegoKernel (z i) ξ

theorem finiteCauchySzego_conj {ι:Type u} [Fintype ι] {d:ℕ} (p:ℝ) (z:ι→Fin d→ℂ)
    (c:ι→ℂ) (ξ:Fin d→Torus1):
    finiteCauchySynthesis 1 z (fun i=>(starRingEnd ℂ) (c i)*(↑(hardyWeight (z i)^(1/p)):ℂ)) ξ=
      (starRingEnd ℂ) (finiteSzegoSynthesis p z c ξ):=by
  rw [finiteCauchySynthesis,finiteSzegoSynthesis,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,map_mul,Complex.conj_ofReal,conj_szegoKernel]

/-- Version 3 Lemma 2.1 full finite lower-synthesis estimate, from actual
uniform interpolation cost. True radial Cauchy followed by DCT yields it. -/
theorem uniform_cost_synthesis_lower {ι:Type u} {d:ℕ} {p q:ℝ} [Fact (1≤p)]
    (hpq:p.HolderConjugate q) (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1)
    (C:ℝ) (hC:0<C)
    (hcost:∀ b:TraceLp ι p,∃ f:HardySpace d p,(∀ i,b i=traceCoordinate (z i) f) ∧ ‖f‖≤C*‖b‖)
    (J:Finset ι) (c:↥J→ℂ):
    C⁻¹*(∑ i:↥J,‖c i‖^q)^(1/q)≤
      (∫ ξ,‖finiteSzegoSynthesis p (fun i:↥J=>z i.val) c ξ‖^q ∂torusMeasure d)^(1/q):=by
  obtain ⟨hp,hq,hPQ,hInv⟩:=holder_exponents hpq
  let S:ℝ:=∑ i:↥J,‖c i‖^q
  have hS0:0≤S:=Finset.sum_nonneg (fun _ _=>Real.rpow_nonneg (norm_nonneg _) _)
  by_cases hS:S=0
  · rw [show (∑ i:↥J,‖c i‖^q)=0 from hS,Real.zero_rpow (by positivity),mul_zero]
    exact Real.rpow_nonneg (integral_nonneg (fun _=>Real.rpow_nonneg (norm_nonneg _) _)) _
  · have hSpos:0<S:=lt_of_le_of_ne hS0 (Ne.symm hS)
    let b:=finiteDualLp J hpq c
    obtain ⟨f,hf,hfNorm⟩:=hcost b
    have hfN:‖f‖≤C*S^(1/p):=hfNorm.trans_eq (by congr 1;exact finiteDualLp_norm J hpq c)
    let a:↥J→ℂ:=fun i=>(starRingEnd ℂ) (c i)*(↑(hardyWeight (z i.val)^(1/p)):ℂ)
    have hpair:∑ i:↥J,a i*f.val (z i.val)=(↑S:ℂ):=by
      unfold a S
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_assoc,←show traceCoordinate (z i.val) f=(↑(hardyWeight (z i.val)^(1/p)):ℂ)*f.val (z i.val) from rfl,
        ←hf i.val,finiteDualLp_apply,dualDatum_pair q hq]
    obtain ⟨t,ht,ht1,hzt⟩:=finite_nodes_radius (fun i:↥J=>z i.val) (fun i j=>hz i.val j)
    have H:∀ n:ℕ,S≤C*S^(1/p)*
      (∫ ξ,‖finiteCauchySynthesis (approachingRadius t n) (fun i:↥J=>z i.val) a ξ‖^q ∂torusMeasure d)^(1/q):=by
      intro n
      obtain ⟨hR,hR1,hRb⟩:=approachingRadius_bounds t ht ht1 n
      let R:HardyRadius:=⟨approachingRadius t n,hR,hR1⟩
      have hBound:=actual_finite_cauchy_holder hpq f R (fun i:↥J=>z i.val)
        (fun i j=>lt_of_le_of_lt (hzt i j) (by change t<approachingRadius t n;linarith)) a
      rw [hpair,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hS0] at hBound
      exact hBound.trans (mul_le_mul_of_nonneg_right hfN
        (Real.rpow_nonneg (integral_nonneg (fun _=>Real.rpow_nonneg (norm_nonneg _) _)) _))
    have Hlim:=((finiteCauchy_integral_tendsto q (by linarith) (fun i:↥J=>z i.val) a t ht ht1 hzt).rpow_const
      (p:=1/q) (Or.inr (by positivity))).const_mul (C*S^(1/p))
    have Hbound:S≤C*S^(1/p)*(∫ ξ,‖finiteCauchySynthesis 1 (fun i:↥J=>z i.val) a ξ‖^q ∂torusMeasure d)^(1/q):=
      ge_of_tendsto Hlim (Eventually.of_forall H)
    have he:S^(1/p)*S^(1/q)=S:=by rw [←Real.rpow_add hSpos,hInv,Real.rpow_one]
    have hfac:= (le_of_mul_le_mul_left (show S^(1/p)*S^(1/q)≤S^(1/p)*(C*(∫ ξ,‖finiteCauchySynthesis 1 (fun i:↥J=>z i.val) a ξ‖^q ∂torusMeasure d)^(1/q)) by
      rw [he,←mul_assoc,mul_comm (S^(1/p)) C];exact Hbound) (Real.rpow_pos_of_pos hSpos _))
    rw [←div_eq_inv_mul]
    apply (div_le_iff₀ hC).mpr
    rw [mul_comm]
    convert hfac using 2
    congr 1
    apply integral_congr_ae
    filter_upwards with ξ
    unfold a
    rw [finiteCauchySzego_conj,Complex.norm_conj]

/-- Complete actual analytic lower synthesis from the original simple-interpolation
premise, including arbitrary complex coefficients on each finite subset. -/
theorem simple_interpolation_synthesis_lower {ι:Type u} {d:ℕ} {p q:ℝ} [Fact (1≤p)]
    (hpq:p.HolderConjugate q) (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1)
    (hSI:SimplyInterpolating (p:=p) z):
    ∃ C:ℝ,0<C ∧
      ∀ (J:Finset ι) (c:↥J→ℂ),
        C⁻¹*(∑ i:↥J,‖c i‖^q)^(1/q)≤
          (∫ ξ,‖finiteSzegoSynthesis p (fun i:↥J=>z i.val) c ξ‖^q ∂torusMeasure d)^(1/q):=by
  obtain ⟨C,hC,hcost⟩:=simple_interpolation_uniform_cost z hz hSI
  exact ⟨C,hC,uniform_cost_synthesis_lower hpq z hz C hC hcost⟩

theorem hardyNormalized_eq_weight_szego {d:ℕ} (z:Fin d→ℂ) (ξ:Fin d→Torus1):
    hardyNormalizedKernel z ξ=(↑(hardyWeight z):ℂ)*szegoKernel z ξ:=by
  unfold hardyNormalizedKernel hardyWeight szegoKernel
  simp only [oneNormalizedKernel,div_eq_mul_inv,oneWeight,Finset.prod_mul_distrib,Complex.ofReal_prod]

theorem signed_coeff_norm_power {ι:Type u} {d:ℕ} (q:ℝ) (hq:0<q) (z:ι→Fin d→ℂ)
    (hz:∀ i,z i∈polydisc d 1) (ε:SignFamily ι) (i:ι):
    ‖(↑(signValue ε i):ℂ)*(↑(hardyWeight (z i)^(1/q)):ℂ)‖^q=hardyWeight (z i):=by
  have hsign:‖(↑(signValue ε i):ℂ)‖=1:=by rw [Complex.norm_real,Real.norm_eq_abs];unfold signValue;split<;>norm_num
  rw [norm_mul,hsign,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (Real.rpow_nonneg (hardyWeight_pos _ (hz i)).le _),←Real.rpow_mul (hardyWeight_pos _ (hz i)).le,
    one_div_mul_cancel hq.ne',Real.rpow_one]

theorem signed_synthesis_from_dual {ι:Type u} [Fintype ι] {d:ℕ} {p q:ℝ}
    (hpq:p.HolderConjugate q) (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1) (ε:SignFamily ι)
    (ξ:Fin d→Torus1):
    finiteSzegoSynthesis p z (fun i=>(↑(signValue ε i):ℂ)*(↑(hardyWeight (z i)^(1/q)):ℂ)) ξ=
      signedSynthesis (fun i=>hardyNormalizedKernel (z i) ξ) ε:=by
  obtain ⟨hp,hq,hPQ,hInv⟩:=holder_exponents hpq
  rw [finiteSzegoSynthesis,signedSynthesis]
  apply Finset.sum_congr rfl
  intro i _
  rw [hardyNormalized_eq_weight_szego]
  have H: (↑(hardyWeight (z i)^(1/q)):ℂ)*(↑(hardyWeight (z i)^(1/p)):ℂ)=(↑(hardyWeight (z i)):ℂ):=by
    rw [←Complex.ofReal_mul,←Real.rpow_add (hardyWeight_pos _ (hz i)),add_comm,hInv,Real.rpow_one]
  rw [mul_assoc (↑(signValue ε i):ℂ),H,mul_assoc]

theorem signAverage_ge_const {κ:Type u} [Fintype κ] (F:SignFamily κ→ℝ) (b:ℝ)
    (h:∀ ε,b≤F ε):b≤signAverage F:=by
  unfold signAverage
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm,←nsmul_eq_mul,←Finset.card_univ,←Finset.sum_const]
  exact Finset.sum_le_sum (fun ε _=>h ε)

/-- Original signed synthesis needed for actual kernel packing. -/
theorem hardy_signed_lower_from_dual {ι:Type u} {d:ℕ} {p q:ℝ}
    (hpq:p.HolderConjugate q) (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1)
    (C:ℝ) (hC:0<C)
    (hDual:∀ (J:Finset ι) (c:↥J→ℂ),
      C⁻¹*(∑ i:↥J,‖c i‖^q)^(1/q)≤
        (∫ ξ,‖finiteSzegoSynthesis p (fun i:↥J=>z i.val) c ξ‖^q ∂torusMeasure d)^(1/q))
    (J:Finset ι):
    C^(-q)*(∑ i:↥J,hardyWeight (z i.val))≤signAverage
      (fun ε=>∫ ξ,‖signedSynthesis (fun i:↥J=>hardyNormalizedKernel (z i.val) ξ) ε‖^q ∂torusMeasure d):=by
  have hq:0<q:=by linarith [(holder_exponents hpq).2.1]
  have hpoint:∀ ε:SignFamily ↥J,C^(-q)*(∑ i:↥J,hardyWeight (z i.val))≤
      ∫ ξ,‖signedSynthesis (fun i:↥J=>hardyNormalizedKernel (z i.val) ξ) ε‖^q ∂torusMeasure d:=by
    intro ε
    have H:=hDual J (fun i=>(↑(signValue ε i):ℂ)*(↑(hardyWeight (z i.val)^(1/q)):ℂ))
    simp only [signed_coeff_norm_power q hq (fun i:↥J=>z i.val) (fun i=>hz i.val) ε,
      signed_synthesis_from_dual hpq (fun i:↥J=>z i.val) (fun i=>hz i.val) ε] at H
    have hA:0≤∑ i:↥J,hardyWeight (z i.val):=Finset.sum_nonneg (fun i _=>(hardyWeight_pos _ (hz i.val)).le)
    have H':=(Real.rpow_le_rpow (mul_nonneg (inv_nonneg.mpr hC.le) (Real.rpow_nonneg hA _)) H hq.le)
    rw [Real.mul_rpow (inv_nonneg.mpr hC.le) (Real.rpow_nonneg hA _),Real.inv_rpow hC.le,←Real.rpow_neg hC.le,
      ←Real.rpow_mul hA,one_div_mul_cancel hq.ne',Real.rpow_one,
      ←Real.rpow_mul (integral_nonneg (fun _=>Real.rpow_nonneg (norm_nonneg _) _)),one_div_mul_cancel hq.ne',Real.rpow_one] at H'
    exact H'
  exact signAverage_ge_const _ _ hpoint
end
end R466
