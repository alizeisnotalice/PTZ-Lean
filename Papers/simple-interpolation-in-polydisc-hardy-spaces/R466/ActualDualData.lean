import R466.ActualSimpleInterpolation
namespace R466
open MeasureTheory Set Metric Filter Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
universe u

def dualDatum (q:ℝ) (c:ℂ):ℂ:=c*(↑(‖c‖^(q-2)):ℂ)

theorem holder_exponents {p q:ℝ} (h:p.HolderConjugate q):
    1<p ∧ 1<q ∧ (q-1)*p=q ∧ 1/p+1/q=1:=by
  have hp:1<p:=(Real.holderConjugate_iff.mp h).1
  have hq:1<q:=(Real.holderConjugate_iff.mp h.symm).1
  have H:=h.inv_add_inv_eq_one
  have H':1/p+1/q=1:=by simpa [one_div] using H
  have H'':p+q=p*q:=by
    field_simp [show p≠0 by linarith,show q≠0 by linarith] at H'
    linarith
  exact ⟨hp,hq,by nlinarith,H'⟩

theorem dualDatum_norm (q:ℝ) (hq:1<q) (c:ℂ):‖dualDatum q c‖=‖c‖^(q-1):=by
  by_cases hc:c=0
  · simp [dualDatum,hc,Real.zero_rpow (show q-1≠0 by linarith)]
  · unfold dualDatum
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      mul_comm ‖c‖,←Real.rpow_add_one' (norm_nonneg _) (show q-2+1≠0 by linarith)]
    congr 1
    ring

theorem dualDatum_pair (q:ℝ) (hq:1<q) (c:ℂ):(starRingEnd ℂ) c*dualDatum q c=(↑(‖c‖^q):ℂ):=by
  by_cases hc:c=0
  · simp [dualDatum,hc,Real.zero_rpow (show q≠0 by linarith)]
  · rw [dualDatum,←mul_assoc,Complex.conj_mul']
    rw [←Complex.ofReal_pow,←Complex.ofReal_mul]
    congr 1
    rw [←Real.rpow_natCast,←Real.rpow_add (norm_pos_iff.mpr hc)]
    congr 1
    push_cast
    ring

/-- Finite dual coefficients are genuine l^p data, extended by zeros on
the entire original node index, including every node outside the finite set. -/
def finiteDualData {ι:Type u} (J:Finset ι) (q:ℝ) (c:↥J→ℂ) (i:ι):ℂ:=
  if h:i∈J then dualDatum q (c ⟨i,h⟩) else 0

def finiteDualLp {ι:Type u} (J:Finset ι) {p q:ℝ} (h:p.HolderConjugate q) (c:↥J→ℂ):TraceLp ι p := by
  have hp:= (holder_exponents h).1
  refine ⟨finiteDualData J q c,memℓp_gen ?_⟩
  apply summable_of_ne_finset_zero (s:=J)
  intro i hi
  simp [finiteDualData,hi,ENNReal.toReal_ofReal (by linarith : 0≤p),Real.zero_rpow (by linarith : p≠0)]

theorem finiteDualLp_apply {ι:Type u} (J:Finset ι) {p q:ℝ} (h:p.HolderConjugate q) (c:↥J→ℂ) (i:↥J):
    finiteDualLp J h c i.val=dualDatum q (c i):=by
  change finiteDualData J q c i.val=_
  simp [finiteDualData,i.property]

theorem finiteDualLp_norm {ι:Type u} (J:Finset ι) {p q:ℝ} (h:p.HolderConjugate q) (c:↥J→ℂ)
    [Fact (1≤ENNReal.ofReal p)]:
    ‖finiteDualLp J h c‖=(∑ i:↥J,‖c i‖^q)^(1/p):=by
  obtain ⟨hp,hq,hpq,hinv⟩:=holder_exponents h
  rw [lp.norm_eq_tsum_rpow (show 0<(ENNReal.ofReal p).toReal by rw [ENNReal.toReal_ofReal (by linarith)];linarith),ENNReal.toReal_ofReal (by linarith : 0≤p)]
  congr 1
  rw [tsum_eq_sum (s:=J) (fun i hi=>by
    change ‖finiteDualData J q c i‖^p=0
    simp [finiteDualData,hi,Real.zero_rpow (show p≠0 by linarith)])]
  rw [←Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro i hi
  rw [finiteDualLp_apply,dualDatum_norm q hq,←Real.rpow_mul (norm_nonneg _),hpq]

/-- Cauchy pairing uses radial data, never an assumed boundary limit. -/
def finiteCauchySynthesis {ι:Type u} [Fintype ι] {d:ℕ} (R:ℝ) (z:ι→Fin d→ℂ)
    (a:ι→ℂ) (ξ:Fin d→Torus1):ℂ:=
  ∑ i,a i*(∏ j,cauchyKernel R (z i j) (ξ j))

theorem finiteCauchySynthesis_continuous {ι:Type u} [Fintype ι] {d:ℕ} (R:ℝ) (hR:0<R)
    (z:ι→Fin d→ℂ) (hz:∀ i j,‖z i j‖<R) (a:ι→ℂ):
    Continuous (finiteCauchySynthesis R z a):=
  continuous_finset_sum _ (fun i _=>continuous_const.mul (continuous_finset_prod _ (fun j _=>
    (cauchyKernel_continuous R hR _ (hz i j)).comp (continuous_apply j))))

theorem actual_finite_cauchy_pair {ι:Type u} [Fintype ι] {d:ℕ} (f:(Fin d→ℂ)→ℂ)
    (hf:PolydiscAnalytic f) (R:HardyRadius) (z:ι→Fin d→ℂ) (hz:∀ i j,‖z i j‖<R.val) (a:ι→ℂ):
    (∫ ξ,finiteCauchySynthesis R.val z a ξ*f (radialPoint R.val ξ) ∂torusMeasure d)=∑ i,a i*f (z i):=by
  unfold finiteCauchySynthesis
  simp_rw [Finset.sum_mul,mul_assoc]
  rw [integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [integral_const_mul,actual_product_cauchy f hf _ R.2.1 R.2.2 (z i) (hz i)]
  · intro i hi
    rw [←integrableOn_univ]
    apply ContinuousOn.integrableOn_compact isCompact_univ
    exact (continuous_const.mul (cauchyProduct_integrand_continuous f hf _ R.2.1 R.2.2 _ (hz i))).continuousOn

end
end R466
