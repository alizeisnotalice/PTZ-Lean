import R466.ActualNormalizedKernels
namespace R466
open Set MeasureTheory Metric Filter
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

theorem ennreal_ofReal_prod_nonneg {ι:Type*} [Fintype ι] (a:ι→ℝ) (ha:∀ i,0≤a i):
    ENNReal.ofReal (∏ i,a i)=∏ i,ENNReal.ofReal (a i) := by
  classical
  have H:∀ s:Finset ι,ENNReal.ofReal (∏ i∈s,a i)=∏ i∈s,ENNReal.ofReal (a i):=by
    intro s
    induction s using Finset.induction_on with
    | empty=>simp
    | insert j s hj ih=>rw [Finset.prod_insert hj,Finset.prod_insert hj,ENNReal.ofReal_mul (ha j),ih]
  exact H _

theorem power_mass_to_memLp {X:Type*} [MeasurableSpace X] (μ:Measure X)
    (v:X→ℂ) (hv:Measurable v) {q:ℝ} (hq:0<q)
    (hMass:(∫⁻ x,ENNReal.ofReal (‖v x‖^q) ∂μ)<∞):
    MemLp v (ENNReal.ofReal q) μ:=by
  refine ⟨hv.aestronglyMeasurable,?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm (ENNReal.ofReal_ne_zero_iff.mpr hq) ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hq.le]
  have h:∀ x,‖v x‖ₑ^q=ENNReal.ofReal (‖v x‖^q):=fun x=>by rw [←ofReal_norm_eq_enorm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]
  simp only [h]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt hMass)

theorem real_power_mass_bound {X:Type*} [MeasurableSpace X] (μ:Measure X)
    (v:X→ℂ) (hv:Measurable v) {q:ℝ} (hq:0<q) (A:ℝ≥0∞) (hA:A≠∞)
    (hMass:(∫⁻ x,ENNReal.ofReal (‖v x‖^q) ∂μ)≤A):
    (∫ x,‖v x‖^q ∂μ)≤A.toReal:=by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun x=>Real.rpow_nonneg (norm_nonneg _) _)) ((hv.norm.pow_const q).aestronglyMeasurable)]
  exact ENNReal.toReal_mono hA hMass

theorem choose_product_tail_index {q c C ρ:ℝ} (hq:1<q) (hq2:q<2) (hc:0<c)
    (hC:0<C) (hρ:0≤ρ) (hρ1:ρ<1) (d:ℕ):
    ∃ N:ℕ,(d:ℝ)*C^d*ρ^N<(c*(C^d)^(-q/2))^(1/(1-q/2)) := by
  have hη:0<(c*(C^d)^(-q/2))^(1/(1-q/2)):=Real.rpow_pos_of_pos (mul_pos hc (Real.rpow_pos_of_pos (pow_pos hC _) _)) _
  have ht:=((tendsto_pow_atTop_nhds_zero_of_lt_one hρ hρ1).const_mul ((d:ℝ)*C^d))
  rw [mul_zero] at ht
  exact (ht.eventually (gt_mem_nhds hη)).exists

/-- Packing from actual signed lower synthesis and coordinate tails.
   The numerical choice of N is independent of the finite index family. -/
theorem actual_product_sign_packing {ι X:Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace X] (μ:Measure X) [SigmaFinite μ] (d:ℕ) (hd:0<d)
    (v:ι→(Fin d→X)→ℂ) (hv:∀ i,Measurable (v i)) (u:ι→Fin d→X→ℝ≥0∞)
    (hu:∀ i j,Measurable (u i j)) (a:ι→Fin d→ℝ) (ha:∀ i j,0<a i j)
    (R:ι→Fin d→Set X) (hR:∀ i j,MeasurableSet (R i j))
    {q c C B ρ:ℝ} (hq:1<q) (hq2:q<2) (hc:0<c) (hC:0<C) (hB:0<B)
    (hρ:0≤ρ) (N:ℕ)
    (hfactor:∀ i x,ENNReal.ofReal (‖v i x‖^q)=∏ j,u i j (x j))
    (hCap:∀ i j x,u i j x≤ENNReal.ofReal B)
    (hMass:∀ i j,(∫⁻ x,u i j x ∂μ)≤ENNReal.ofReal C*ENNReal.ofReal (a i j))
    (hTail:∀ i j,(∫⁻ x in (R i j)ᶜ,u i j x ∂μ)≤ENNReal.ofReal (C*ρ^N)*ENNReal.ofReal (a i j))
    (hSign:c*(∑ i,∏ j,a i j)≤signAverage
      (fun ε=>∫ x,‖signedSynthesis (fun i=>v i x) ε‖^q ∂Measure.pi (fun _=>μ)))
    (hδ:(d:ℝ)*C^d*ρ^N<(c*(C^d)^(-q/2))^(1/(1-q/2))) :
    ENNReal.ofReal (∑ i,∏ j,a i j)≤
      ENNReal.ofReal (B^d/((c*(C^d)^(-q/2))^(1/(1-q/2))-(d:ℝ)*C^d*ρ^N))*
       (Measure.pi (fun _:Fin d=>μ)) (⋃ i,univ.pi (R i)):=by
  let ν:=Measure.pi (fun _:Fin d=>μ)
  let A:ι→ℝ:=fun i=>∏ j,a i j
  let δ:ℝ:=(d:ℝ)*C^d*ρ^N
  have hA:∀ i,0<A i:=fun i=>Finset.prod_pos (fun j _=>ha i j)
  have hMassE:∀ i,(∫⁻ x,ENNReal.ofReal (‖v i x‖^q) ∂ν)≤ENNReal.ofReal (C^d*A i):=by
    intro i
    simp only [hfactor]
    have H:=product_integral_bound μ (u i) (hu i) (fun j=>ENNReal.ofReal (a i j)) (ENNReal.ofReal C) (hMass i)
    rw [←ennreal_ofReal_prod_nonneg (a i) (fun j=>(ha i j).le),←ENNReal.ofReal_pow hC.le,←ENNReal.ofReal_mul (pow_nonneg hC.le _)] at H
    exact H
  have hLp:∀ i,MemLp (v i) (ENNReal.ofReal q) ν:=fun i=>
    power_mass_to_memLp ν _ (hv i) (by linarith) ((hMassE i).trans_lt ENNReal.ofReal_lt_top)
  have hTailE:∀ i,(∫⁻ x in (univ.pi (R i))ᶜ,ENNReal.ofReal (‖v i x‖^q) ∂ν)≤ENNReal.ofReal (δ*A i):=by
    intro i
    simp only [hfactor]
    have H:=product_integral_tail μ (u i) (hu i) (R i) (hR i) (fun j=>ENNReal.ofReal (a i j)) (ENNReal.ofReal C) (ENNReal.ofReal (C*ρ^N)) (hMass i) (hTail i)
    rw [←ennreal_ofReal_prod_nonneg (a i) (fun j=>(ha i j).le),←ENNReal.ofReal_pow hC.le,
      ←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ←ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hC.le (pow_nonneg hρ _))),
      ←ENNReal.ofReal_mul (by positivity)] at H
    have hpow:C*C^(d-1)=C^d:=by
      rw [←pow_succ',Nat.sub_add_cancel (show 1≤d from hd)]
    convert H using 2
    unfold δ
    change (d:ℝ)*C^d*ρ^N*A i=(d:ℝ)*(C*ρ^N)*C^(d-1)*A i
    rw [←hpow]
    ring
  have hcapR:∀ i x,‖v i x‖^q≤B^d:=by
    intro i x
    have H:ENNReal.ofReal (‖v i x‖^q)≤ENNReal.ofReal (B^d):=by
      rw [hfactor,ENNReal.ofReal_pow hB.le]
      calc
        _≤∏ j:Fin d,ENNReal.ofReal B:=Finset.prod_le_prod' (fun j _=>hCap i j (x j))
        _=_:=by rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact (ENNReal.ofReal_le_ofReal_iff (pow_nonneg hB.le _)).mp H
  have hMassR:∀ i,(∫ x,‖v i x‖^q ∂ν)≤C^d*A i:=by
    intro i
    simpa [ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hC.le _) (hA i).le)] using
      real_power_mass_bound ν _ (hv i) (by linarith) _ ENNReal.ofReal_ne_top (hMassE i)
  have hTailR:∀ i,(∫ x in (univ.pi (R i))ᶜ,‖v i x‖^q ∂ν)≤δ*A i:=by
    intro i
    have hδ0:0≤δ:=by unfold δ;positivity
    simpa [ENNReal.toReal_ofReal (mul_nonneg hδ0 (hA i).le)] using
      real_power_mass_bound (ν.restrict (univ.pi (R i))ᶜ) _ (hv i) (by linarith) _ ENNReal.ofReal_ne_top (hTailE i)
  exact actual_random_sign_localization ν v hq hq2 hc (pow_pos hC _) (pow_pos hB _) hv hLp A hA
    (fun i=>univ.pi (R i)) (fun i=>MeasurableSet.pi (Set.to_countable univ) (fun j _=>hR i j))
    hMassR hcapR hTailR hSign hδ
end
end R466
