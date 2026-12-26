import R324.ActualPositiveVectorDual
namespace R324
open MeasureTheory Set Filter Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3600000
variable {I:Type*}[Fintype I]

lemma vectorPosSq_cauchy (f g:I→Plane→ℝ≥0∞)(x:Plane):
    (∑i,f i x*g i x)≤(vectorPosSq f x)^(1/2:ℝ)*(vectorPosSq g x)^(1/2:ℝ):=by
  letI:MeasurableSpace I:=⊤
  letI:MeasurableSingletonClass I:=⟨fun _=>by trivial⟩
  have h:=ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count:Measure I) Real.HolderConjugate.two_two
    (f:=fun i=>f i x) (g:=fun i=>g i x) (measurable_of_countable _).aemeasurable (measurable_of_countable _).aemeasurable
  simp only [Pi.mul_apply,lintegral_count,tsum_fintype] at h
  simpa only [vectorPosSq,show (2:ℝ)=((2:ℕ):ℝ) by norm_num,ENNReal.rpow_natCast] using h

def positiveAnnulusAdjoint (K:Circle→ℂ)(R:ℝ)(F:Plane→ℝ≥0∞)(x:Plane):ℝ≥0∞:=
  ∫⁻p,F (x+annulusShift R p) ∂annularAbsMeasure K
lemma positiveAnnulusAdjoint_reflect (K:Circle→ℂ)(R:ℝ)(F:Plane→ℝ≥0∞)(x:Plane):
    positiveAnnulusAdjoint K R F x=positiveAnnulus K R (fun y=>F (-y)) (-x):=by
  unfold positiveAnnulusAdjoint positiveAnnulus
  simp_rw [neg_sub,sub_neg_eq_add,add_comm]
lemma positiveAnnulusAdjoint_measurable {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (R:ℝ){F:Plane→ℝ≥0∞}(hF:Measurable F):Measurable (positiveAnnulusAdjoint K R F):=by
  rw [show positiveAnnulusAdjoint K R F=(fun x=>positiveAnnulus K R (fun y=>F (-y)) (-x)) from funext (positiveAnnulusAdjoint_reflect K R F)]
  exact (positiveAnnulus_measurable hmK hK R (hF.comp continuous_neg.measurable)).comp continuous_neg.measurable

theorem actual_positive_annular_adjoint_above_two {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (r:I→ℝ)(hr:∀i,0<r i)(f:I→Plane→ℝ≥0∞)(hf:∀i,Measurable (f i)){M:ℝ≥0∞}{q:ℝ}
    (hM:∀i x,f i x≤M)(hM0:M≠⊤)(hq:1<q):
    (∫⁻x,(vectorPosSq (fun i=>positiveAnnulusAdjoint K (r i) (f i)) x)^q)≤
      (vectorAnnularHighC K q)^q*(∫⁻x,(vectorPosSq f x)^q):=by
  let g:=fun i (x:Plane)=>f i (-x)
  let T:=fun i=>positiveAnnulus K (r i) (g i)
  have hg:∀i,Measurable (g i):=fun i=>(hf i).comp continuous_neg.measurable
  have ht:∀i,Measurable (T i):=fun i=>positiveAnnulus_measurable hmK hK _ (hg i)
  have hh:=actual_positive_annular_vector_above_two hmK hK r hr g hg (fun i x=>hM i (-x)) hM0 hq
  have hneg:MeasurePreserving (fun x:Plane=>-x) volume volume:=Measure.measurePreserving_neg _
  have he:∀x,vectorPosSq (fun i=>positiveAnnulusAdjoint K (r i) (f i)) x=vectorPosSq T (-x):=by
    intro x;unfold vectorPosSq T g;simp_rw [positiveAnnulusAdjoint_reflect]
  rw [show (∫⁻x,(vectorPosSq g x)^q)=(∫⁻x,(vectorPosSq f x)^q) from
    hneg.lintegral_comp ((vectorPosSq_measurable hf).pow_const q)] at hh
  simp_rw [he]
  rw [hneg.lintegral_comp ((vectorPosSq_measurable ht).pow_const q)]
  exact hh

theorem actual_positive_annular_vector_below_two {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (r:I→ℝ)(hr:∀i,0<r i)(f:I→Plane→ℝ≥0∞)(hf:∀i,Measurable (f i)){M:ℝ≥0∞}{p:ℝ}
    (hM:∀i x,f i x≤M)(hM0:M≠⊤)(hp:1<p)(hp2:p<2):
    (∫⁻x,(vectorPosSq (fun i=>positiveAnnulus K (r i) (f i)) x)^(p/2))≤
      (vectorAnnularHighC K (p/(p-1)/2))^(p/2)*(∫⁻x,(vectorPosSq f x)^(p/2)):=by
  let T:=fun i=>positiveAnnulus K (r i) (f i)
  let s:=p/(p-1)
  let C:=vectorAnnularHighC K (s/2)
  let D:=C^(1/2:ℝ)*(∫⁻x,(vectorPosSq f x)^(p/2))^(1/p)
  have hs:1<s/2:=by
    unfold s
    rw [div_div]
    apply (lt_div_iff₀ (mul_pos (by linarith:0<p-1) (by norm_num:0<(2:ℝ)))).2
    linarith
  have hs0:0<s:=by linarith
  have ht:∀i,Measurable (T i):=fun i=>positiveAnnulus_measurable hmK hK _ (hf i)
  have hTb:∀i x,T i x≤angularMass K*M:=fun i x=>positiveAnnulus_bound hmK hK _ (hM i) x
  have hTbt:angularMass K*M≠⊤:=ENNReal.mul_ne_top (angularMass_ne_top hK) hM0
  have hTest:∀(g:I→Plane→ℝ≥0∞),(∀i,Measurable (g i))→(∃A:ℝ≥0∞,A≠⊤∧∀i x,g i x≤A)→
      (∫⁻x,∑i,T i x*g i x)≤D*(∫⁻x,(vectorPosSq g x)^(s/2))^(1/s):=by
    intro g hg hgB
    obtain ⟨A,hAt,hB⟩:=hgB
    let B:=fun i=>positiveAnnulusAdjoint K (r i) (g i)
    have hmB:∀i,Measurable (B i):=fun i=>positiveAnnulusAdjoint_measurable hmK hK _ (hg i)
    have hSwap:(∫⁻x,∑i,T i x*g i x)=∫⁻x,∑i,f i x*B i x:=by
      rw [lintegral_finset_sum _ (fun i _=>(ht i).mul (hg i)),lintegral_finset_sum _ (fun i _=>(hf i).mul (hmB i))]
      apply Finset.sum_congr rfl
      intro i hi
      exact actual_positiveAnnulus_pair_ennreal hmK hK _ (hf i) (hg i)
    rw [hSwap]
    refine (lintegral_mono (vectorPosSq_cauchy f B)).trans ?_
    let F:=fun x=>(vectorPosSq f x)^(1/2:ℝ)
    let G:=fun x=>(vectorPosSq B x)^(1/2:ℝ)
    have hmF:Measurable F:=(vectorPosSq_measurable hf).pow_const _
    have hmG:Measurable G:=(vectorPosSq_measurable hmB).pow_const _
    have hh:=ENNReal.lintegral_mul_le_Lp_mul_Lq volume (Real.HolderConjugate.conjExponent hp) hmF.aemeasurable hmG.aemeasurable
    change (∫⁻x,F x*G x)≤(∫⁻x,(F x)^p)^(1/p)*(∫⁻x,(G x)^s)^(1/s) at hh
    unfold F G at hh
    simp_rw [←ENNReal.rpow_mul,show (1/2:ℝ)*p=p/2 by ring,show (1/2:ℝ)*s=s/2 by ring] at hh
    have hA:=actual_positive_annular_adjoint_above_two hmK hK r hr g hg hB hAt hs
    have hA':(∫⁻x,(vectorPosSq B x)^(s/2))^(1/s)≤(C^(s/2)*(∫⁻x,(vectorPosSq g x)^(s/2)))^(1/s):=
      ENNReal.rpow_le_rpow hA (by positivity)
    refine (hh.trans (mul_le_mul_left' hA' _)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),←ENNReal.rpow_mul,show (s/2)*(1/s)=1/2 by field_simp <;> ring]
    unfold D
    ring
  have h:=actual_positive_vector_dual ht hTbt hTb hp D hTest
  refine h.trans_eq ?_
  unfold D
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith),←ENNReal.rpow_mul,←ENNReal.rpow_mul,
    show (1/2:ℝ)*p=p/2 by ring,one_div_mul_cancel (by linarith:p≠0),ENNReal.rpow_one]
end
end R324
