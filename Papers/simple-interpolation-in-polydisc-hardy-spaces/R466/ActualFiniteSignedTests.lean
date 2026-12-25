import R466.ActualFiniteSignedPairing
namespace R466
open MeasureTheory Set Metric Filter Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
universe u

theorem signAverage_mono {κ:Type u} [Fintype κ] (f g:SignFamily κ→ℝ) (h:∀ ε,f ε≤g ε):
    signAverage f≤signAverage g:=by
  unfold signAverage
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun ε _=>h ε)) (by positivity)

theorem signAverage_const {κ:Type u} [Fintype κ] (a:ℝ):
    signAverage (fun _:SignFamily κ=>a)=a:=by
  have hN:(Fintype.card (SignFamily κ):ℝ)≠0:=by exact_mod_cast (sign_card_pos (ι:=κ)).ne'
  simp [signAverage,nsmul_eq_mul,hN,mul_div_cancel_left₀]

def goodSignFraction {κ:Type u} [Fintype κ] (f:SignFamily κ→ℝ) (B:ℝ):ℝ:=
  signAverage (fun ε=>if f ε≤B then 1 else 0)

/-- Exact finite Markov bound, used instead of a negative-exponent Jensen proof.
This preserves the paper's full arbitrary-positive-moment hypothesis. -/
theorem good_fraction_of_moment {κ:Type u} [Fintype κ] (f:SignFamily κ→ℝ) (hf:∀ ε,0≤f ε)
    {B t:ℝ} (hB:0<B) (ht:0<t)
    (hMoment:signAverage (fun ε=>f ε^t)≤B^t/2):
    1/2≤goodSignFraction f B:=by
  let bad:SignFamily κ→ℝ:=fun ε=>if f ε≤B then 0 else 1
  have htest:=signAverage_mono (fun ε=>bad ε*B^t) (fun ε=>f ε^t) (fun ε=>by
    dsimp [bad]
    split
    · simp [Real.rpow_nonneg (hf ε)]
    · rw [one_mul]
      exact Real.rpow_le_rpow hB.le (le_of_lt (lt_of_not_ge ‹¬f ε≤B›)) ht.le)
  rw [signAverage_mul_const] at htest
  have hb:signAverage bad≤1/2:=le_of_mul_le_mul_right (htest.trans (hMoment.trans_eq (by ring)))
    (Real.rpow_pos_of_pos hB _)
  have he:goodSignFraction f B+signAverage bad=1:=by
    unfold goodSignFraction
    rw [←signAverage_add]
    have H:(fun ε:SignFamily κ=>(if f ε≤B then (1:ℝ) else 0)+bad ε)=(fun _=>1):=by
      funext ε
      unfold bad
      split <;> simp_all
    rw [H,signAverage_const]
  linarith

def FiniteSignFractionCondition {ι:Type u} {d:ℕ} {p:ℝ} [Fact (1≤p)]
    (z:ι→Fin d→ℂ):Prop:=
  ∃ C τ:ℝ,0<C∧0<τ∧∀ J:Finset ι,J.Nonempty→
    τ≤goodSignFraction (signedCost (p:=p) (fun i:↥J=>z i.val))
      (C*(∑ i:↥J,hardyWeight (z i.val))^(1/p))

def FiniteSignMomentCondition {ι:Type u} {d:ℕ} {p:ℝ} [Fact (1≤p)]
    (z:ι→Fin d→ℂ):Prop:=
  ∃ C t:ℝ,0<C∧0<t∧∀ J:Finset ι,J.Nonempty→
    signAverage (fun ε=>signedCost (p:=p) (fun i:↥J=>z i.val) ε^t)≤
      C^t*(∑ i:↥J,hardyWeight (z i.val))^(t/p)

theorem sign_moment_implies_fraction {ι:Type u} {d:ℕ} (hd:0<d) {p:ℝ} [Fact (1≤p)]
    (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1) (hinj:Function.Injective z)
    (hMoment:FiniteSignMomentCondition (p:=p) z):FiniteSignFractionCondition (p:=p) z:=by
  obtain ⟨C,t,hC,ht,H⟩:=hMoment
  let D:ℝ:=2^(1/t)*C
  refine ⟨D,1/2,mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hC,by norm_num,?_⟩
  intro J hJ
  haveI:Nonempty ↥J:=hJ.coe_sort
  let A:ℝ:=∑ i:↥J,hardyWeight (z i.val)
  have hA:0<A:=sum_hardyWeight_pos (fun i:↥J=>z i.val) (fun i=>hz i.val)
  let B:ℝ:=D*A^(1/p)
  have hD:0<D:=mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hC
  have hB:0<B:=mul_pos hD (Real.rpow_pos_of_pos hA _)
  have Hpow:B^t/2=C^t*A^(t/p):=by
    unfold B D
    rw [Real.mul_rpow hD.le (Real.rpow_nonneg hA.le _),
      Real.mul_rpow (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) _) hC.le,
      ←Real.rpow_mul (by norm_num : (0:ℝ)≤2),one_div_mul_cancel ht.ne',Real.rpow_one,
      ←Real.rpow_mul hA.le,show 1/p*t=t/p by ring]
    ring
  have hsubinj:Function.Injective (fun i:↥J=>z i.val):=fun _ _ he=>Subtype.ext (hinj he)
  exact good_fraction_of_moment _ (signedCost_nonneg hd _ (fun i:↥J=>hz i.val) hsubinj) hB ht
    ((H J hJ).trans_eq Hpow.symm)

theorem finite_sign_fraction_signed_lower {ι:Type u} {d:ℕ} (hd:0<d) {p q:ℝ} [Fact (1≤p)]
    (hpq:p.HolderConjugate q) (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1) (hinj:Function.Injective z)
    (hFraction:FiniteSignFractionCondition (p:=p) z):
    ∃ c:ℝ,0<c∧∀ J:Finset ι,J.Nonempty→
      c*(∑ i:↥J,hardyWeight (z i.val))≤signAverage (signedKernelIntegral q (fun i:↥J=>z i.val)):=by
  obtain ⟨C,τ,hC,hτ,H⟩:=hFraction
  refine ⟨τ*C^(-q),mul_pos hτ (Real.rpow_pos_of_pos hC _),?_⟩
  intro J hJ
  haveI:Nonempty ↥J:=hJ.coe_sort
  let A:ℝ:=∑ i:↥J,hardyWeight (z i.val)
  have hA:0<A:=sum_hardyWeight_pos (fun i:↥J=>z i.val) (fun i=>hz i.val)
  let g:SignFamily ↥J→ℝ:=fun ε=>if signedCost (p:=p) (fun i:↥J=>z i.val) ε≤C*A^(1/p) then 1 else 0
  have hsubinj:Function.Injective (fun i:↥J=>z i.val):=fun _ _ he=>Subtype.ext (hinj he)
  have Hpoint:∀ ε:SignFamily ↥J,g ε*(C^(-q)*A)≤signedKernelIntegral q (fun i:↥J=>z i.val) ε:=by
    intro ε
    unfold g
    split
    · rw [one_mul]
      exact signed_cost_lower_of_bound hd hpq _ (fun i:↥J=>hz i.val) hsubinj ε C hC ‹_›
    · rw [zero_mul]
      exact signedKernelIntegral_nonneg _ _ _
  have Havg:=signAverage_mono _ _ Hpoint
  rw [signAverage_mul_const] at Havg
  have hsign:τ≤signAverage g:=H J hJ
  calc
    _=τ*(C^(-q)*A):=by ring
    _≤signAverage g*(C^(-q)*A):=mul_le_mul_of_nonneg_right hsign (mul_nonneg (Real.rpow_nonneg hC.le _) hA.le)
    _≤_:=Havg

theorem hardy_receiver_packing_from_signed {ι:Type u} {d:ℕ} (hd:0<d)
    {q:ℝ} (hq:1<q) (hq2:q<2) (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1)
    (θ:ι→Fin d→Torus1) (hθ:∀ i j,z i j=(↑‖z i j‖:ℂ)*circlePoint (θ i j))
    (c:ℝ) (hc:0<c) (hSigned:∀ J:Finset ι,J.Nonempty→
      c*(∑ i:↥J,hardyWeight (z i.val))≤signAverage (signedKernelIntegral q (fun i:↥J=>z i.val))):
    ∃ N:ℕ,∃ P:ℝ,0<P∧∀ J:Finset ι,
      ENNReal.ofReal (∑ i∈J,hardyWeight (z i))≤ENNReal.ofReal P*
        torusMeasure d (⋃ i∈J,receiverRectangle N (z i) (θ i)):=by
  obtain ⟨N,P,hP,hPack⟩:=hardy_uniform_kernel_packing.{u} d hd hq hq2 hc
  refine ⟨N,P,hP,?_⟩
  intro J
  by_cases hJ:J.Nonempty
  · haveI :Nonempty ↥J:=hJ.coe_sort
    have H:=hPack ↥J (fun i=>z i.val) (fun i j=>hz i.val j) (fun i=>θ i.val) (fun i j=>hθ i.val j)
      (hSigned J hJ)
    change ENNReal.ofReal (∑ i:↥J,hardyWeight (z i.val))≤ENNReal.ofReal P*
      torusMeasure d (⋃ i:↥J,receiverRectangle N (z i.val) (θ i.val)) at H
    have Hsum:(∑ i:↥J,hardyWeight (z i.val))=(∑ i∈J,hardyWeight (z i)):=by
      change (∑ i∈J.attach,hardyWeight (z i.val))=_
      exact Finset.sum_attach J (fun i=>hardyWeight (z i))
    rw [Hsum] at H
    have He:(⋃ i:↥J,receiverRectangle N (z i.val) (θ i.val))=
        ⋃ i∈J,receiverRectangle N (z i) (θ i):=by ext x;simp
    rwa [He] at H
  · simp [Finset.not_nonempty_iff_eq_empty.mp hJ]

theorem hardy_receiver_packing_from_finite_tests {ι:Type u} {d:ℕ} (hd:0<d) {p:ℝ} [Fact (1≤p)]
    (hp:2<p) (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1) (hinj:Function.Injective z)
    (θ:ι→Fin d→Torus1) (hθ:∀ i j,z i j=(↑‖z i j‖:ℂ)*circlePoint (θ i j))
    (hTests:FiniteSignFractionCondition (p:=p) z∨FiniteSignMomentCondition (p:=p) z):
    ∃ N:ℕ,∃ P:ℝ,0<P∧∀ J:Finset ι,
      ENNReal.ofReal (∑ i∈J,hardyWeight (z i))≤ENNReal.ofReal P*
        torusMeasure d (⋃ i∈J,receiverRectangle N (z i) (θ i)):=by
  let q:=p/(p-1)
  obtain ⟨hpq,hq,hq2⟩:=holder_dual_gt2 p hp
  have hFraction:FiniteSignFractionCondition (p:=p) z:=hTests.elim id (sign_moment_implies_fraction hd z hz hinj)
  obtain ⟨c,hc,hSigned⟩:=finite_sign_fraction_signed_lower hd hpq z hz hinj hFraction
  exact hardy_receiver_packing_from_signed hd hq hq2 z hz θ hθ c hc hSigned

end
end R466
