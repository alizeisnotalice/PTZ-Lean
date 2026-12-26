import R324.ActualPositiveHeatVectorBase
import R324.ActualPositiveAnnulusVectorAllP
namespace R324
open MeasureTheory Set Filter Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3400000
variable {N:ℕ}
def positiveHeatVectorC (p:ℝ):ℝ≥0∞:=
  if 2<p then (heatMaxLpC ((p/2)/(p/2-1)))^((p/2-1))
  else if p<2 then (heatMaxLpC ((p/(p-1)/2)/(p/(p-1)/2-1)))^((p/(p-1)/2-1)*(p-1))
  else 1
lemma actual_positive_heat_full_payment (t:Time N→ℝ≥0)(f:Time N→Plane→ℝ≥0∞)(hf:∀i,Measurable (f i))
    {h:Plane→ℝ}(hm:Measurable h):
    (∫⁻x,vectorPosSq (fun i=>positiveHeat (t i) (f i)) x*ENNReal.ofReal (h x))≤
      ∫⁻x,vectorPosSq f x*positiveHeatMax t h x:=by
  let H:=fun x=>ENNReal.ofReal (h x)
  let T:=fun i=>positiveHeat (t i) (f i)
  have hmH:=hm.ennreal_ofReal
  have hmA:=positiveHeatMax_measurable t hm
  have hmT:∀i,Measurable (T i):=fun i=>positiveHeat_measurable _ (hf i)
  have hPay:∀i,(∫⁻x,(T i x)^2*H x)≤∫⁻x,(f i x)^2*positiveHeatMax t h x:=by
    intro i
    refine (lintegral_mono (fun x=>mul_le_mul_right' (positiveHeat_square (t i) (hf i) x) _)).trans ?_
    rw [positiveHeat_pair _ ((hf i).pow_const (2:ℕ)) hmH]
    exact lintegral_mono fun x=>mul_le_mul_left' (Finset.le_sup (f:=fun i=>positiveHeat (t i) H x) (Finset.mem_univ i)) _
  unfold vectorPosSq
  simp_rw [Finset.sum_mul]
  rw [lintegral_finset_sum _ (fun i _=>((hmT i).pow_const (2:ℕ)).mul hmH),
    lintegral_finset_sum _ (fun i _=>((hf i).pow_const (2:ℕ)).mul hmA)]
  exact Finset.sum_le_sum (fun i _=>hPay i)

theorem actual_positive_heat_vector_above_two (t:Time N→ℝ≥0)(ht:Monotone t)(f:Time N→Plane→ℝ≥0∞)
    (hf:∀i,Measurable (f i)){M:ℝ≥0∞}(hM:∀i x,f i x≤M)(hMt:M≠⊤){q:ℝ}(hq:1<q):
    (∫⁻x,(vectorPosSq (fun i=>positiveHeat (t i) (f i)) x)^q)≤
      (heatMaxLpC (q/(q-1)))^(q-1)*(∫⁻x,(vectorPosSq f x)^q):=by
  let s:=q/(q-1)
  let C:ℝ≥0∞:=(heatMaxLpC s)^(1/s)
  let G:=vectorPosSq f
  let T:=fun i=>positiveHeat (t i) (f i)
  let F:=vectorPosSq T
  let D:=C*(∫⁻x,(G x)^q)^(1/q)
  have hs:1<s:=(lt_div_iff₀ (by linarith:0<q-1)).2 (by linarith)
  have hmT:∀i,Measurable (T i):=fun i=>positiveHeat_measurable _ (hf i)
  have hmF:=vectorPosSq_measurable hmT
  have hmG:=vectorPosSq_measurable hf
  let B:ℝ≥0∞:=(Fintype.card (Time N):ℝ≥0∞)*M^2
  have hB:B≠⊤:=ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.pow_ne_top hMt)
  have hFb:∀x,F x≤B:=fun x=>vectorPosSq_le_bound (fun i x=>positiveHeat_bound (t i) (hM i) x) x
  have hTest:∀h:Plane→ℝ,Measurable h→Integrable h volume→(∀x,0≤h x)→(∃M:ℝ,∀x,h x≤M)→
      (∫⁻x,F x*ENNReal.ofReal (h x))≤D*(∫⁻x,ENNReal.ofReal ((h x)^s))^(1/s):=by
    intro h hm hi h0 hBound
    obtain ⟨H,hH⟩:=hBound
    have hPay:=actual_positive_heat_full_payment t f hf hm
    refine hPay.trans ?_
    let A:=positiveHeatMax t h
    have hmA:=positiveHeatMax_measurable t hm
    have hHold:=ENNReal.lintegral_mul_le_Lp_mul_Lq volume (Real.HolderConjugate.conjExponent hq) hmG.aemeasurable hmA.aemeasurable
    have hA:=actual_positiveHeatMax_Lp t ht hm hi h0 hH hs
    have hA':(∫⁻x,(A x)^s)^(1/s)≤(heatMaxLpC s*(∫⁻x,ENNReal.ofReal ((h x)^s)))^(1/s):=ENNReal.rpow_le_rpow hA (by positivity)
    refine (hHold.trans (mul_le_mul_left' hA' _)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    unfold D C
    ring
  have hh:=actual_positive_dual_moment hmF hB hFb hq D hTest
  refine hh.trans_eq ?_
  unfold D C
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith),←ENNReal.rpow_mul,←ENNReal.rpow_mul,
    show 1/q*q=1 by field_simp [ne_of_gt (by linarith:0<q)],ENNReal.rpow_one]
  congr 2
  unfold s
  field_simp [ne_of_gt (by linarith:0<q),ne_of_gt (by linarith:0<q-1)] <;> ring
theorem actual_positive_heat_vector_below_two (t:Time N→ℝ≥0)(ht:Monotone t)(f:Time N→Plane→ℝ≥0∞)
    (hf:∀i,Measurable (f i)){M:ℝ≥0∞}(hM:∀i x,f i x≤M)(hMt:M≠⊤){p:ℝ}(hp:1<p)(hp2:p<2):
    (∫⁻x,(vectorPosSq (fun i=>positiveHeat (t i) (f i)) x)^(p/2))≤
      (heatMaxLpC ((p/(p-1)/2)/(p/(p-1)/2-1)))^((p/(p-1)/2-1)*(p-1))*(∫⁻x,(vectorPosSq f x)^(p/2)):=by
  let s:=p/(p-1)
  have hs:2<s:=(lt_div_iff₀ (by linarith:0<p-1)).2 (by linarith)
  let q:=s/2
  have hq:1<q:=by unfold q;linarith
  let C:ℝ≥0∞:=(heatMaxLpC (q/(q-1)))^(q-1)
  let T:=fun i=>positiveHeat (t i) (f i)
  have hmT:∀i,Measurable (T i):=fun i=>positiveHeat_measurable _ (hf i)
  let D:=C^(1/s)*(∫⁻x,(vectorPosSq f x)^(p/2))^(1/p)
  have hTest:∀g:Time N→Plane→ℝ≥0∞,(∀i,Measurable (g i))→(∃A:ℝ≥0∞,A≠⊤∧∀i x,g i x≤A)→
      (∫⁻x,∑i,T i x*g i x)≤D*(∫⁻x,(vectorPosSq g x)^(s/2))^(1/s):=by
    intro g hg hBg
    obtain ⟨A,hA,hBA⟩:=hBg
    let B:=fun i=>positiveHeat (t i) (g i)
    have hmB:∀i,Measurable (B i):=fun i=>positiveHeat_measurable _ (hg i)
    have hSwap:(∫⁻x,∑i,T i x*g i x)=∫⁻x,∑i,f i x*B i x:=by
      rw [lintegral_finset_sum _ (fun i _=>(hmT i).mul (hg i)),lintegral_finset_sum _ (fun i _=>(hf i).mul (hmB i))]
      exact Finset.sum_congr rfl (fun i _=>positiveHeat_pair _ (hf i) (hg i))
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
    have hB:=actual_positive_heat_vector_above_two t ht g hg hBA hA hq
    have hB':(∫⁻x,(vectorPosSq B x)^(s/2))^(1/s)≤(C*(∫⁻x,(vectorPosSq g x)^(s/2)))^(1/s):=
      ENNReal.rpow_le_rpow hB (by positivity)
    refine (hh.trans (mul_le_mul_left' hB' _)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    unfold D
    ring
  have h:=actual_positive_vector_dual hmT hMt (fun i x=>positiveHeat_bound (t i) (hM i) x) hp D hTest
  refine h.trans_eq ?_
  unfold D C
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith)]
  simp_rw [←ENNReal.rpow_mul]
  rw [show (1/p)*p=1 by field_simp [ne_of_gt (by linarith:0<p)],ENNReal.rpow_one]
  congr 2
  unfold q s
  have h0:p≠0:=by linarith
  have h1:p-1≠0:=by linarith
  field_simp [h0,h1] <;> ring

theorem actual_positive_heat_vector_all_p (t:Time N→ℝ≥0)(ht:Monotone t)(f:Time N→Plane→ℝ≥0∞)
    (hf:∀i,Measurable (f i)){M:ℝ≥0∞}(hM:∀i x,f i x≤M)(hMt:M≠⊤){p:ℝ}(hp:1<p):
    (∫⁻x,(vectorPosSq (fun i=>positiveHeat (t i) (f i)) x)^(p/2))≤
      positiveHeatVectorC p*(∫⁻x,(vectorPosSq f x)^(p/2)):=by
  unfold positiveHeatVectorC
  split_ifs with h h'
  · exact actual_positive_heat_vector_above_two t ht f hf hM hMt (by linarith)
  · exact actual_positive_heat_vector_below_two t ht f hf hM hMt hp h'
  · have he:p=2:=by linarith
    subst p
    norm_num
    unfold vectorPosSq
    rw [lintegral_finset_sum _ (fun i _=>(positiveHeat_measurable _ (hf i)).pow_const (2:ℕ)),
      lintegral_finset_sum _ (fun i _=>(hf i).pow_const (2:ℕ))]
    apply Finset.sum_le_sum
    intro i hi
    exact (lintegral_mono (positiveHeat_square (t i) (hf i))).trans_eq (positiveHeat_mass (t i) ((hf i).pow_const (2:ℕ)))
end
end R324
