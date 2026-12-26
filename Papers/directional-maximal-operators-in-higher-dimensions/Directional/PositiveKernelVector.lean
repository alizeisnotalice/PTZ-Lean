import Directional.GenericLpDual
namespace Directional
open MeasureTheory Set Filter Real Finset R324
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2300000
variable {V:Type*}[NormedAddCommGroup V][NormedSpace ℝ V][FiniteDimensional ℝ V]
    [MeasureSpace V][BorelSpace V][IsFiniteMeasureOnCompacts (volume:Measure V)]
variable {I:Type*}[Fintype I]

/-- Receiver for concrete symmetric positive probability convolutions.
All fields below are literal averaging, pairing and scalar-max bounds;
there is no vector multiplier or target-energy field. -/
structure PositiveKernelFamily (I V:Type*)[Fintype I][MeasurableSpace V][MeasureSpace V] where
  T:I → (V → ℝ≥0∞) → V → ℝ≥0∞
  M:(V → ℝ≥0∞) → V → ℝ≥0∞
  C:ℝ → ℝ≥0∞
  measurable_T:∀i {f},Measurable f → Measurable (T i f)
  measurable_M:∀{f},Measurable f → Measurable (M f)
  bounded_T:∀i {f}{b:ℝ≥0∞},(∀x,f x ≤ b) → ∀x,T i f x ≤ b
  square_T:∀i {f},Measurable f → ∀x,(T i f x)^2 ≤ T i (fun x=> (f x)^2) x
  T_pair:∀i {f g},Measurable f → Measurable g → (∫⁻x,T i f x*g x)=(∫⁻x,f x*T i g x)
  T_le_M:∀i {f},Measurable f → ∀x,T i f x ≤ M f x
  strong_M:∀{r:ℝ},1 < r → ∀{f},Measurable f → (∫⁻x,(M f x)^r) ≤ C r*(∫⁻x,(f x)^r)
  finite_C:∀{r:ℝ},1 < r → C r≠⊤

namespace PositiveKernelFamily
variable (P:PositiveKernelFamily I V)

lemma weightedPayment (f:I → V → ℝ≥0∞)(hf:∀i,Measurable (f i)){h:V → ℝ}(hm:Measurable h):
    (∫⁻x,genericVectorSq (fun i=> P.T i (f i)) x*ENNReal.ofReal (h x)) ≤ 
      ∫⁻x,genericVectorSq f x*P.M (fun x=> ENNReal.ofReal (h x)) x:=by
  let H:=fun x=> ENNReal.ofReal (h x)
  let M:=P.M H
  have hmH:Measurable H:=hm.ennreal_ofReal
  have hmM:Measurable M:=P.measurable_M hmH
  have hmT:∀i,Measurable (P.T i (f i)):=fun i=> P.measurable_T i (hf i)
  have hPay:∀i,(∫⁻x,(P.T i (f i) x)^2*H x) ≤ ∫⁻x,(f i x)^2*M x:=by
    intro i
    refine (lintegral_mono (fun x=> mul_le_mul_right' (P.square_T i (hf i) x) _)).trans ?_
    rw [P.T_pair i ((hf i).pow_const (2:ℕ)) hmH]
    exact lintegral_mono fun x=> mul_le_mul_left' (P.T_le_M i hmH x) _
  unfold genericVectorSq
  simp_rw [Finset.sum_mul]
  rw [lintegral_finset_sum _ (fun i _=> ((hmT i).pow_const (2:ℕ)).mul hmH),
    lintegral_finset_sum _ (fun i _=> ((hf i).pow_const (2:ℕ)).mul hmM)]
  exact Finset.sum_le_sum (fun i _=> hPay i)

theorem vectorAboveTwo (f:I → V → ℝ≥0∞)(hf:∀i,Measurable (f i)){B:ℝ≥0∞}
    (hB:∀i x,f i x ≤ B)(hBt:B≠⊤){q:ℝ}(hq:1 < q):
    (∫⁻x,(genericVectorSq (fun i=> P.T i (f i)) x)^q) ≤ 
      (P.C (q/(q-1)))^(q-1)*(∫⁻x,(genericVectorSq f x)^q):=by
  let s:=q/(q-1)
  let C:ℝ≥0∞:=(P.C s)^(1/s)
  let G:=genericVectorSq f
  let T:=fun i=> P.T i (f i)
  let F:=genericVectorSq T
  let D:=C*(∫⁻x,(G x)^q)^(1/q)
  have hs:1 < s:=(lt_div_iff₀ (by linarith:0 < q-1)).2 (by linarith)
  have hmT:∀i,Measurable (T i):=fun i=> P.measurable_T i (hf i)
  have hmF:=genericVectorSq_measurable hmT
  have hmG:=genericVectorSq_measurable hf
  let A:ℝ≥0∞:=(Fintype.card I:ℝ≥0∞)*B^2
  have hA:A≠⊤:=ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.pow_ne_top hBt)
  have hFb:∀x,F x ≤ A:=fun x=> genericVectorSq_le_bound (fun i x=> P.bounded_T i (hB i) x) x
  have hTest:∀h:V → ℝ,Measurable h → Integrable h volume → (∀x,0 ≤ h x) → (∃M:ℝ,∀x,h x ≤ M) → 
      (∫⁻x,F x*ENNReal.ofReal (h x)) ≤ D*(∫⁻x,ENNReal.ofReal ((h x)^s))^(1/s):=by
    intro h hm hi h0 hBound
    refine (P.weightedPayment f hf hm).trans ?_
    let K:=P.M (fun x=> ENNReal.ofReal (h x))
    have hmK:Measurable K:=P.measurable_M hm.ennreal_ofReal
    have hHold:=ENNReal.lintegral_mul_le_Lp_mul_Lq volume (Real.HolderConjugate.conjExponent hq) hmG.aemeasurable hmK.aemeasurable
    have hK:=P.strong_M hs hm.ennreal_ofReal
    simp_rw [ENNReal.ofReal_rpow_of_nonneg (h0 _) (by linarith:0 ≤ s)] at hK
    have hK':(∫⁻x,(K x)^s)^(1/s) ≤ (P.C s*(∫⁻x,ENNReal.ofReal ((h x)^s)))^(1/s):=ENNReal.rpow_le_rpow hK (by positivity)
    refine (hHold.trans (mul_le_mul_left' hK' _)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    unfold D C
    ring
  have hh:=generic_positive_dual_moment hmF hA hFb hq D hTest
  refine hh.trans_eq ?_
  unfold D C
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith),←ENNReal.rpow_mul,←ENNReal.rpow_mul,
    show 1/q*q=1 by field_simp [ne_of_gt (by linarith:0 < q)],ENNReal.rpow_one]
  congr 2
  unfold s
  field_simp [ne_of_gt (by linarith:0 < q),ne_of_gt (by linarith:0 < q-1)]  <;>  ring

theorem vectorBelowTwo (f:I → V → ℝ≥0∞)(hf:∀i,Measurable (f i)){B:ℝ≥0∞}
    (hB:∀i x,f i x ≤ B)(hBt:B≠⊤){p:ℝ}(hp:1 < p)(hp2:p < 2):
    (∫⁻x,(genericVectorSq (fun i=> P.T i (f i)) x)^(p/2)) ≤ 
      (P.C ((p/(p-1)/2)/(p/(p-1)/2-1)))^((p/(p-1)/2-1)*(p-1))*(∫⁻x,(genericVectorSq f x)^(p/2)):=by
  let s:=p/(p-1)
  have hs:2 < s:=(lt_div_iff₀ (by linarith:0 < p-1)).2 (by linarith)
  let q:=s/2
  have hq:1 < q:=by unfold q;linarith
  let C:ℝ≥0∞:=(P.C (q/(q-1)))^(q-1)
  let T:=fun i=> P.T i (f i)
  have hmT:∀i,Measurable (T i):=fun i=> P.measurable_T i (hf i)
  let D:=C^(1/s)*(∫⁻x,(genericVectorSq f x)^(p/2))^(1/p)
  have hTest:∀g:I → V → ℝ≥0∞,(∀i,Measurable (g i)) → (∃A:ℝ≥0∞,A≠⊤∧∀i x,g i x ≤ A) → 
      (∫⁻x,∑i,T i x*g i x) ≤ D*(∫⁻x,(genericVectorSq g x)^(s/2))^(1/s):=by
    intro g hg hBg
    obtain ⟨A,hA,hBA⟩:=hBg
    let L:=fun i=> P.T i (g i)
    have hmL:∀i,Measurable (L i):=fun i=> P.measurable_T i (hg i)
    have hSwap:(∫⁻x,∑i,T i x*g i x)=∫⁻x,∑i,f i x*L i x:=by
      rw [lintegral_finset_sum _ (fun i _=> (hmT i).mul (hg i)),lintegral_finset_sum _ (fun i _=> (hf i).mul (hmL i))]
      exact Finset.sum_congr rfl (fun i _=> P.T_pair i (hf i) (hg i))
    rw [hSwap]
    refine (lintegral_mono (genericVectorSq_cauchy f L)).trans ?_
    let F:=fun x=> (genericVectorSq f x)^(1/2:ℝ)
    let G:=fun x=> (genericVectorSq L x)^(1/2:ℝ)
    have hmF:Measurable F:=(genericVectorSq_measurable hf).pow_const _
    have hmG:Measurable G:=(genericVectorSq_measurable hmL).pow_const _
    have hh:=ENNReal.lintegral_mul_le_Lp_mul_Lq volume (Real.HolderConjugate.conjExponent hp) hmF.aemeasurable hmG.aemeasurable
    change (∫⁻x,F x*G x) ≤ (∫⁻x,(F x)^p)^(1/p)*(∫⁻x,(G x)^s)^(1/s) at hh
    unfold F G at hh
    simp_rw [←ENNReal.rpow_mul,show (1/2:ℝ)*p=p/2 by ring,show (1/2:ℝ)*s=s/2 by ring] at hh
    have hL:=P.vectorAboveTwo g hg hBA hA hq
    have hL':(∫⁻x,(genericVectorSq L x)^(s/2))^(1/s) ≤ (C*(∫⁻x,(genericVectorSq g x)^(s/2)))^(1/s):=
      ENNReal.rpow_le_rpow hL (by positivity)
    refine (hh.trans (mul_le_mul_left' hL' _)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    unfold D
    ring
  have h:=generic_positive_vector_dual hmT hBt (fun i x=> P.bounded_T i (hB i) x) hp D hTest
  refine h.trans_eq ?_
  unfold D C
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith)]
  simp_rw [←ENNReal.rpow_mul]
  rw [show (1/p)*p=1 by field_simp [ne_of_gt (by linarith:0 < p)],ENNReal.rpow_one]
  congr 2
  unfold q s
  have h0:p≠0:=by linarith
  have h1:p-1≠0:=by linarith
  field_simp [h0,h1]  <;>  ring

def vectorC (p:ℝ):ℝ≥0∞:=
  if 2 < p then (P.C ((p/2)/(p/2-1)))^(p/2-1)
  else if p < 2 then (P.C ((p/(p-1)/2)/(p/(p-1)/2-1)))^((p/(p-1)/2-1)*(p-1))
  else 1

lemma vectorC_finite {p:ℝ}(hp:1 < p):P.vectorC p≠⊤:=by
  unfold vectorC
  split_ifs with h h'
  · exact ENNReal.rpow_ne_top_of_nonneg (by linarith) (P.finite_C ((lt_div_iff₀ (by linarith:0 < p/2-1)).2 (by linarith)))
  · have hs:2 < p/(p-1):=(lt_div_iff₀ (by linarith:0 < p-1)).2 (by linarith)
    exact ENNReal.rpow_ne_top_of_nonneg (mul_nonneg (by linarith) (by linarith))
      (P.finite_C ((lt_div_iff₀ (by linarith:0 < p/(p-1)/2-1)).2 (by linarith)))
  · exact ENNReal.one_ne_top

theorem vector_all_p (f:I → V → ℝ≥0∞)(hf:∀i,Measurable (f i)){B:ℝ≥0∞}
    (hB:∀i x,f i x ≤ B)(hBt:B≠⊤){p:ℝ}(hp:1 < p):
    (∫⁻x,(genericVectorSq (fun i=> P.T i (f i)) x)^(p/2)) ≤ 
      P.vectorC p*(∫⁻x,(genericVectorSq f x)^(p/2)):=by
  unfold vectorC
  split_ifs with h h'
  · exact P.vectorAboveTwo f hf hB hBt (by linarith)
  · exact P.vectorBelowTwo f hf hB hBt hp h'
  have he:p=2:=by linarith
  subst p
  simp only [div_self (by norm_num: (2:ℝ)≠0),ENNReal.rpow_one,one_mul,genericVectorSq]
  rw [lintegral_finset_sum _ (fun i _=> ((P.measurable_T i (hf i)).pow_const (2:ℕ))),
    lintegral_finset_sum _ (fun i _=> ((hf i).pow_const (2:ℕ)))]
  apply Finset.sum_le_sum
  intro i hi
  refine (lintegral_mono (P.square_T i (hf i))).trans ?_
  have hE:∫⁻x,P.T i (fun x=> (f i x)^2) x=∫⁻x,(f i x)^2*P.T i (fun _=> 1) x:=by
    simpa only [mul_one] using P.T_pair i ((hf i).pow_const (2:ℕ)) (measurable_const (a:=(1:ℝ≥0∞)))
  rw [hE]
  exact lintegral_mono fun x=> (mul_le_mul_left' (P.bounded_T i (fun _=> le_rfl) x) _).trans_eq (mul_one _)

end PositiveKernelFamily
end
end Directional
