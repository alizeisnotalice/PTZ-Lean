import R324.ActualPositiveAnnulusTransport
import R324.ActualPositiveDualLp
namespace R324
open MeasureTheory Set Filter Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3500000
variable {I:Type*}[Fintype I]
def vectorSq (f:I→Plane→ℂ)(x:Plane):ℝ≥0∞:=∑i,ENNReal.ofReal (‖f i x‖^2)
lemma vectorSq_measurable {f:I→Plane→ℂ}(hf:∀i,Measurable (f i)):Measurable (vectorSq f):=
  Finset.measurable_sum _ (fun i _=>((hf i).norm.pow_const 2).ennreal_ofReal)
lemma actual_vector_positive_payment {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (r:I→ℝ)(f:I→Plane→ℂ)(hf:∀i,Measurable (f i)){h:Plane→ℝ}(hm:Measurable h):
    (∫⁻x,vectorSq (fun i=>actualAnnulusAt K (r i) (f i)) x*ENNReal.ofReal (h x))≤
      angularMass K*(∫⁻x,vectorSq f x*angularDirectionalMax K r h x):=by
  let W:=angularMass K
  let t:=fun i=>actualAnnulusAt K (r i) (f i)
  let G:=fun i x=>ENNReal.ofReal (‖f i x‖^2)
  let A:=angularDirectionalMax K r h
  let H:=fun x=>ENNReal.ofReal (h x)
  have hmG:∀i,Measurable (G i):=fun i=>((hf i).norm.pow_const 2).ennreal_ofReal
  have hmt:∀i,Measurable (t i):=fun i=>actualAnnulusAt_measurable hmK hK _ (hf i)
  have hmA:Measurable A:=angularDirectionalMax_measurable hmK hK r hm
  have hmH:Measurable H:=hm.ennreal_ofReal
  have hPay:∀i,(∫⁻x,ENNReal.ofReal (‖t i x‖^2)*H x)≤W*(∫⁻x,G i x*A x):=by
    intro i
    have hPt:∀x,ENNReal.ofReal (‖t i x‖^2)*H x≤W*(positiveAnnulus K (r i) (G i) x*H x):=fun x=>
      (mul_le_mul_right' (actualAnnulusAt_square_majorize hmK hK (r i) (hf i) x) _).trans_eq (by ring)
    refine (lintegral_mono hPt).trans ?_
    rw [lintegral_const_mul _ ((positiveAnnulus_measurable hmK hK (r i) (hmG i)).mul hmH)]
    unfold H
    rw [actual_positiveAnnulus_pair hmK hK (r i) (hmG i) hm]
    exact mul_le_mul_left' (lintegral_mono fun x=>mul_le_mul_left' (positiveAnnulus_adjoint_le_max hmK hK r i hm x) _) _
  change (∫⁻x,vectorSq t x*H x)≤W*(∫⁻x,vectorSq f x*A x)
  unfold vectorSq
  simp_rw [Finset.sum_mul]
  rw [lintegral_finset_sum _ (fun i _=>(((hmt i).norm.pow_const 2).ennreal_ofReal.mul hmH)),
    lintegral_finset_sum _ (fun i _=>(hmG i).mul hmA)]
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _=>hPay i

def vectorAnnularHighC (K:Circle→ℂ)(r:ℝ):ℝ≥0∞:=
  (angularMass K)^2*6*(realCenteredStrongC (r/(r-1)))^(1/(r/(r-1)))

/-- Genuine finite vector ℓ² annular convolution for all p>2, uniform
in the radii and cardinality. Proof: positive directional test adjoint,
true one-dimensional centered strong type and Hölder duality. -/
theorem actual_annular_vector_above_two {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (r:I→ℝ)(hr:∀i,0<r i)(f:I→Plane→ℂ)(hf:∀i,Measurable (f i)){M q:ℝ}
    (hM:∀i x,‖f i x‖≤M)(hM0:0≤M)(hq:1<q):
    (∫⁻x,(vectorSq (fun i=>actualAnnulusAt K (r i) (f i)) x)^q)≤
      (vectorAnnularHighC K q)^q*(∫⁻x,(vectorSq f x)^q):=by
  let W:=angularMass K
  let s:=q/(q-1)
  let C:=vectorAnnularHighC K q
  let T:=fun i=>actualAnnulusAt K (r i) (f i)
  let F:=vectorSq T
  let G:=vectorSq f
  let D:=C*(∫⁻x,(G x)^q)^(1/q)
  have hs:1<s:=(lt_div_iff₀ (by linarith:0<q-1)).2 (by linarith)
  have hmt:∀i,Measurable (T i):=fun i=>actualAnnulusAt_measurable hmK hK _ (hf i)
  have hmF:Measurable F:=vectorSq_measurable hmt
  have hmG:Measurable G:=vectorSq_measurable hf
  let B:ℝ≥0∞:=(Fintype.card I:ℝ≥0∞)*W^2*ENNReal.ofReal (M^2)
  have hW:W≠⊤:=angularMass_ne_top hK
  have hB:B≠⊤:=ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top hW)) ENNReal.ofReal_ne_top
  have hFb:∀x,F x≤B:=by
    intro x
    have hi:∀i,ENNReal.ofReal (‖T i x‖^2)≤W^2*ENNReal.ofReal (M^2):=by
      intro i
      refine (actualAnnulusAt_square_majorize hmK hK (r i) (hf i) x).trans ?_
      unfold positiveAnnulus
      have hPt:∀p:Circle×ℝ,ENNReal.ofReal (‖f i (x-annulusShift (r i) p)‖^2)≤ENNReal.ofReal (M^2):=
        fun p=>ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hM i _) _)
      refine (mul_le_mul_left' (lintegral_mono hPt) W).trans_eq ?_
      rw [lintegral_const,annularAbsMeasure_mass hmK hK]
      ring
    unfold F vectorSq
    refine (Finset.sum_le_sum (fun i _=>hi i)).trans_eq ?_
    unfold B
    simp [nsmul_eq_mul,mul_assoc]
  have hTest:∀(h:Plane→ℝ),Measurable h→Integrable h volume→(∀x,0≤h x)→(∃M:ℝ,∀x,h x≤M)→
      (∫⁻x,F x*ENNReal.ofReal (h x))≤D*(∫⁻x,ENNReal.ofReal ((h x)^s))^(1/s):=by
    intro h hm hi hn hBound
    obtain ⟨H,hH⟩:=hBound
    let A:=angularDirectionalMax K r h
    have hmA:Measurable A:=angularDirectionalMax_measurable hmK hK r hm
    have hPay:=actual_vector_positive_payment hmK hK r f hf hm
    refine hPay.trans ?_
    have hh:=ENNReal.lintegral_mul_le_Lp_mul_Lq volume (Real.HolderConjugate.conjExponent hq) hmG.aemeasurable hmA.aemeasurable
    have hA:=actual_angular_directional_max_Lp hmK hK r hr hm hi hn hH hs
    have hA':(∫⁻x,(A x)^s)^(1/s)≤(W^s*6^s*realCenteredStrongC s*(∫⁻x,ENNReal.ofReal ((h x)^s)))^(1/s):=
      ENNReal.rpow_le_rpow hA (by positivity)
    refine (mul_le_mul_left' (hh.trans (mul_le_mul_left' hA' _)) W).trans_eq ?_
    have hs0:0<s:=by linarith
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity:0≤1/s),←ENNReal.rpow_mul,
      show s*(1/s)=1 by field_simp,ENNReal.rpow_one]
    unfold D C vectorAnnularHighC W
    ring
  have hP:=actual_positive_dual_moment hmF hB hFb hq D hTest
  refine hP.trans_eq ?_
  unfold D
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith),←ENNReal.rpow_mul,one_div_mul_cancel (by linarith:q≠0),ENNReal.rpow_one]
end
end R324
