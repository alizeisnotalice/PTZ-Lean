import R324.ActualAnnulusVectorAboveTwo
import R324.ActualPositiveAnnulusPairGeneral
namespace R324
open MeasureTheory Set Filter Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3500000
variable {I:Type*}[Fintype I]
def vectorPosSq (f:I→Plane→ℝ≥0∞)(x:Plane):ℝ≥0∞:=∑i,(f i x)^2
lemma vectorPosSq_measurable {f:I→Plane→ℝ≥0∞}(hf:∀i,Measurable (f i)):Measurable (vectorPosSq f):=
  Finset.measurable_sum _ (fun i _=>(hf i).pow_const (2:ℕ))
lemma actual_vector_positive_full_payment {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (r:I→ℝ)(f:I→Plane→ℝ≥0∞)(hf:∀i,Measurable (f i)){h:Plane→ℝ}(hm:Measurable h):
    (∫⁻x,vectorPosSq (fun i=>positiveAnnulus K (r i) (f i)) x*ENNReal.ofReal (h x))≤
      angularMass K*(∫⁻x,vectorPosSq f x*angularDirectionalMax K r h x):=by
  let W:=angularMass K
  let t:=fun i=>positiveAnnulus K (r i) (f i)
  let G:=fun i x=>(f i x)^2
  let A:=angularDirectionalMax K r h
  let H:=fun x=>ENNReal.ofReal (h x)
  have hmG:∀i,Measurable (G i):=fun i=>(hf i).pow_const (2:ℕ)
  have hmt:∀i,Measurable (t i):=fun i=>positiveAnnulus_measurable hmK hK _ (hf i)
  have hmA:Measurable A:=angularDirectionalMax_measurable hmK hK r hm
  have hmH:Measurable H:=hm.ennreal_ofReal
  have hPay:∀i,(∫⁻x,(t i x)^2*H x)≤W*(∫⁻x,G i x*A x):=by
    intro i
    have hPt:∀x,(t i x)^2*H x≤W*(positiveAnnulus K (r i) (G i) x*H x):=fun x=>
      (mul_le_mul_right' (positiveAnnulus_square_majorize hmK hK (r i) (hf i) x) _).trans_eq (by ring)
    refine (lintegral_mono hPt).trans ?_
    rw [lintegral_const_mul _ ((positiveAnnulus_measurable hmK hK (r i) (hmG i)).mul hmH)]
    unfold H
    rw [actual_positiveAnnulus_pair hmK hK (r i) (hmG i) hm]
    exact mul_le_mul_left' (lintegral_mono fun x=>mul_le_mul_left' (positiveAnnulus_adjoint_le_max hmK hK r i hm x) _) _
  change (∫⁻x,vectorPosSq t x*H x)≤W*(∫⁻x,vectorPosSq f x*A x)
  unfold vectorPosSq
  simp_rw [Finset.sum_mul]
  rw [lintegral_finset_sum _ (fun i _=>(((hmt i).pow_const (2:ℕ)).mul hmH)),
    lintegral_finset_sum _ (fun i _=>(hmG i).mul hmA)]
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _=>hPay i

/-- Genuine finite vector ℓ² annular convolution for all p>2, uniform
in the radii and cardinality. Proof: positive directional test adjoint,
true one-dimensional centered strong type and Hölder duality. -/
theorem actual_positive_annular_vector_above_two {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (r:I→ℝ)(hr:∀i,0<r i)(f:I→Plane→ℝ≥0∞)(hf:∀i,Measurable (f i)){M:ℝ≥0∞}{q:ℝ}
    (hM:∀i x,f i x≤M)(hM0:M≠⊤)(hq:1<q):
    (∫⁻x,(vectorPosSq (fun i=>positiveAnnulus K (r i) (f i)) x)^q)≤
      (vectorAnnularHighC K q)^q*(∫⁻x,(vectorPosSq f x)^q):=by
  let W:=angularMass K
  let s:=q/(q-1)
  let C:=vectorAnnularHighC K q
  let T:=fun i=>positiveAnnulus K (r i) (f i)
  let F:=vectorPosSq T
  let G:=vectorPosSq f
  let D:=C*(∫⁻x,(G x)^q)^(1/q)
  have hs:1<s:=(lt_div_iff₀ (by linarith:0<q-1)).2 (by linarith)
  have hmt:∀i,Measurable (T i):=fun i=>positiveAnnulus_measurable hmK hK _ (hf i)
  have hmF:Measurable F:=vectorPosSq_measurable hmt
  have hmG:Measurable G:=vectorPosSq_measurable hf
  let B:ℝ≥0∞:=(Fintype.card I:ℝ≥0∞)*W^2*M^2
  have hW:W≠⊤:=angularMass_ne_top hK
  have hB:B≠⊤:=ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top hW)) (ENNReal.pow_ne_top hM0)
  have hFb:∀x,F x≤B:=by
    intro x
    have hi:∀i,(T i x)^2≤W^2*M^2:=by
      intro i
      refine (positiveAnnulus_square_majorize hmK hK (r i) (hf i) x).trans ?_
      exact (mul_le_mul_left' (positiveAnnulus_bound hmK hK (r i) (fun y=>pow_le_pow_left' (hM i y) 2) x) W).trans_eq (by ring)
    unfold F vectorPosSq
    refine (Finset.sum_le_sum (fun i _=>hi i)).trans_eq ?_
    unfold B
    simp [nsmul_eq_mul,mul_assoc]
  have hTest:∀(h:Plane→ℝ),Measurable h→Integrable h volume→(∀x,0≤h x)→(∃M:ℝ,∀x,h x≤M)→
      (∫⁻x,F x*ENNReal.ofReal (h x))≤D*(∫⁻x,ENNReal.ofReal ((h x)^s))^(1/s):=by
    intro h hm hi hn hBound
    obtain ⟨H,hH⟩:=hBound
    let A:=angularDirectionalMax K r h
    have hmA:Measurable A:=angularDirectionalMax_measurable hmK hK r hm
    have hPay:=actual_vector_positive_full_payment hmK hK r f hf hm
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
