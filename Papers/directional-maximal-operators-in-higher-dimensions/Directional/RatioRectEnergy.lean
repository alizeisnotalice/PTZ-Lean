import Directional.RatioRectOperator
namespace Directional
open MeasureTheory Set Filter Real Finset Complex R324
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform SchwartzMap RealInnerProductSpace ContDiff ComplexConjugate
noncomputable section
set_option maxHeartbeats 6000000
variable {n:ℕ}
def rectFamilyC (Γ:Finset (CoordinatePair (n+1)))(p:ℝ):ℝ≥0∞:=
  (ENNReal.ofReal (shapeEnvelope (Nat.succ_pos n) Γ)*(16:ℝ≥0∞)^(n+1))^p*
  (axisVectorC p)^(n+1)*(Fintype.card (ShapeIndex Γ):ℝ≥0∞)^(p/2)*
  (smoothLPC bufferAnnularSymbol p)^(n+1)

lemma rectBuffer_duplicate_energy (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))(S:Finset ℤ)
    (f:DSpace n→ℂ)(x:DSpace n):
    (∑b:J×(Fin (n+1)→S),ENNReal.ofReal (‖(if permittedOffsets Γ (ratioOffset Γ
      (fun i=>(b.2 i).val) b.1) then rectBuffer (fun i=>(b.2 i).val) f x else 0)‖^2)) ≤
      (Fintype.card (ShapeIndex Γ):ℝ≥0∞)*∑j:Fin (n+1)→S,ENNReal.ofReal (‖rectBuffer (fun i=>(j i).val) f x‖^2):=by
  rw [Fintype.sum_prod_type,Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  let jj:=fun i=>(j i).val
  let a:=ENNReal.ofReal (‖rectBuffer jj f x‖^2)
  have he:∀l:J,ENNReal.ofReal (‖(if permittedOffsets Γ (ratioOffset Γ jj l) then rectBuffer jj f x else 0)‖^2)=
      if permittedOffsets Γ (ratioOffset Γ jj l) then a else 0:=by
    intro l
    split_ifs <;> simp [a]
  change (∑l:J,ENNReal.ofReal (‖(if permittedOffsets Γ (ratioOffset Γ jj l) then rectBuffer jj f x else 0)‖^2))≤_
  simp_rw [he]
  rw [Finset.univ_eq_attach J,Finset.sum_attach J (fun l=>if permittedOffsets Γ (ratioOffset Γ jj l) then a else 0)]
  rw [←Finset.sum_filter]
  change ((activeLabels Γ J jj).sum (fun _=>a))≤_
  simp only [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_right' (by exact_mod_cast activeLabels_card Γ J jj) _

/-- Uniform joint rectangle energy, including exact finite active-shape
multiplicity, not dependent on the number of retained label cells. -/
theorem ratioRect_joint_energy (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))(S:Finset ℤ)
    {f:DSpace n→ℂ}(hf:Continuous f)(hfi:Integrable f)(hF:Integrable (𝓕 f)){M:ℝ}(hM:∀x,‖f x‖≤M)
    {p:ℝ}(hp:1<p):
    (∫⁻x,(∑b:J×(Fin (n+1)→S),ENNReal.ofReal (‖ratioRect Γ (fun i=>(b.2 i).val) b.1 f x‖^2))^(p/2)) ≤
     rectFamilyC Γ p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  let I:=J×(Fin (n+1)→S)
  let j:=fun b:I=>fun i=>(b.2 i).val
  let k:=fun b:I=>ratioShapeKernel (Nat.succ_pos n) Γ (ratioOffset Γ (j b) b.1)
  let g:I→DSpace n→ℂ:=fun b x=>if permittedOffsets Γ (ratioOffset Γ (j b) b.1) then rectBuffer (j b) f x else 0
  have hg:∀b,Measurable (g b):=by
    intro b
    by_cases h:permittedOffsets Γ (ratioOffset Γ (j b) b.1)
    · simpa [g,h,rectBuffer] using tensorLP_measurable bufferAnnularSymbol id (j b) hf.measurable
    · simp [g,h]
  have hM0:0≤M:=(norm_nonneg (f 0)).trans (hM 0)
  have hG:∀b x,‖g b x‖≤M*(∫s:ℝ,‖schwartzInv bufferAnnularSymbol.φ s‖)^(n+1):=by
    intro b x
    unfold g
    split_ifs with h
    · exact tensorLP_bound bufferAnnularSymbol id (j b) hf.measurable hM x
    · simp only [norm_zero]
      positivity
  have he:∀b:I,rectSchwartzConv (fun i=>dyadicRadius (j b i)) (k b) (g b)=ratioRect Γ (j b) b.1 f:=by
    intro b
    by_cases h:permittedOffsets Γ (ratioOffset Γ (j b) b.1)
    · have he:g b=rectBuffer (j b) f:=by funext x;simp [g,h]
      rw [he]
      exact ratioRect_buffer Γ (j b) b.1 hf hfi hF hM
    · have hz:k b=0:=ratioShapeKernel_zero _ _ _ h
      funext x
      unfold ratioRect
      change rectSchwartzConv _ (k b) (g b) x=rectSchwartzConv _ (k b) f x
      simp [hz,rectSchwartzConv,shiftConvolution]
  have H:=rectSchwartzConv_vector (fun (b:I) i=>dyadicRadius (j b i)) k (shapeEnvelope_pos _ _).le
    (fun b x=>shapeKernel_envelope _ _ _ x) g hg hG hp
  simp_rw [he] at H
  refine H.trans ?_
  have hDup:∀x:DSpace n,(∑b:I,ENNReal.ofReal (‖g b x‖^2))^(p/2)≤
      (Fintype.card (ShapeIndex Γ):ℝ≥0∞)^(p/2)*(∑j:Fin (n+1)→S,
        ENNReal.ofReal (‖rectBuffer (fun i=>(j i).val) f x‖^2))^(p/2):=by
    intro x
    exact (ENNReal.rpow_le_rpow (rectBuffer_duplicate_energy Γ J S f x) (by linarith)).trans_eq
      (ENNReal.mul_rpow_of_nonneg _ _ (by linarith))
  have hMeas:Measurable (fun x:DSpace n=>(∑j:Fin (n+1)→S,
        ENNReal.ofReal (‖rectBuffer (fun i=>(j i).val) f x‖^2))^(p/2)):=
    (Finset.univ.measurable_sum (fun j _=> ((tensorLP_measurable bufferAnnularSymbol id (fun i=>(j i).val) hf.measurable).norm.pow_const 2).ennreal_ofReal)).pow_const _
  refine (mul_le_mul_left' (lintegral_mono hDup) _).trans ?_
  rw [lintegral_const_mul _ hMeas]
  have hLP:=tensorLP_vector (I:=Unit) bufferAnnularSymbol (n+1) id S (fun _=>f)
    (fun _=>hf.measurable) (fun _=>hfi) (fun _=>hM) hp
  simp only [Fintype.sum_unique] at hLP
  have hpow:∀x:DSpace n,(ENNReal.ofReal (‖f x‖^2))^(p/2)=ENNReal.ofReal (‖f x‖^p):=by
    intro x
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by linarith:0≤p/2),←Real.rpow_natCast,←Real.rpow_mul (norm_nonneg _)]
    congr 2
    push_cast
    ring
  simp_rw [hpow] at hLP
  -- Only the RHS of hLP needs the last rewrite; recover the LP statement
  -- in its original square convention using the explicit scalar identity.
  have hL: (∫⁻x:DSpace n,(∑j:Fin (n+1)→S,ENNReal.ofReal (‖rectBuffer (fun i=>(j i).val) f x‖^2))^(p/2)) ≤
      (smoothLPC bufferAnnularSymbol p)^(n+1)*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=hLP
  refine (mul_le_mul_left' (mul_le_mul_left' hL _) _).trans_eq ?_
  unfold rectFamilyC
  ring
end
end Directional
