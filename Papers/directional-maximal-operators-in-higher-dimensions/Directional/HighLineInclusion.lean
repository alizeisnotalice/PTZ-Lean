import Directional.LowLineKernel
import Directional.InverseShiftConvolution
namespace Directional
open MeasureTheory Set Filter Real Finset Complex R324
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform SchwartzMap RealInnerProductSpace ContDiff ComplexConjugate
noncomputable section
set_option maxHeartbeats 2800000
variable {n:ℕ}
def allNonemptyPairs (n:ℕ):Finset (Finset (CoordinatePair (n+1))):=Finset.univ.erase ∅
def inclusionSign (Γ:Finset (CoordinatePair (n+1))):ℂ:=-(-1:ℂ)^Γ.card
lemma inclusionSign_norm (Γ:Finset (CoordinatePair (n+1))):‖inclusionSign Γ‖=1:=by
  simp [inclusionSign]
lemma highLineSymbol_inclusion (r:PosRadius)(u:DSpace n)(hu:∀i,0<u i)(ξ:DSpace n)
    (l:CoordinatePair (n+1)→ℤ)
    (hl:∀s,(2:ℝ)^(l s)<u s.val.2/u s.val.1 ∧ u s.val.2/u s.val.1≤(2:ℝ)^(l s+1)):
    highLineSymbol r u hu ξ=
      ∑Γ∈allNonemptyPairs n,inclusionSign Γ*highLineSymbol r u hu ξ*ratioProduct (Nat.succ_pos n) Γ (fun s=>l s) ξ:=by
  let H:=highLineSymbol r u hu ξ
  let a:=fun s:CoordinatePair (n+1)=>ratioFactor (Nat.succ_pos n) s (l s) ξ
  by_cases h:H=0
  · simp [H] at h
    simp [h]
  obtain ⟨s,hs⟩:=highLineSymbol_detect r u hu ξ l hl h
  have Z:∏s,(1-a s)=0:=Finset.prod_eq_zero (Finset.mem_univ s) (by change 1-ratioFactor _ _ _ _=0;rw [hs,sub_self])
  have he:∑Γ:Finset (CoordinatePair (n+1)),(-1:ℂ)^Γ.card*∏s∈Γ,a s=0:=by
    have h:=Finset.prod_sub (fun _:CoordinatePair (n+1)=> (1:ℂ)) a Finset.univ
    simp only [Finset.prod_const_one,mul_one,Finset.powerset_univ] at h
    rw [Z] at h
    exact h.symm
  rw [←Finset.sum_erase_add _ _ (Finset.mem_univ (∅:Finset (CoordinatePair (n+1))))] at he
  simp only [Finset.card_empty,pow_zero,Finset.prod_empty,mul_one] at he
  have H1:∑Γ∈allNonemptyPairs n,inclusionSign Γ*ratioProduct (Nat.succ_pos n) Γ (fun s=>l s) ξ=1:=by
    unfold allNonemptyPairs inclusionSign ratioProduct
    have hAttach:∀Γ:Finset (CoordinatePair (n+1)),(∏s:Γ,a s)=(∏s∈Γ,a s):=fun Γ=>by
      rw [Finset.univ_eq_attach,Finset.prod_attach Γ a]
    change (∑Γ∈(Finset.univ.erase (∅:Finset (CoordinatePair (n+1)))),-(-1:ℂ)^Γ.card*∏s:Γ,a s)=1
    simp_rw [hAttach,neg_mul,Finset.sum_neg_distrib]
    linear_combination -he
  change H=_
  calc
    H=H*1:=by ring
    _=H*(∑Γ∈allNonemptyPairs n,inclusionSign Γ*ratioProduct (Nat.succ_pos n) Γ (fun s=>l s) ξ):=by rw [H1]
    _=_:=by rw [Finset.mul_sum];exact Finset.sum_congr rfl (fun Γ _=>by ring)

lemma rectShiftMultiplier (r:Fin (n+1)→PosRadius)(K:SchwartzMap (DSpace n) ℂ)(ξ:DSpace n):
    shiftMultiplier volume (K:DSpace n→ℂ) (diagonalShift r) ξ=𝓕 (K:DSpace n→ℂ) (diagonalShift r ξ):=by
  rw [shiftMultiplier,Real.fourierIntegral_eq']
  apply integral_congr_ae
  filter_upwards with z
  rw [diagonalShift_inner,smul_eq_mul,mul_comm]

lemma smoothLine_inverse (r:PosRadius)(u:DSpace n){g:DSpace n→ℂ}(hmg:Measurable g)(hg:Integrable g)(x:DSpace n):
    smoothLine r u (𝓕⁻ g) x=𝓕⁻ (fun ξ=>smoothLineSymbol r u ξ*g ξ) x:=by
  unfold smoothLine axisSchwartzConv
  rw [shiftConvolution_inverse_fourier _ (z:=fun s:ℝ=>(r.val*s)•u) lineMajorant.continuous.measurable lineMajorant.integrable
    ((measurable_id.const_mul r.val).smul_const u) hmg hg]
  simp_rw [lineMajorant_symbol,smoothLineSymbol]
lemma lowLine_inverse (r:PosRadius)(u:DSpace n)(hu:∀i,0<u i){g:DSpace n→ℂ}
    (hmg:Measurable g)(hg:Integrable g)(x:DSpace n):
    lowLine r u hu (𝓕⁻ g) x=𝓕⁻ (fun ξ=>lowLineSymbol (diagonalShift (coordRadius r u hu) ξ)*g ξ) x:=by
  unfold lowLine rectSchwartzConv
  rw [shiftConvolution_inverse_fourier _ (lowLineKernel n).continuous.measurable (lowLineKernel n).integrable
    (diagonalShift_measurable _) hmg hg]
  simp_rw [rectShiftMultiplier,lowLineKernel,schwartzInv_fourier,smoothCompactSchwartz_apply]
lemma smoothLineSymbol_bound (r:PosRadius)(u ξ:DSpace n):
    ‖smoothLineSymbol r u ξ‖≤∫t:ℝ,‖lineMajorant t‖:=
  VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
lemma lowLineSymbol_bound (r:PosRadius)(u:DSpace n)(hu:∀i,0<u i)(ξ:DSpace n):
    ‖lowLineSymbol (diagonalShift (coordRadius r u hu) ξ)‖≤∫t:ℝ,‖lineMajorant t‖:=by
  rw [lowLineSymbol_scaled,norm_mul,norm_prod]
  have H:∏i:Fin (n+1),‖(wideOuterBump (r.val*u i*ξ i):ℂ)‖≤1:=by
    refine (Finset.prod_le_prod (g:=fun _:Fin (n+1)=>(1:ℝ)) (fun _ _=>norm_nonneg _) (fun i _=>?_)).trans_eq (by simp)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg wideOuterBump.nonneg]
    exact wideOuterBump.le_one
  exact (mul_le_mul H (smoothLineSymbol_bound r u ξ) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
lemma highLine_inverse (r:PosRadius)(u:DSpace n)(hu:∀i,0<u i){g:DSpace n→ℂ}
    (hmg:Measurable g)(hg:Integrable g)(x:DSpace n):
    highLine r u hu (𝓕⁻ g) x=𝓕⁻ (fun ξ=>highLineSymbol r u hu ξ*g ξ) x:=by
  unfold highLine
  rw [smoothLine_inverse r u hmg hg,lowLine_inverse r u hu hmg hg]
  simp_rw [Real.fourierIntegralInv_eq',smul_eq_mul,highLineSymbol,sub_mul,mul_sub]
  rw [integral_sub]
  · have hc:Continuous (smoothLineSymbol r u):=by
      unfold smoothLineSymbol
      exact (actualSchwartzFourier lineMajorant).continuous.comp (by fun_prop)
    have hI:=hg.bdd_mul hc.measurable.aestronglyMeasurable ⟨_,smoothLineSymbol_bound r u⟩
    apply hI.bdd_mul
    · exact (by fun_prop:Continuous (fun ξ:DSpace n=>cexp (↑(2*π*⟪ξ,x⟫)*I))).aestronglyMeasurable
    · exact ⟨1,fun ξ=>by rw [Complex.norm_exp];simp⟩
  · have hI:=hg.bdd_mul ((lowLineSymbol_smooth.continuous.measurable.comp (diagonalShift_measurable _))).aestronglyMeasurable ⟨_,lowLineSymbol_bound r u hu⟩
    apply hI.bdd_mul
    · exact (by fun_prop:Continuous (fun ξ:DSpace n=>cexp (↑(2*π*⟪ξ,x⟫)*I))).aestronglyMeasurable
    · exact ⟨1,fun ξ=>by rw [Complex.norm_exp];simp⟩

end
end Directional
