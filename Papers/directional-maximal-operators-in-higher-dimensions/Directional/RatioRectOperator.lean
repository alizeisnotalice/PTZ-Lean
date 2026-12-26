import Directional.RatioShapesFinite
import R324.ActualFourierParseval
namespace Directional
open MeasureTheory Set Filter Real Finset Complex R324
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform SchwartzMap RealInnerProductSpace ContDiff ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000
variable {n:ℕ}
lemma dyadicCutoff_bound (x:ℝ):‖dyadicCutoff x‖≤1:=by
  rw [dyadicCutoff,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [dyadicBump.nonneg (x:=x),dyadicBump.le_one (x:=2*x)],by linarith [dyadicBump.nonneg (x:=2*x),dyadicBump.le_one (x:=x)]⟩
abbrev DSpace (n:ℕ):=EVec (n+1)

def rectBuffer (j:Fin (n+1)→ℤ)(f:DSpace n→ℂ):DSpace n→ℂ:=
  tensorLP bufferAnnularSymbol id j f

def ratioRect (Γ:Finset (CoordinatePair (n+1)))(j:Fin (n+1)→ℤ)(l:Γ→ℤ)(f:DSpace n→ℂ):DSpace n→ℂ:=
  rectSchwartzConv (fun i=>dyadicRadius (j i)) (ratioShapeKernel (Nat.succ_pos n) Γ (ratioOffset Γ j l)) f

lemma ratioRect_fourier (Γ:Finset (CoordinatePair (n+1)))(j:Fin (n+1)→ℤ)(l:Γ→ℤ)
    {f:DSpace n→ℂ}(hf:Measurable f)(hfi:Integrable f)(ξ:DSpace n):
    𝓕 (ratioRect Γ j l f) ξ=
      ((∏i,dyadicCutoff ((2:ℝ)^(j i)*ξ i))*ratioProduct (Nat.succ_pos n) Γ l ξ)*𝓕 f ξ:=by
  unfold ratioRect
  rw [rectSchwartzConv_fourier _ _ hf hfi,ratioShapeKernel,schwartzInv_fourier]
  exact congrArg (·*𝓕 f ξ) (rectRatio_scaled (Nat.succ_pos n) Γ j l ξ)
lemma rectBuffer_fourier (j:Fin (n+1)→ℤ){f:DSpace n→ℂ}(hf:Measurable f)(hfi:Integrable f)(ξ:DSpace n):
    𝓕 (rectBuffer j f) ξ=(∏i,bufferCutoff ((2:ℝ)^(j i)*ξ i))*𝓕 f ξ:=
  tensorLP_fourier bufferAnnularSymbol id j hf hfi ξ
lemma ratioRect_buffer_symbol (Γ:Finset (CoordinatePair (n+1)))(j:Fin (n+1)→ℤ)(l:Γ→ℤ)(ξ:DSpace n):
    ((∏i,dyadicCutoff ((2:ℝ)^(j i)*ξ i))*ratioProduct (Nat.succ_pos n) Γ l ξ)*
      (∏i,bufferCutoff ((2:ℝ)^(j i)*ξ i))=
      (∏i,dyadicCutoff ((2:ℝ)^(j i)*ξ i))*ratioProduct (Nat.succ_pos n) Γ l ξ:=by
  rw [mul_right_comm,←Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl (fun i _=>basic_buffer_product _)
lemma rectBuffer_symbol_real (j:Fin (n+1)→ℤ)(ξ:DSpace n):
    conj (∏i,bufferCutoff ((2:ℝ)^(j i)*ξ i))=(∏i,bufferCutoff ((2:ℝ)^(j i)*ξ i)):=by
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i hi
  simp [bufferCutoff]
lemma ratioRect_integrable (Γ:Finset (CoordinatePair (n+1)))(j:Fin (n+1)→ℤ)(l:Γ→ℤ)
    {f:DSpace n→ℂ}(hf:Measurable f)(hfi:Integrable f):Integrable (ratioRect Γ j l f):=
  rectSchwartzConv_integrable _ _ hf hfi
lemma ratioRect_measurable (Γ:Finset (CoordinatePair (n+1)))(j:Fin (n+1)→ℤ)(l:Γ→ℤ)
    {f:DSpace n→ℂ}(hf:Measurable f):Measurable (ratioRect Γ j l f):=
  rectSchwartzConv_measurable _ _ hf
lemma ratioRect_continuous (Γ:Finset (CoordinatePair (n+1)))(j:Fin (n+1)→ℤ)(l:Γ→ℤ)
    {f:DSpace n→ℂ}(hf:Continuous f){M:ℝ}(hM:∀x,‖f x‖≤M):Continuous (ratioRect Γ j l f):=
  rectSchwartzConv_continuous _ _ hf hM

lemma ratioRect_fourier_integrable (Γ:Finset (CoordinatePair (n+1)))(j:Fin (n+1)→ℤ)(l:Γ→ℤ)
    {f:DSpace n→ℂ}(hf:Measurable f)(hfi:Integrable f)(hF:Integrable (𝓕 f)):
    Integrable (𝓕 (ratioRect Γ j l f)):=by
  have hM:∀ξ:DSpace n,‖(∏i,dyadicCutoff ((2:ℝ)^(j i)*ξ i))*ratioProduct (Nat.succ_pos n) Γ l ξ‖≤1:=by
    intro ξ
    rw [norm_mul,norm_prod]
    apply (mul_le_mul (Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun i _=>dyadicCutoff_bound _))
      (ratioProduct_bound _ _ _ _) (norm_nonneg _) (Finset.prod_nonneg fun _ _=>zero_le_one)).trans
    simp
  apply hF.norm.mono' (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner (ratioRect_integrable Γ j l hf hfi)).aestronglyMeasurable
  filter_upwards with ξ
  change ‖𝓕 (ratioRect Γ j l f) ξ‖≤‖𝓕 f ξ‖
  rw [ratioRect_fourier Γ j l hf hfi ξ,norm_mul]
  exact (mul_le_mul_of_nonneg_right (hM ξ) (norm_nonneg _)).trans_eq (one_mul _)

lemma ratioRect_buffer (Γ:Finset (CoordinatePair (n+1)))(j:Fin (n+1)→ℤ)(l:Γ→ℤ)
    {f:DSpace n→ℂ}(hf:Continuous f)(hfi:Integrable f)(hF:Integrable (𝓕 f)){M:ℝ}(hM:∀x,‖f x‖≤M):
    ratioRect Γ j l (rectBuffer j f)=ratioRect Γ j l f:=by
  have hB:Continuous (rectBuffer j f):=tensorLP_continuous bufferAnnularSymbol id j hf hM
  have hBi:Integrable (rectBuffer j f):=tensorLP_integrable bufferAnnularSymbol id j hf.measurable hfi
  have hBM:∀x,‖rectBuffer j f x‖≤M*(∫s:ℝ,‖schwartzInv bufferAnnularSymbol.φ s‖)^(n+1):=tensorLP_bound bufferAnnularSymbol id j hf.measurable hM
  have hEq:𝓕 (ratioRect Γ j l (rectBuffer j f))=𝓕 (ratioRect Γ j l f):=by
    funext ξ
    rw [ratioRect_fourier Γ j l hB.measurable hBi,rectBuffer_fourier j hf.measurable hfi,
      ←mul_assoc,ratioRect_buffer_symbol,ratioRect_fourier Γ j l hf.measurable hfi]
  have hF' := ratioRect_fourier_integrable Γ j l hf.measurable hfi hF
  have hF'' :Integrable (𝓕 (ratioRect Γ j l (rectBuffer j f))) :=hEq.symm ▸ hF'
  rw [←(ratioRect_continuous Γ j l hB hBM).fourier_inversion (ratioRect_integrable Γ j l hB.measurable hBi) hF'',
    ←(ratioRect_continuous Γ j l hf hM).fourier_inversion (ratioRect_integrable Γ j l hf.measurable hfi) hF',hEq]

lemma ratioRect_pair_buffer (Γ:Finset (CoordinatePair (n+1)))(j:Fin (n+1)→ℤ)(l:Γ→ℤ)
    {f g:DSpace n→ℂ}(hf:Continuous f)(hfi:Integrable f)(hF:Integrable (𝓕 f)){M:ℝ}(hM:∀x,‖f x‖≤M)
    (hg:Measurable g)(hgi:Integrable g):
    (∫x,g x*conj (ratioRect Γ j l f x))=∫x,rectBuffer j g x*conj (ratioRect Γ j l f x):=by
  have hR:=ratioRect_integrable Γ j l hf.measurable hfi
  have hRF:=ratioRect_fourier_integrable Γ j l hf.measurable hfi hF
  have hRc:=ratioRect_continuous Γ j l hf hM
  have hgiB:Integrable (rectBuffer j g):=tensorLP_integrable bufferAnnularSymbol id j hg hgi
  rw [←actual_fourier_parseval_pair hgi hR hRF hRc,←actual_fourier_parseval_pair hgiB hR hRF hRc]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [rectBuffer_fourier j hg hgi,ratioRect_fourier Γ j l hf.measurable hfi,map_mul,map_mul]
  have he:=congrArg conj (ratioRect_buffer_symbol Γ j l ξ)
  simp only [map_mul,rectBuffer_symbol_real] at he
  let A:=conj (∏i,dyadicCutoff ((2:ℝ)^(j i)*ξ i))*conj (ratioProduct (Nat.succ_pos n) Γ l ξ)
  let B:=∏i,bufferCutoff ((2:ℝ)^(j i)*ξ i)
  change A*B=A at he
  change 𝓕 g ξ*(A*conj (𝓕 f ξ))=B*𝓕 g ξ*(A*conj (𝓕 f ξ))
  calc
    _=𝓕 g ξ*(A*B)*conj (𝓕 f ξ):=by rw [he];ring
    _=_:=by ring
end
end Directional
