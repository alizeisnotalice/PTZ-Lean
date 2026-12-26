import Directional.RatioBilinear
import Directional.RatioRectEnergy
namespace Directional
open MeasureTheory Set Filter Real Finset Complex R324
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform SchwartzMap RealInnerProductSpace ContDiff ComplexConjugate
noncomputable section
set_option maxHeartbeats 4000000
variable {n:ℕ}

def ratioRectSum (Γ:Finset (CoordinatePair (n+1)))(S:Finset ℤ)(l:Γ→ℤ)(f:DSpace n→ℂ)(x:DSpace n):ℂ:=
  ∑j:Fin (n+1)→S,ratioRect Γ (fun i=>(j i).val) l f x

def ratioSquareC (Γ:Finset (CoordinatePair (n+1)))(p:ℝ):ℝ≥0∞:=
  (rectFamilyC Γ p)^(1/p)*(smoothLPC bufferAnnularSymbol (p/(p-1)))^((n+1:ℕ))

lemma ratioRectSum_pair (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))(S:Finset ℤ)
    {f:DSpace n→ℂ}(hf:Continuous f)(hfi:Integrable f)(hF:Integrable (𝓕 f)){M:ℝ}(hM:∀x,‖f x‖≤M)
    (g:J→DSpace n→ℂ)(hg:∀l,BoundedData volume (g l)):
    (∫x,∑l:J,g l x*conj (ratioRectSum Γ S l f x))=
      ∫x,∑b:J×(Fin (n+1)→S),rectBuffer (fun i=>(b.2 i).val) (g b.1) x*
        conj (ratioRect Γ (fun i=>(b.2 i).val) b.1 f x):=by
  let I:=J×(Fin (n+1)→S)
  let j:=fun (b:I) i=>(b.2 i).val
  let H:=fun b:I=>ratioRect Γ (j b) b.1 f
  let G:=fun b:I=>rectBuffer (j b) (g b.1)
  have hi:∀b:I,Integrable (fun x=>g b.1 x*conj (H b x)):=by
    intro b
    have hI:=ratioRect_integrable Γ (j b) b.1 hf.measurable hfi
    have hIc:=Complex.conjCLE.toContinuousLinearMap.integrable_comp hI
    obtain ⟨hm,hi,N,hN,hBd⟩:=hg b.1
    simpa only [mul_comm] using hIc.bdd_mul hm.aestronglyMeasurable ⟨N,hBd⟩
  have hi':∀b:I,Integrable (fun x=>G b x*conj (H b x)):=by
    intro b
    have hI:=ratioRect_integrable Γ (j b) b.1 hf.measurable hfi
    have hIc:=Complex.conjCLE.toContinuousLinearMap.integrable_comp hI
    obtain ⟨hm,hi,N,hN,hBd⟩:=hg b.1
    have hmG:=tensorLP_measurable bufferAnnularSymbol id (j b) hm
    have hBG:=tensorLP_bound bufferAnnularSymbol id (j b) hm hBd
    simpa only [mul_comm] using hIc.bdd_mul hmG.aestronglyMeasurable ⟨_,hBG⟩
  have hEq:∀x:DSpace n,(∑l:J,g l x*conj (ratioRectSum Γ S l f x))=
      ∑b:I,g b.1 x*conj (H b x):=by
    intro x
    simp only [ratioRectSum,map_sum,Finset.mul_sum,H,j]
    exact (Fintype.sum_prod_type (fun b:I=>g b.1 x*conj (ratioRect Γ (j b) b.1 f x))).symm
  simp_rw [hEq]
  rw [integral_finset_sum _ (fun b _=>hi b),integral_finset_sum _ (fun b _=>hi' b)]
  exact Finset.sum_congr rfl (fun b _=>ratioRect_pair_buffer Γ (j b) b.1 hf hfi hF hM (hg b.1).1 (hg b.1).2.1)

/-- The actual finite dyadic-box square estimate, via exact Fourier
buffering, joint rectangle energy and measurable complex norming. -/
theorem ratioRectSum_square (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))(S:Finset ℤ)
    {f:DSpace n→ℂ}(hf:Continuous f)(hfi:Integrable f)(hF:Integrable (𝓕 f)){M:ℝ}(hM:∀x,‖f x‖≤M)
    {p:ℝ}(hp:1<p):
    (∫⁻x,(∑l:J,ENNReal.ofReal (‖ratioRectSum Γ S l f x‖^2))^(p/2)) ≤
      ((rectFamilyC Γ p)^(1/p)*((smoothLPC bufferAnnularSymbol (p/(p-1)))^(n+1))^(1/(p/(p-1)))*
        (∫⁻x,ENNReal.ofReal (‖f x‖^p))^(1/p))^p:=by
  let F:=fun l:J=>ratioRectSum Γ S l f
  let I:=J×(Fin (n+1)→S)
  let j:=fun (b:I) i=>(b.2 i).val
  let H:=fun b:I=>ratioRect Γ (j b) b.1 f
  have hmH:∀b,Measurable (H b):=fun b=>ratioRect_measurable Γ (j b) b.1 hf.measurable
  have hMH:∀b:I,∃N:ℝ,0≤N∧∀x,‖H b x‖≤N:=by
    intro b
    refine ⟨M*(∫z:DSpace n,‖ratioShapeKernel (Nat.succ_pos n) Γ (ratioOffset Γ (j b) b.1) z‖),?_,?_⟩
    · have hM0:0≤M:=(norm_nonneg (f 0)).trans (hM 0)
      positivity
    · exact fun x=>rectSchwartzConv_bound _ _ hf.measurable hM x
  let W:=fun b:I=>Classical.choose (hMH b)
  have hW:∀b,0≤W b∧∀x,‖H b x‖≤W b:=fun b=>Classical.choose_spec (hMH b)
  have hBF:∀l:J,∀x,‖F l x‖≤∑b:I,W b:=by
    intro l x
    unfold F ratioRectSum
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum (fun j _=> (hW (l,j)).2 x)).trans ?_
    rw [Fintype.sum_prod_type]
    exact Finset.single_le_sum (f:=fun l:J=>∑j:Fin (n+1)→S,W (l,j))
      (fun l _=>Finset.sum_nonneg fun j _=>(hW (l,j)).1) (Finset.mem_univ l)
  have hmF:∀l,Measurable (F l):=fun l=>Finset.univ.measurable_sum (fun j _=>ratioRect_measurable Γ _ l hf.measurable)
  apply generic_complex_vector_dual hmF (Finset.sum_nonneg (fun b _=>(hW b).1)) hBF hp
  intro g hg
  let q:=p/(p-1)
  have hq:1<q:=(lt_div_iff₀ (by linarith:0<p-1)).2 (by linarith)
  have hp0:0<p:=by linarith
  have hq0:0<q:=by linarith
  let G:=fun b:I=>rectBuffer (j b) (g b.1)
  have hmG:∀b,Measurable (G b):=fun b=>tensorLP_measurable bufferAnnularSymbol id (j b) (hg b.1).1
  have hEq:‖∫x,∑l:J,F l x*conj (g l x)‖=‖∫x,∑l:J,g l x*conj (F l x)‖:=by
    have hEq':(fun x=>∑l:J,F l x*conj (g l x))=(fun x=>conj (∑l:J,g l x*conj (F l x))):=by
      funext x
      simp only [map_sum,map_mul,Complex.conj_conj]
      apply Finset.sum_congr rfl
      intro l hl
      ring
    rw [hEq',integral_conj,norm_conj]
  rw [hEq,ratioRectSum_pair Γ J S hf hfi hF hM g hg]
  refine (complex_vector_pair_holder H G hmH hmG hp).trans ?_
  have hH:=ratioRect_joint_energy Γ J S hf hfi hF hM hp
  have hMG:∀l:J,∃N:ℝ,0≤N∧∀x,‖g l x‖≤N:=fun l=>(hg l).2.2
  let N:=fun l:J=>Classical.choose (hMG l)
  have hN:∀l,0≤N l∧∀x,‖g l x‖≤N l:=fun l=>Classical.choose_spec (hMG l)
  have hB:∀l:J,∀x,‖g l x‖≤∑l:J,N l:=fun l x=>(hN l).2 x |>.trans
    (Finset.single_le_sum (fun l _=>(hN l).1) (Finset.mem_univ l))
  have hG:=tensorLP_vector bufferAnnularSymbol (n+1) id S g (fun l=>(hg l).1) (fun l=>(hg l).2.1) hB hq
  have hGe:∀x,complexVecSq G x=∑j:Fin (n+1)→S,∑l:J,ENNReal.ofReal (‖tensorLP bufferAnnularSymbol id (fun i=>(j i).val) (g l) x‖^2):=by
    intro x
    rw [complexVecSq,Fintype.sum_prod_type,Finset.sum_comm]
    rfl
  let A:=∫⁻x,ENNReal.ofReal (‖f x‖^p)
  let B:=∫⁻x,(∑l:J,ENNReal.ofReal (‖g l x‖^2))^(q/2)
  have hH':(∫⁻x,complexVecSq H x^(p/2))≤rectFamilyC Γ p*A:=hH
  have hG':(∫⁻x,complexVecSq G x^(q/2))≤(smoothLPC bufferAnnularSymbol q)^(n+1)*B:=by
    simp_rw [hGe]
    exact hG
  refine (mul_le_mul' (ENNReal.rpow_le_rpow hH' (by positivity)) (ENNReal.rpow_le_rpow hG' (by positivity))).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  change _= _ * B^(1/q)
  ring
end
end Directional
