import Directional.LineMajorantFourier
import Directional.RatioShapesFinite
namespace Directional
open MeasureTheory Set Filter Real Finset Complex R324
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform SchwartzMap RealInnerProductSpace ContDiff ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000
variable {n:ℕ}
def lowLineSymbol (ξ:DSpace n):ℂ:=
  (∏i,(wideOuterBump (ξ i):ℂ))*𝓕 (lineMajorant:ℝ→ℂ) (∑i,ξ i)
lemma lowLineSymbol_smooth:ContDiff ℝ ∞ (@lowLineSymbol n):=by
  have hc (i:Fin (n+1)):ContDiff ℝ ∞ (fun ξ:DSpace n=>ξ i):=
    (PiLp.proj (𝕜:=ℝ) 2 (fun _:Fin (n+1)=>ℝ) i).contDiff
  unfold lowLineSymbol
  apply ContDiff.mul
  · exact contDiff_prod (fun i _=>(Complex.ofRealCLM.contDiff.comp wideOuterBump.contDiff).comp (hc i))
  · exact (actualSchwartzFourier lineMajorant).smooth'.comp (ContDiff.sum (fun i _=>hc i))
lemma lowLineSymbol_compact:HasCompactSupport (@lowLineSymbol n):=by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:DSpace n) (4*Real.sqrt (n+1)))
  intro ξ hξ
  have hp:∀i:Fin (n+1),|ξ i|≤4:=by
    intro i
    by_contra H
    have hZ:wideOuterBump (ξ i)=0:=wideOuterBump.zero_of_le_dist (by simpa [wideOuterBump,Real.dist_eq] using (lt_of_not_ge H).le)
    exact hξ (by unfold lowLineSymbol;rw [Finset.prod_eq_zero (Finset.mem_univ i) (show (wideOuterBump (ξ i):ℂ)=0 by simp [hZ]),zero_mul])
  rw [Metric.mem_closedBall,dist_zero_right,EuclideanSpace.norm_eq]
  change _ ≤ 4*√((n:ℝ)+1)
  have hS:∑i:Fin (n+1),‖ξ i‖^2≤16*(n+1:ℕ):=by
    calc
      _ ≤ ∑i:Fin (n+1),(16:ℝ):=Finset.sum_le_sum (fun i _=>by rw [Real.norm_eq_abs];nlinarith [hp i,abs_nonneg (ξ i)])
      _=_:=by simp [mul_comm]
  calc
    _≤√(16*(n+1:ℕ)):=Real.sqrt_le_sqrt hS
    _≤4*√((n:ℝ)+1):=by rw [Real.sqrt_mul (by norm_num:0≤(16:ℝ))];norm_num
def lowLineKernel (n:ℕ):SchwartzMap (DSpace n) ℂ:=
  schwartzInv (smoothCompactSchwartz lowLineSymbol lowLineSymbol_smooth lowLineSymbol_compact)

def coordRadius (r:PosRadius)(u:DSpace n)(hu:∀i,0<u i)(i:Fin (n+1)):PosRadius:=
  ⟨r.val*u i,mul_pos r.property (hu i)⟩
def lowLine (r:PosRadius)(u:DSpace n)(hu:∀i,0<u i)(f:DSpace n→ℂ):DSpace n→ℂ:=
  rectSchwartzConv (coordRadius r u hu) (lowLineKernel n) f
def smoothLine (r:PosRadius)(u:DSpace n)(f:DSpace n→ℂ):DSpace n→ℂ:=
  axisSchwartzConv r u lineMajorant f
def highLine (r:PosRadius)(u:DSpace n)(hu:∀i,0<u i)(f:DSpace n→ℂ)(x:DSpace n):ℂ:=
  smoothLine r u f x-lowLine r u hu f x
def smoothLineSymbol (r:PosRadius)(u ξ:DSpace n):ℂ:=
  𝓕 (lineMajorant:ℝ→ℂ) (r.val*⟪u,ξ⟫)
def highLineSymbol (r:PosRadius)(u:DSpace n)(hu:∀i,0<u i)(ξ:DSpace n):ℂ:=
  smoothLineSymbol r u ξ-lowLineSymbol (diagonalShift (coordRadius r u hu) ξ)

lemma lowLineSymbol_scaled (r:PosRadius)(u:DSpace n)(hu:∀i,0<u i)(ξ:DSpace n):
    lowLineSymbol (diagonalShift (coordRadius r u hu) ξ)=
      (∏i,(wideOuterBump (r.val*u i*ξ i):ℂ))*smoothLineSymbol r u ξ:=by
  unfold lowLineSymbol smoothLineSymbol
  simp_rw [diagonalShift_coord,coordRadius]
  congr 2
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply,conj_trivial,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

lemma highLineSymbol_detect (r:PosRadius)(u:DSpace n)(hu:∀i,0<u i)(ξ:DSpace n)
    (l:CoordinatePair (n+1)→ℤ)
    (hl:∀s,(2:ℝ)^(l s)<u s.val.2/u s.val.1 ∧ u s.val.2/u s.val.1≤(2:ℝ)^(l s+1))
    (hH:highLineSymbol r u hu ξ≠0):∃s,ratioFactor (Nat.succ_pos n) s (l s) ξ=1:=by
  let z:=fun i:Fin (n+1)=>r.val*u i*ξ i
  have hs:|∑i,z i|≤1:=by
    have hNZ:smoothLineSymbol r u ξ≠0:=by
      intro hZ
      exact hH (by unfold highLineSymbol;rw [lowLineSymbol_scaled,hZ,mul_zero,sub_zero])
    have hG:|r.val*⟪u,ξ⟫|<1/8:=lt_of_not_ge (fun h=>hNZ (lineMajorant_fourier_compact h))
    have he:∑i,z i=r.val*⟪u,ξ⟫:=by
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply,conj_trivial,Finset.mul_sum,z]
      exact Finset.sum_congr rfl (fun i _=>by ring)
    rw [he]
    linarith
  have hMax:∃i:Fin (n+1),2 < |z i|:=by
    by_contra H
    push_neg at H
    have hOne:∀i:Fin (n+1),wideOuterBump (z i)=1:=fun i=>wideOuterBump.one_of_mem_closedBall
      (by simpa [wideOuterBump,Metric.mem_closedBall,Real.dist_eq] using H i)
    exact hH (by unfold highLineSymbol;rw [lowLineSymbol_scaled];change smoothLineSymbol r u ξ-(∏i,(wideOuterBump (z i):ℂ))*smoothLineSymbol r u ξ=0; simp [hOne])
  obtain ⟨i,hi⟩:=hMax
  obtain ⟨k,hk,hTop⟩:=Finset.exists_max_image (Finset.univ:Finset (Fin (n+1))) (fun i=>|z i|) (Finset.univ_nonempty)
  have hT:2 < |z k|:=hi.trans_le (hTop i (Finset.mem_univ i))
  obtain ⟨a,b,hab,hb,hr1,hr2⟩:=dyadic_cancel_pair (Nat.succ_pos n) z (|z k|) hT (fun j=>hTop j (Finset.mem_univ j)) ⟨k,rfl⟩ hs
  let s:CoordinatePair (n+1):=⟨(a,b),hab⟩
  have hξ:ξ b≠0:=fun H=>hb (by simp [z,H])
  have hR:=dyadic_coordinate_ratio (Nat.succ_pos n) (hu a) (hu b) r.property hξ (hl s) ⟨hr1,hr2⟩
  refine ⟨s,?_⟩
  unfold ratioFactor
  rw [ratioBump_one _ hR,Complex.ofReal_one]
end
end Directional
