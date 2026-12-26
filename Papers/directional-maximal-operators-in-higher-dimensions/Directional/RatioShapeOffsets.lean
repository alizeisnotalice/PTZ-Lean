import Directional.RatioShapes
import Directional.ProductVectorKernel
import Directional.TensorSmoothLP
namespace Directional
open MeasureTheory Set Filter Real Finset Complex R324
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform SchwartzMap RealInnerProductSpace ContDiff
noncomputable section
set_option maxHeartbeats 2000000
variable {d:ℕ}

def ratioOffset (Γ:Finset (CoordinatePair d))(j:Fin d→ℤ)(l:Γ→ℤ)(s:Γ):ℤ:=
  j s.val.val.2-j s.val.val.1-l s

lemma rectRatio_scaled (hd:0<d)(Γ:Finset (CoordinatePair d))(j:Fin d→ℤ)(l:Γ→ℤ)(ξ:EVec d):
    rectRatioSymbol hd Γ (ratioOffset Γ j l) (diagonalShift (fun i=>dyadicRadius (j i)) ξ)=
      (∏i,dyadicCutoff ((2:ℝ)^(j i)*ξ i))*ratioProduct hd Γ l ξ:=by
  unfold rectRatioSymbol rectCutoff
  simp_rw [diagonalShift_coord]
  change (∏i,dyadicCutoff ((2:ℝ)^(j i)*ξ i))*_ = _
  congr 1
  unfold ratioProduct
  apply Finset.prod_congr rfl
  intro s hs
  unfold ratioFactor ratioOffset
  simp only [neg_neg,diagonalShift_coord,dyadicRadius]
  congr 2
  rw [←mul_neg, mul_div_mul_comm, ←mul_assoc]
  congr 1
  rw [←zpow_sub₀ (by norm_num: (2:ℝ)≠0), ←zpow_add₀ (by norm_num: (2:ℝ)≠0)]
  congr 1
  ring

lemma rectRatio_offset_window (hd:0<d)(Γ:Finset (CoordinatePair d))(o:Γ→ℤ)(x:EVec d)
    (h:rectRatioSymbol hd Γ o x≠0)(s:Γ):
    1/(16*(d:ℝ)) < (2:ℝ)^(o s) ∧ (2:ℝ)^(o s)<32*(d:ℝ):=by
  have hR:rectCutoff x≠0:=fun hR=>h (by simp [rectRatioSymbol,hR])
  have hP:ratioProduct hd Γ (fun s=> -o s) x≠0:=fun hP=>h (by simp [rectRatioSymbol,hP])
  have hF:ratioFactor hd s.val (-(o s)) x≠0:=by
    intro hF
    exact hP (Finset.prod_eq_zero (Finset.mem_univ s) hF)
  have hdR:0<(d:ℝ):=by exact_mod_cast hd
  have hx:=rectCutoff_support hR
  have hB:ratioBump hd ((2:ℝ)^(o s)*(-x s.val.val.1/x s.val.val.2))≠0:=by
    intro hZ
    exact hF (by simpa [ratioFactor] using congrArg Complex.ofReal hZ)
  have hW:=ratioBump_nonzero_window hd hB
  rw [ratioLower,ratioUpper] at hW
  have hz:0<(2:ℝ)^(o s):=by positivity
  have hp:0< -x s.val.val.1/x s.val.val.2:=by
    have H:0<(2:ℝ)^(o s)*(-x s.val.val.1/x s.val.val.2):=(by positivity:0<1/(4*(d:ℝ))).trans hW.1
    exact pos_of_mul_pos_right H hz.le
  have hr: -x s.val.val.1/x s.val.val.2=|x s.val.val.1|/|x s.val.val.2|:=by
    rw [←abs_of_pos hp,abs_div,abs_neg]
  rw [hr] at hW
  have h1:1/4 ≤ |x s.val.val.1|/|x s.val.val.2|:=by
    apply (le_div_iff₀ (by linarith [(hx s.val.val.2).1])).2
    linarith [(hx s.val.val.1).1,(hx s.val.val.2).2]
  have h2:|x s.val.val.1|/|x s.val.val.2| ≤ 4:=by
    apply (div_le_iff₀ (by linarith [(hx s.val.val.2).1])).2
    linarith [(hx s.val.val.1).2,(hx s.val.val.2).1]
  constructor
  · apply (div_lt_iff₀ (by positivity:0<16*(d:ℝ))).2
    have H:1/(4*(d:ℝ)) < (2:ℝ)^(o s)*4:=hW.1.trans_le (mul_le_mul_of_nonneg_left h2 hz.le)
    have hh:1 < ((2:ℝ)^(o s)*4)*(4*(d:ℝ)):=(div_lt_iff₀ (by positivity)).1 H
    convert hh using 1 <;> ring
  · have H: (2:ℝ)^(o s)*(1/4) < 8*(d:ℝ):=(mul_le_mul_of_nonneg_left h1 hz.le).trans_lt hW.2
    linarith

end
end Directional
