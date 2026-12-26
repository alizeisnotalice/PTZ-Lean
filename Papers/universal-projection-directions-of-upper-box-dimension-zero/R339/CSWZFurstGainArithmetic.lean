import Mathlib
namespace R339.CSWZ
open scoped Classical BigOperators NNReal
noncomputable section
set_option maxHeartbeats 2000000
/-- Exact normalized ratio multiplication, preserving the actual
positive shading sizes. -/
lemma denseGain_product_arith {L a b P F Fc Fz M Mc Mz:ℝ}
    (hL:0<L)(hP:0<P)(hM:0<M)(hMc:0<Mc)(hMz:0<Mz)
    (hFz:0≤Fz)(hFc:0≤Fc)
    (hCoarse:Real.exp (L*a)*Mc≤Fc)(hFine:Real.exp (L*b)*Mz≤Fz)
    (hProd:Fc*Fz*M≤P*F*Mc*Mz):
    Real.exp (L*(a+b-Real.log P/L))*M≤F:=by
  have hMProd:Real.exp (L*a)*Real.exp (L*b)*Mc*Mz*M≤Fc*Fz*M:=by
    have H:=mul_le_mul hCoarse hFine (by positivity) hFc
    convert mul_le_mul_of_nonneg_right H hM.le using 1 <;> ring
  rw [←Real.exp_add,←mul_add] at hMProd
  have hE:Real.exp (L*(a+b-Real.log P/L))=Real.exp (L*(a+b))/P:=by
    rw [show L*(a+b-Real.log P/L)=L*(a+b)-Real.log P by field_simp [hL.ne'];ring,
      Real.exp_sub,Real.exp_log hP]
  rw [hE]
  have h := hMProd.trans hProd
  apply (mul_le_mul_right (mul_pos (mul_pos hP hMc) hMz)).mp
  convert h using 1 <;> (try field_simp [hP.ne']) <;> ring

end
end R339.CSWZ
