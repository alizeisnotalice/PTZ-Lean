import R411.ChanHierarchyLevels
namespace R411
open Set Filter Metric
open scoped Classical BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2400000

def chanHierarchyConst (d b:ℕ) (A:ℝ) : ℝ :=
  2*(4*(b:ℝ)*A+2*(b:ℝ)*(d:ℝ)+1)

/-- The leading t-exponent remains exactly α. A fixed b-dependent
coefficient is harmless because the parent term has coefficient
p ≤ b^β/2. -/
theorem chanCross_recurrence_bound {d b p J:ℕ} {A q M:ℝ}
    (hd:2 ≤ d) (hb:2 ≤ b) (hA:0 ≤ A) (hq:1 ≤ q)
    (hM:M ≤ (d:ℝ)*Real.log (2+q))
    (hp:(p:ℝ) ≤ (b:ℝ)^(β d)/2)
    (L:ℕ→ℝ) (hL:L 0 ≤ 1)
    (hRec:∀ j < J,L (j+1) ≤ (p:ℝ)*L j + 2*(b:ℝ)*M+4*(b:ℝ)*A*((b:ℝ)^j)^(α d)) :
    ∀ j ≤ J,L j ≤ chanHierarchyConst d b A*(((b:ℝ)^j)^(α d)+((b:ℝ)^j)^(β d)*Real.log (2+q)) := by
  have hb0:0 < (b:ℝ):=by exact_mod_cast (show 0 < b by omega)
  have hb1:1 ≤ (b:ℝ):=by exact_mod_cast (show 1 ≤ b by omega)
  have hβ:0 < β d:=(tree_exponents_order hd).1.trans (tree_exponents_order hd).2.1
  have hβα:β d<α d:=(tree_exponents_order hd).2.2
  have hα:0 < α d:=hβ.trans hβα
  have hLog:0 ≤ Real.log (2+q):=Real.log_nonneg (by linarith)
  let K:=chanHierarchyConst d b A
  have hK:0 < K:=by dsimp[K,chanHierarchyConst];positivity
  have hK1:4*(b:ℝ)*A ≤ K/2:=by dsimp[K,chanHierarchyConst];nlinarith
  have hK2:2*(b:ℝ)*(d:ℝ) ≤ K/2:=by dsimp[K,chanHierarchyConst];nlinarith
  intro j hj
  induction j with
  | zero =>
    simp only [pow_zero,Real.one_rpow,one_mul]
    exact hL.trans (show 1 ≤ K*(1+Real.log (2+q)) by
      dsimp[K,chanHierarchyConst];nlinarith [mul_nonneg hb0.le hA,mul_nonneg (show 0 ≤ (b:ℝ)*(d:ℝ) by positivity) hLog,mul_nonneg (show 0 ≤ (b:ℝ)*A by positivity) hLog])
  | succ j ih =>
    have hj':j < J:=by omega
    have IH:=ih (by omega)
    let U:ℝ:=(b:ℝ)^j
    let V:ℝ:=(b:ℝ)^(j+1)
    have hU:0 < U:=by dsimp[U];positivity
    have hV:0 < V:=by dsimp[V];positivity
    have hV1:1 ≤ V:=one_le_pow₀ hb1
    have hUV:U ≤ V:=by dsimp[U,V];exact pow_le_pow_right₀ hb1 (by omega)
    have hUVα:=Real.rpow_le_rpow hU.le hUV hα.le
    have hEqα:U^(α d)*(b:ℝ)^(α d)=V^(α d):=by dsimp[U,V];rw [pow_succ,Real.mul_rpow (by positivity) hb0.le]
    have hEqβ:U^(β d)*(b:ℝ)^(β d)=V^(β d):=by dsimp[U,V];rw [pow_succ,Real.mul_rpow (by positivity) hb0.le]
    have hpα:(p:ℝ) ≤ (b:ℝ)^(α d)/2 := hp.trans (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hb1 hβα.le) (by norm_num))
    have Hα : (p:ℝ)*(K*U^(α d)) ≤ K*V^(α d)/2 := by
      calc
        _ ≤ ((b:ℝ)^(α d)/2)*(K*U^(α d)):=mul_le_mul_of_nonneg_right hpα (by positivity)
        _=_:=by rw [←hEqα];ring
    have Hβ : (p:ℝ)*(K*U^(β d)*Real.log (2+q)) ≤ K*V^(β d)*Real.log (2+q)/2 := by
      calc
        _ ≤ ((b:ℝ)^(β d)/2)*(K*U^(β d)*Real.log (2+q)):=mul_le_mul_of_nonneg_right hp (by positivity)
        _=_:=by rw [←hEqβ];ring
    have H1 : 4*(b:ℝ)*A*U^(α d) ≤ K*V^(α d)/2 := by
      calc
        _ ≤ (K/2)*U^(α d):=mul_le_mul_of_nonneg_right hK1 (by positivity)
        _ ≤ (K/2)*V^(α d):=mul_le_mul_of_nonneg_left hUVα (by positivity)
        _=_:=by ring
    have H2 : 2*(b:ℝ)*M ≤ K*V^(β d)*Real.log (2+q)/2 := by
      have H3:=mul_le_mul_of_nonneg_right hK2 hLog
      have H4:=mul_le_mul_of_nonneg_left hM (show 0 ≤ 2*(b:ℝ) by positivity)
      have H5:=mul_le_mul_of_nonneg_right (Real.one_le_rpow hV1 hβ.le) (show 0 ≤ K*Real.log (2+q)/2 by positivity)
      nlinarith only [H3,H4,H5]
    have HP := mul_le_mul_of_nonneg_left IH (Nat.cast_nonneg p)
    change L (j+1) ≤ K*(V^(α d)+V^(β d)*Real.log (2+q))
    change (p:ℝ)*L j ≤ (p:ℝ)*(K*(U^(α d)+U^(β d)*Real.log (2+q))) at HP
    have HR:=hRec j hj'
    change L (j+1) ≤ (p:ℝ)*L j +2*(b:ℝ)*M+4*(b:ℝ)*A*U^(α d) at HR
    linarith [HP,HR,Hα,Hβ,H1,H2]

/-- Polynomial cardinality of the finite test families gives this
dimension-only logarithmic budget. -/
lemma chanTest_log_bound {d:ℕ} {Q:Type} [Fintype Q]
    {q:ℝ} (hq:1 ≤ q) (hCard:(Fintype.card Q:ℝ) ≤ q)
    [Nonempty (Fin d ↪ Q)] :
    Real.log (Fintype.card (Fin d ↪ Q):ℝ) ≤ (d:ℝ)*Real.log (2+q) := by
  have H:=geometryTestFamily_card d Q
  have hpos:0 < (Fintype.card (Fin d ↪ Q):ℝ):=by positivity
  have hB : (Fintype.card (Fin d ↪ Q):ℝ) ≤ (2+q)^d := by
    exact (by exact_mod_cast H : (Fintype.card (Fin d ↪ Q):ℝ) ≤ (Fintype.card Q:ℝ)^d).trans
      (pow_le_pow_left₀ (by positivity) (hCard.trans (by linarith)) _)
  exact (Real.log_le_log hpos hB).trans_eq (Real.log_pow _ _)

end
end R411
