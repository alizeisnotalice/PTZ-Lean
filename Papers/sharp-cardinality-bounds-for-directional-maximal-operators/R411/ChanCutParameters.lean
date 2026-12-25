import R411.ChanWeightedNet
namespace R411
open Set Filter Metric
open scoped Classical BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2500000

def chanSampleCutCost (d N:ℕ) (K W X:ℝ) :=
  K*(2*(2*(N:ℝ)/W)^d*X+((N:ℝ)+1)^(d-1))

def chanVertexCoeff (d b:ℕ) (K:ℝ) := 2*(16*K/(b:ℝ))^((d:ℝ)⁻¹)
def chanBoundaryCoeff (d b:ℕ) (K:ℝ) := 2*(8*K/(b:ℝ))^(((d-1:ℕ):ℝ)⁻¹)+(b:ℝ)⁻¹

lemma chanFailedCost_inverse {d b N:ℕ} (hd:2≤d) (hb:0<b)
    {K W X:ℝ} (hK:0<K) (hW:0<W) (hX:0≤X)
    (hFail:(b:ℝ)/4 < chanSampleCutCost d (N+1) K W X) :
    W/((N:ℝ)+1) ≤ chanVertexCoeff d b K*X^((d:ℝ)⁻¹)+chanBoundaryCoeff d b K*W := by
  let U:ℝ := (N:ℝ)+1
  have hU:0<U := by dsimp[U];positivity
  have hdR:0<(d:ℝ) := by exact_mod_cast (show 0<d by omega)
  have hdR':0<((d-1:ℕ):ℝ) := by exact_mod_cast (show 0<d-1 by omega)
  have hbR:0<(b:ℝ) := by exact_mod_cast hb
  have hV:0≤chanVertexCoeff d b K*X^((d:ℝ)⁻¹) := by unfold chanVertexCoeff; positivity
  have hB:0≤chanBoundaryCoeff d b K*W := by unfold chanBoundaryCoeff; positivity
  have hF:(b:ℝ)/4 < K*(2*(2*U/W)^d*X+(U+1)^(d-1)) := by
    simpa [chanSampleCutCost,U,Nat.cast_add,Nat.cast_one] using hFail
  by_cases hA:(b:ℝ)/8 < K*(2*(2*U/W)^d*X)
  · have H : (b:ℝ)/(16*K) ≤ (2*U/W)^d*X := by
      apply (div_le_iff₀ (by positivity : 0<16*K)).mpr
      nlinarith only [hA]
    have HR:=Real.rpow_le_rpow (by positivity : 0≤(b:ℝ)/(16*K)) H (inv_nonneg.mpr hdR.le)
    rw [Real.mul_rpow (by positivity) hX,←Real.rpow_natCast,←Real.rpow_mul (by positivity : 0≤2*U/W),
      mul_inv_cancel₀ hdR.ne',Real.rpow_one] at HR
    let A:ℝ := ((b:ℝ)/(16*K))^((d:ℝ)⁻¹)
    have hAP:0<A := Real.rpow_pos_of_pos (by positivity) _
    have hInv:A⁻¹=(16*K/(b:ℝ))^((d:ℝ)⁻¹) := by
      dsimp[A]
      rw [←Real.inv_rpow (by positivity : 0≤(b:ℝ)/(16*K)),inv_div]
    have hBound:W/U≤2*A⁻¹*X^((d:ℝ)⁻¹) := by
      apply (div_le_iff₀ hU).mpr
      have H := (le_div_iff₀ hW).mp (show A ≤ 2*U*X^((d:ℝ)⁻¹)/W by
        convert HR using 1 <;> ring)
      have H2 := mul_le_mul_of_nonneg_left H (inv_nonneg.mpr hAP.le)
      rw [←mul_assoc,inv_mul_cancel₀ hAP.ne',one_mul] at H2
      convert H2 using 1 <;> ring
    rw [hInv] at hBound
    exact hBound.trans (le_add_of_nonneg_right hB)
  · have hD : (b:ℝ)/(8*K) ≤ (U+1)^(d-1) := by
      apply (div_le_iff₀ (by positivity : 0<8*K)).mpr
      nlinarith only [hF,not_lt.mp hA]
    have HR:=Real.rpow_le_rpow (by positivity : 0≤(b:ℝ)/(8*K)) hD (inv_nonneg.mpr hdR'.le)
    rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity : 0≤U+1),
      mul_inv_cancel₀ hdR'.ne',Real.rpow_one] at HR
    let A:ℝ := ((b:ℝ)/(8*K))^(((d-1:ℕ):ℝ)⁻¹)
    have hAP : 0<A := Real.rpow_pos_of_pos (by positivity) _
    have hInv:A⁻¹=(8*K/(b:ℝ))^(((d-1:ℕ):ℝ)⁻¹) := by
      dsimp[A]
      rw [←Real.inv_rpow (by positivity : 0≤(b:ℝ)/(8*K)),inv_div]
    have hU1:1≤U := by dsimp[U];linarith [Nat.cast_nonneg (α:=ℝ) N]
    have hA2:A≤2*U := (show A≤U+1 from HR).trans (by linarith)
    have hBound:W/U≤2*A⁻¹*W := by
      apply (div_le_iff₀ hU).mpr
      have H := mul_le_mul_of_nonneg_left hA2 (inv_nonneg.mpr hAP.le)
      rw [inv_mul_cancel₀ hAP.ne'] at H
      nlinarith only [mul_le_mul_of_nonneg_right H hW.le]
    rw [hInv] at hBound
    refine hBound.trans ?_
    unfold chanBoundaryCoeff
    nlinarith [mul_nonneg (inv_nonneg.mpr hbR.le) hW.le]

/-- Maximal affordable sample length; loss of a single extra sample
forces either the genuine interior vertex term or the boundary term.
No monotonicity nor generic position is needed for this numeric choice. -/
theorem chanSampleCutCost_choose {d b:ℕ} (hd:2≤d) (hb:0<b)
    {K W X:ℝ} (hK:0<K) (hW:0<W) (hX:0≤X) (hB:K≤(b:ℝ)/4) :
    ∃ N≤b,chanSampleCutCost d N K W X≤(b:ℝ)/4 ∧
      W/((N:ℝ)+1)≤chanVertexCoeff d b K*X^((d:ℝ)⁻¹)+chanBoundaryCoeff d b K*W := by
  classical
  let S := (Finset.range (b+1)).filter (fun N=>chanSampleCutCost d N K W X≤(b:ℝ)/4)
  have hZ:0∈S := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (by omega),?_⟩
    simpa [chanSampleCutCost,zero_pow (show d≠0 by omega)] using hB
  obtain ⟨N,hN,hmax⟩:=S.exists_max_image (fun N=>N) ⟨0,hZ⟩
  have hNb:N≤b := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hN).1)
  refine ⟨N,hNb,(Finset.mem_filter.mp hN).2,?_⟩
  by_cases h:N=b
  · have hbR:0<(b:ℝ) := by exact_mod_cast hb
    have H : W/((N:ℝ)+1)≤(b:ℝ)⁻¹*W := by
      rw [h,←div_eq_inv_mul]
      exact div_le_div_of_nonneg_left hW.le hbR (by linarith)
    refine H.trans ?_
    unfold chanVertexCoeff chanBoundaryCoeff
    have Ah:0≤2*(16*K/(b:ℝ))^((d:ℝ)⁻¹)*X^((d:ℝ)⁻¹) := by positivity
    have Bh:0≤2*(8*K/(b:ℝ))^(((d-1:ℕ):ℝ)⁻¹)*W := by positivity
    linarith
  · have hF:(b:ℝ)/4<chanSampleCutCost d (N+1) K W X := by
      by_contra! hle
      have hmem:N+1∈S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hle⟩
      have H:=hmax _ hmem
      omega
    exact chanFailedCost_inverse hd hb hK hW hX hF
end
end R411
