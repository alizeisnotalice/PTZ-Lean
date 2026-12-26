import R339.CSWZUniformBranchGain
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology NNReal
noncomputable section
set_option maxHeartbeats 5000000

/-- Parameters a and ξ are genuinely uniform over the block base B.
Only the integer start depth can depend on B. This avoids a circular
choice of macro size and uniformization losses in the source
self-improvement. -/
theorem actual_uniform_local_branch_gains_allB {k m:ℕ}(hk:0 < k)(hm:0 < m)
    {s η r:ℝ}(hs:0 < s)(hs1:s ≤ 1)(hr:0 < r)
    (hKT:PositiveKTFurst 1 k m s η):
    ∃a ξ:ℝ,0 < a∧a ≤ r∧0 < ξ∧ξ*((k+m:ℕ):ℝ)+ξ*(k:ℝ)+ξ ≤ r∧
      ∀B:ℕ,0 < B→∃J:ℕ,ActualLocalBranchGains B k m s η r a ξ J:=by
  let D:ℝ:=((k+m:ℕ):ℝ)
  obtain ⟨εK,JK,hεK,hKS⟩:=hKT r hr
  obtain ⟨εR,hεR,JR,hRS⟩:=actual_regular_furst_uniform_exponent hk hm D s r (by positivity) hs hs1 hr
  let ε:=min εK εR
  have hε:0 < ε:=lt_min hεK hεR
  let a:=min r (ε/4)
  let ξ:=min (r/(D+k+1)) (ε/8)
  have ha:0 < a:=lt_min hr (by positivity)
  have har:a ≤ r:=min_le_left _ _
  have hξ:0 < ξ:=lt_min (by positivity) (by positivity)
  have hξr:ξ*(D+k+1) ≤ r:=(le_div_iff₀ (by positivity:D+k+1>0)).mp (min_le_left _ _)
  have hA:a ≤ ε/4:=min_le_right _ _
  have hX:ξ ≤ ε/8:=min_le_right _ _
  refine ⟨a,ξ,ha,har,hξ,by change ξ*D+ξ*k+ξ≤r;nlinarith only [hξr],?_⟩
  intro B hB
  obtain ⟨JC,hCS⟩:=actual_branch_local_constants (d:=k+m) (k:=k) hB (D:=D)
    (by positivity) ha.le hξ.le (ε:=ε) (by linarith only [hA,hX,hε]) (by linarith only [hX,hε])
  refine ⟨max JC (max JK JR),?_⟩
  intro h hh U hUg hU hHalf C hC hCA
  have hBox:∀p∈U,p∈unitCube (k+m):=fun p hp i=>⟨(hHalf p hp i).1,(hHalf p hp i).2.le⟩
  have hJc:JC ≤ h:=(le_max_left _ _).trans hh
  have hJk:JK≤B*h:=(((le_max_left _ _).trans (le_max_right _ _)).trans hh).trans (by simpa using Nat.mul_le_mul_right h (show 1≤B by omega))
  have hJr:JR ≤ B*h:=((le_max_right _ _).trans (le_max_right _ _)).trans (hh.trans (by simpa using Nat.mul_le_mul_right h (show 1 ≤ B by omega)))
  have Hkpow:(baseScale B h)^(-ε) ≤ (baseScale B h)^(-εK):=
    Real.rpow_le_rpow_of_exponent_ge (baseScale_pos B h) (dyScale_le_one _) (by linarith only [show ε ≤ εK from min_le_left _ _])
  have HRpow:(baseScale B h)^(-ε) ≤ (baseScale B h)^(-εR):=
    Real.rpow_le_rpow_of_exponent_ge (baseScale_pos B h) (dyScale_le_one _) (by linarith only [show ε ≤ εR from min_le_right _ _])
  constructor
  · intro hTail
    have H:=hCS h hJc 0 ⟨le_rfl,by positivity⟩ C hCA
    have hDen:C ≤ Real.exp (macroLog B*(a*(h:ℝ))):=by
      rw [←show (baseScale B h)^(-a)=Real.exp (macroLog B*(a*(h:ℝ))) by rw [baseScale_macroExp];congr 1;ring]
      exact hCA
    have HG:=actual_dense_branch_KT_gain hB hUg hU hHalf s C εK ξ (η+r) (a*(h:ℝ))
      hC (H.1.trans Hkpow) hDen (H.2.1.trans Hkpow) hTail (by simpa only [baseScale,one_mul] using hKS (B*h) hJk)
    convert HG using 1 <;> ring
  · intro t ht hNear
    have H:=hCS h hJc t ht C hCA
    exact actual_dense_branch_regular_gain hB hUg hU hBox s C εR ξ t r ht.1 hξ.le hC.le
      (H.1.trans HRpow) (H.2.2.trans HRpow) hNear (hRS t ht (B*h) hJr)

end
end R339.CSWZ
