import R256.ActualBinaryMeasure
import R256.ActualWindowBound

/-! Actual finite uniform binary path, all real predictable-energy
windows. The previously proved analytic unit-window lemma can now be
applied without a stochastic tail assumption for this true class. -/
namespace R256.Actual
open Set MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem actual_binary_windowSq_tail (n:ℕ) (v:List Bool→H) (w:List Bool)
    (k:ℕ) (x:ℝ) (hx:x∈Icc (0:ℝ) 1) {u:ℝ} (hu:0≤u) :
    binaryLeafMeasure n {p | ENNReal.ofReal u<windowSq (binaryInterp v w p.val) k x}≤
      ENNReal.ofReal ((2*Real.exp 1)*Real.exp (-(1/64)*u)) := by
  let δ := (2:ℝ)^(-(k:ℤ))
  let a := max 0 (x-δ)
  let B := 2*δ
  let R := Real.sqrt (u*δ)
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hδeq : δ=((2:ℝ)^k)⁻¹ := by simp [δ,zpow_neg]
  have ha : 0≤a := le_max_left _ _
  have hB : 0<B := by dsimp [B]; positivity
  have hR : 0≤R := Real.sqrt_nonneg _
  apply le_trans (measure_mono (t:={p:BinaryLeaf n | binaryWindowEvent v w a B R p.val}) ?_)
  · rw [binaryLeafMeasure_event]
    apply ENNReal.ofReal_le_ofReal
    have H := actual_binary_window_tail n v w ha hB hR
    have he : -R^2/(32*B)=-(1/64)*u := by
      dsimp [R,B]
      rw [Real.sq_sqrt (mul_nonneg hu hδ.le)]
      field_simp [hδ.ne'] <;> ring
    rwa [he] at H
  · intro p hp
    change ENNReal.ofReal u<windowSq (binaryInterp v w p.val) k x at hp
    unfold windowSq at hp
    obtain ⟨s,hs⟩ := lt_iSup_iff.mp hp
    obtain ⟨t,ht⟩ := lt_iSup_iff.mp hs
    unfold windowTermPhi at ht
    split at ht
    next hst =>
      have H := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hu).mp ht
      have H' : u*δ<‖binaryInterp v w p.val t-binaryInterp v w p.val s‖^2 := by
        rw [hδeq,←div_eq_mul_inv]
        apply (div_lt_iff₀ (by positivity : 0<(2:ℝ)^k)).mpr
        simpa [mul_comm] using H
      have hnorm : R<‖binaryInterp v w p.val t-binaryInterp v w p.val s‖ := by
        dsimp [R]
        rw [←Real.sqrt_sq (norm_nonneg (binaryInterp v w p.val t-binaryInterp v w p.val s))]
        exact Real.sqrt_lt_sqrt (mul_nonneg hu hδ.le) H'
      have hs' : a≤(s:ℝ) ∧ (s:ℝ)≤a+B := by
        have Hs := abs_lt.mp hst.1
        change -δ<(s:ℝ)-x ∧ (s:ℝ)-x<δ at Hs
        exact ⟨max_le s.property.1 (by linarith [Hs.1]),
          by dsimp [a,B]; linarith [le_max_right (0:ℝ) (x-δ),Hs.2]⟩
      have ht' : a≤(t:ℝ) ∧ (t:ℝ)≤a+B := by
        have Ht := abs_lt.mp hst.2
        change -δ<(t:ℝ)-x ∧ (t:ℝ)-x<δ at Ht
        exact ⟨max_le t.property.1 (by linarith [Ht.1]),
          by dsimp [a,B]; linarith [le_max_right (0:ℝ) (x-δ),Ht.2]⟩
      change binaryWindowEvent v w a B R p.val
      rcases le_total (s:ℝ) (t:ℝ) with h|h
      · exact ⟨s,t,hs'.1,h,ht'.2,hnorm⟩
      · exact ⟨t,s,ht'.1,h,hs'.2,by rwa [norm_sub_rev]⟩
    next _ => exact (not_lt_of_ge bot_le ht).elim

theorem actual_binary_unit_window_L2 (n:ℕ) (v:List Bool→H) (w:List Bool) :
    (∫⁻ p : BinaryLeaf n,(continuousLux orliczPsi (binaryInterp v w p.val))^2 ∂binaryLeafMeasure n)
      ≤actualWindowSecondMomentBound (2*Real.exp 1) (1/64) := by
  apply actual_window_second_moment (binaryLeafMeasure n) (fun p=>binaryInterp v w p.val)
    (fun t s hs=>MeasurableSpace.measurableSet_top) (fun p=>(binaryInterp_continuous v w p.val).continuousOn)
    (2*Real.exp 1) (1/64) (by positivity) (by positivity)
  exact fun k x hx u hu=>actual_binary_windowSq_tail n v w k x hx hu

end
end R256.Actual
