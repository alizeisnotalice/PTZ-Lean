import R256.ActualBinaryPathLux

/-! Actual spatial scaling of the finite symmetric martingale, its
squared energy, and genuine discrete Luxemburg variation; use the
proved continuous unit window moment to bound a finite subtree with
a prescribed total energy budget. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem binaryStep_smul (c:ℝ) (v:H) (b:Bool) :
    binaryStep (c•v) b=c•binaryStep v b := by cases b <;> simp [binaryStep]

theorem binaryWalk_smul (c:ℝ) (v:List Bool→H) (w p:List Bool) (x:H) :
    binaryWalk (fun a=>c•v a) w (c•x) p=c•binaryWalk v w x p := by
  induction p generalizing w x with
  |nil => rfl
  |cons b p ih =>
    simp only [binaryWalk,binaryStep_smul,←smul_add]
    exact ih _ _

theorem binaryEnergy_smul (c:ℝ) (hc:0≤c) (v:List Bool→H) (w p:List Bool) :
    binaryEnergy (fun a=>c•v a) w p=c^2*binaryEnergy v w p := by
  induction p generalizing w with
  |nil => simp [binaryEnergy]
  |cons b p ih =>
    simp only [binaryEnergy,norm_smul,Real.norm_eq_abs,abs_of_nonneg hc,ih,mul_pow]
    ring

theorem binaryPath_smul (c:ℝ) (v:List Bool→H) (w p:List Bool) (k:ℕ) :
    binaryPath (fun a=>c•v a) w p k=c•binaryPath v w p k := by
  simpa only [binaryPath,smul_zero] using binaryWalk_smul c v w (p.take k) 0

theorem actual_discreteLux_smul_le (c:ℝ) (hc:0<c) (m:ℕ→H) (N:ℕ) :
    discreteIntervalLux orliczPsi (fun k=>c•m k) 0 N≤
      ENNReal.ofReal c*discreteIntervalLux orliczPsi m 0 N := by
  let V:=discreteIntervalLux orliczPsi m 0 N
  have hV : V≠⊤ := ((discreteIntervalLux_le_totalVariation m N).trans_lt ENNReal.ofReal_lt_top).ne
  change _≤ENNReal.ofReal c*V
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  let t := c*V.toReal+(ε:ℝ)
  have ht : 0<t := by dsimp [t]; positivity
  have hVT : V<ENNReal.ofReal (t/c) := by
    rw [←ENNReal.ofReal_toReal hV]
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0<t/c)).mpr
    apply (lt_div_iff₀ hc).mpr
    dsimp [t]
    linarith [show 0<(ε:ℝ) by exact_mod_cast hε]
  have he : ENNReal.ofReal t=ENNReal.ofReal c*V+ε := by
    dsimp [t]
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul hc.le,ENNReal.ofReal_toReal hV,ENNReal.ofReal_coe_nnreal]
  rw [←he]
  apply discreteIntervalLux_le_of_modular _ _ ht
  intro n π hπ hI
  have H:=discreteIntervalLux_mono_modular actual_psi_monotone (by simp) m
    (show 0<t/c by positivity) π hπ.monotone hI hVT
  have heq : modular orliczPsi (fun k=>c•m k) π t=modular orliczPsi m π (t/c) := by
    unfold modular increment
    apply Finset.sum_congr rfl
    intro i hi
    simp only [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hc.le]
    congr 1
    field_simp [hc.ne',ht.ne'] <;> ring
  rwa [heq]

theorem binaryVariation_smul_le (c:ℝ) (hc:0<c) (v:List Bool→H) (w p:List Bool) :
    binaryVariation (fun a=>c•v a) w p≤ENNReal.ofReal c*binaryVariation v w p := by
  unfold binaryVariation
  rw [funext (binaryPath_smul c v w p)]
  exact actual_discreteLux_smul_le c hc _ _

def binaryWindowD : ℝ :=
  (actualWindowSecondMomentBound (2*Real.exp 1) (1/64)).toReal

theorem binaryWindowD_nonneg : 0≤binaryWindowD := ENNReal.toReal_nonneg

theorem binaryWindowD_eq : ENNReal.ofReal binaryWindowD=
    actualWindowSecondMomentBound (2*Real.exp 1) (1/64) :=
  ENNReal.ofReal_toReal (actualWindowSecondMomentBound_finite _ _ (by positivity))

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem actual_binary_energy_variation_tail (n:ℕ) (v:List Bool→H) (w:List Bool)
    {B r:ℝ} (hB:0<B) (hr:0<r) :
    binaryProbability n (fun p=>binaryEnergy v w p≤B ∧
        ENNReal.ofReal r<binaryVariation v w p)≤binaryWindowD*B/r^2 := by
  let s:=Real.sqrt B
  have hs : 0<s := Real.sqrt_pos.mpr hB
  have hs2 : s^2=B := Real.sq_sqrt hB.le
  let v' := fun a=>s⁻¹•v a
  have hvec : (fun a=>s•v' a)=v := by
    funext a
    simp [v',smul_smul,hs.ne']
  let U := fun p:BinaryLeaf n=>continuousLux orliczPsi (binaryInterp v' w p.val)
  let b := ENNReal.ofReal (r/s)
  have hb : 0<b := ENNReal.ofReal_pos.mpr (by positivity)
  have hbf : b≠⊤ := ENNReal.ofReal_ne_top
  have hUm : Measurable U := fun _ _=>MeasurableSpace.measurableSet_top
  have hUI : (∫⁻ p,U p^2 ∂binaryLeafMeasure n)≤ENNReal.ofReal binaryWindowD := by
    rw [binaryWindowD_eq]
    exact actual_binary_unit_window_L2 n v' w
  have hinc : ∀ p:BinaryLeaf n,binaryEnergy v w p.val≤B ∧
        ENNReal.ofReal r<binaryVariation v w p.val→b^2≤U p^2 := by
    intro p hp
    have hclock : binaryEnergy v' w p.val≤1 := by
      dsimp [v']
      rw [binaryEnergy_smul _ (by positivity),inv_pow]
      have H := mul_le_mul_of_nonneg_left hp.1 (show 0≤(s^2)⁻¹ by positivity)
      rw [←hs2,inv_mul_cancel₀ (pow_ne_zero _ hs.ne')] at H
      exact H
    have hV := binaryVariation_smul_le s hs v' w p.val
    rw [hvec] at hV
    have HV := hV.trans (mul_le_mul_left' (binaryVariation_le_continuous_unit v' w p.val hclock) _)
    apply pow_le_pow_left' _ 2
    by_contra! hbad
    have H' := HV.trans (mul_le_mul_left' hbad.le (ENNReal.ofReal s))
    change binaryVariation v w p.val≤ENNReal.ofReal s*ENNReal.ofReal (r/s) at H'
    rw [←ENNReal.ofReal_mul hs.le,show s*(r/s)=r by field_simp [hs.ne']] at H'
    exact (not_lt_of_ge H') hp.2
  have H :
      binaryLeafMeasure n {p | binaryEnergy v w p.val≤B ∧
        ENNReal.ofReal r<binaryVariation v w p.val}≤ENNReal.ofReal (binaryWindowD*B/r^2) := by
    apply (measure_mono (t:={p:BinaryLeaf n|b^2≤U p^2}) (fun p hp=>show b^2≤U p^2 from hinc p hp)).trans
    apply (meas_ge_le_lintegral_div (hUm.pow_const (2:ℕ)).aemeasurable
      (pow_ne_zero _ hb.ne') (ENNReal.pow_ne_top hbf)).trans
    apply (ENNReal.div_le_div_right hUI (b^2)).trans
    dsimp [b]
    rw [←ENNReal.ofReal_pow (by positivity : 0≤r/s),
      ←ENNReal.ofReal_div_of_pos (by positivity : 0<(r/s)^2)]
    apply ENNReal.ofReal_le_ofReal
    have he : binaryWindowD/(r/s)^2=binaryWindowD*B/r^2 := by
      rw [←hs2]
      field_simp [hs.ne',hr.ne'] <;> ring
    exact he.le
  rw [binaryLeafMeasure_event n (fun p=>binaryEnergy v w p≤B ∧ ENNReal.ofReal r<binaryVariation v w p)] at H
  exact (ENNReal.ofReal_le_ofReal_iff (div_nonneg (mul_nonneg binaryWindowD_nonneg hB.le) (sq_nonneg r))).mp H

end
end R256.Actual
