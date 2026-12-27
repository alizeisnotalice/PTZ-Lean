import Caloric.ActualKernelJensen

/-! Monotone summation of the true positive release kernel, conditional
on a fixed clock. A unit source plus earlier returns is the increasing
series of iterated actual nonnegative kernels; a uniform row integral
bound yields the steady release cap without a finite-past assumption. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory Function

variable {X:Type*} [MeasurableSpace X]

def positiveRenewalStage (μ:Measure X) (K:X→X→ℝ≥0∞) (b:X→ℝ≥0∞) : ℕ→X→ℝ≥0∞ :=
  Nat.rec b (fun _ a=>fun t=>b t+kernelAction μ K a t)

def positiveRenewalSteady (μ:Measure X) (K:X→X→ℝ≥0∞) (b:X→ℝ≥0∞) (t:X) : ℝ≥0∞ :=
  ⨆ n:ℕ,positiveRenewalStage μ K b n t

lemma positiveRenewalStage_measurable (μ:Measure X) [SFinite μ]
    {K:X→X→ℝ≥0∞} (hK:Measurable (uncurry K)) {b:X→ℝ≥0∞} (hb:Measurable b) (n:ℕ) :
    Measurable (positiveRenewalStage μ K b n) := by
  induction n with
  | zero => exact hb
  | succ n ih => exact hb.add (kernelAction_measurable μ hK ih)

lemma positiveRenewalStage_step_mono (μ:Measure X) (K:X→X→ℝ≥0∞) (b:X→ℝ≥0∞) (n:ℕ) :
    positiveRenewalStage μ K b n≤positiveRenewalStage μ K b (n+1) := by
  induction n with
  | zero =>
    intro t
    change b t≤b t+kernelAction μ K b t
    exact le_self_add
  | succ n ih =>
    intro t
    change b t+kernelAction μ K (positiveRenewalStage μ K b n) t≤
      b t+kernelAction μ K (positiveRenewalStage μ K b (n+1)) t
    apply add_le_add le_rfl
    unfold kernelAction
    exact lintegral_mono fun s=>mul_le_mul_right (ih s) _

lemma positiveRenewalStage_mono (μ:Measure X) (K:X→X→ℝ≥0∞) (b:X→ℝ≥0∞) (t:X) :
    Monotone (fun n=>positiveRenewalStage μ K b n t) :=
  monotone_nat_of_le_succ fun n=>positiveRenewalStage_step_mono μ K b n t

theorem positiveRenewalSteady_measurable (μ:Measure X) [SFinite μ]
    {K:X→X→ℝ≥0∞} (hK:Measurable (uncurry K)) {b:X→ℝ≥0∞} (hb:Measurable b) :
    Measurable (positiveRenewalSteady μ K b) :=
  Measurable.iSup (positiveRenewalStage_measurable μ hK hb)

/-- The actual Cap proof with genuine measurable kernel, all n. -/
theorem positiveRenewalSteady_cap (μ:Measure X) [SFinite μ]
    {K:X→X→ℝ≥0∞} (hK:Measurable (uncurry K)) {b:X→ℝ≥0∞}
    {C η:ℝ≥0∞} (hη:∀ t,kernelRow μ K t≤η) (hb:∀ t,b t≤1)
    (hC:1+η*C≤C) :
    ∀ t,positiveRenewalSteady μ K b t≤C := by
  have hcap (n:ℕ) : ∀ t,positiveRenewalStage μ K b n t≤C := by
    induction n with
    | zero =>
      intro t
      exact (hb t).trans (le_self_add.trans hC)
    | succ n ih =>
      intro t
      change b t+kernelAction μ K (positiveRenewalStage μ K b n) t≤C
      apply (add_le_add (hb t) _).trans hC
      unfold kernelAction
      calc
        _≤∫⁻ s,K s t*C ∂μ := lintegral_mono fun s=>mul_le_mul_right (ih s) _
        _=(∫⁻ s,K s t ∂μ)*C :=
          lintegral_mul_const _ (hK.comp (measurable_id.prodMk measurable_const))
        _≤η*C := mul_le_mul_left (hη t) _
  intro t
  unfold positiveRenewalSteady
  exact iSup_le (fun n=>hcap n t)

theorem positiveRenewalSteady_eq (μ:Measure X) [SFinite μ]
    {K:X→X→ℝ≥0∞} (hK:Measurable (uncurry K)) {b:X→ℝ≥0∞} (hb:Measurable b) (t:X) :
    positiveRenewalSteady μ K b t=b t+kernelAction μ K (positiveRenewalSteady μ K b) t := by
  have hM (n:ℕ) : Measurable (fun s=>K s t*positiveRenewalStage μ K b n s) :=
    (hK.comp (measurable_id.prodMk measurable_const)).mul (positiveRenewalStage_measurable μ hK hb n)
  have hMono : Monotone (fun n:ℕ=>fun s=>K s t*positiveRenewalStage μ K b n s) := by
    intro i j hij s
    exact mul_le_mul_right (positiveRenewalStage_mono μ K b s hij) _
  unfold positiveRenewalSteady kernelAction
  simp_rw [ENNReal.mul_iSup]
  rw [lintegral_iSup hM hMono,ENNReal.add_iSup]
  apply le_antisymm
  · apply iSup_le
    intro n
    have hs : positiveRenewalStage μ K b (n+1) t≤
        ⨆ i:ℕ,b t+∫⁻a,K a t*positiveRenewalStage μ K b i a∂μ :=
      le_iSup (fun i:ℕ=>b t+∫⁻a,K a t*positiveRenewalStage μ K b i a∂μ) n
    exact (positiveRenewalStage_step_mono μ K b n t).trans hs
  · apply iSup_le
    intro n
    exact le_iSup (fun n=>positiveRenewalStage μ K b n t) (n+1)

end Caloric.Actual
