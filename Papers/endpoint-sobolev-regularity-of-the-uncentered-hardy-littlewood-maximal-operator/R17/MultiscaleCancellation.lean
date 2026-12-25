import R17.MeasurableCancellation
import R17.CancellationTree

namespace R17
open MeasureTheory Set Finset Real
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {Y:Type*} [MeasurableSpace Y] (μ:Measure Y)
variable {I:Type*} [Fintype I]

structure ActualDensity where
  val:Y→ℝ
  measurable_val:Measurable val
  integrable_val:Integrable val μ

def actualDensitySplit (f:ActualDensity μ):DensitySplit μ f.val :=
  Classical.choose (density_split_measurable f.integrable_val f.measurable_val)
lemma actualSplit_rem_measurable (f:ActualDensity μ):Measurable (actualDensitySplit μ f).rem :=
  (Classical.choose_spec (density_split_measurable f.integrable_val f.measurable_val)).1
lemma actualSplit_err_measurable (f:ActualDensity μ):Measurable (actualDensitySplit μ f).err :=
  (Classical.choose_spec (density_split_measurable f.integrable_val f.measurable_val)).2

def actualResidual (f:ActualDensity μ):ActualDensity μ:=
  ⟨(actualDensitySplit μ f).rem,actualSplit_rem_measurable μ f,(actualDensitySplit μ f).rem_integrable⟩
def actualError (f:ActualDensity μ):ActualDensity μ:=
  ⟨(actualDensitySplit μ f).err,actualSplit_err_measurable μ f,(actualDensitySplit μ f).err_integrable⟩

def transportDensity (w:I→I→ℝ) (f:I→ActualDensity μ) (p:I):ActualDensity μ:=
  ⟨fun y=>∑q,w p q*(f q).val y,
    Finset.measurable_sum _ (fun q _=>measurable_const.mul (f q).measurable_val),
    integrable_finset_sum _ (fun q _=>(f q).integrable_val.const_mul _)⟩

/-- Reverse-time indexing: level 0 is finest and k+1 is its genuine
parent grid. Every returned object is an actual measurable signed
density, with a genuine integrable value. -/
def cancellationInput (w:ℕ→I→I→ℝ) (f₀:I→ActualDensity μ):ℕ→I→ActualDensity μ
  | 0 => f₀
  | k+1 => transportDensity μ (w k) (fun q=>actualResidual μ (cancellationInput w f₀ k q))

def cancellationResidual (w:ℕ→I→I→ℝ) (f₀:I→ActualDensity μ) (k:ℕ) (p:I):ActualDensity μ:=
  actualResidual μ (cancellationInput μ w f₀ k p)
def cancellationError (w:ℕ→I→I→ℝ) (f₀:I→ActualDensity μ) (k:ℕ) (p:I):ActualDensity μ:=
  actualError μ (cancellationInput μ w f₀ k p)

def rawMultiscaleDensity (w:ℕ→I→I→ℝ) (f₀:I→ActualDensity μ):ℕ→I→ActualDensity μ
  | 0 => f₀
  | k+1 => transportDensity μ (w k) (rawMultiscaleDensity w f₀ k)

/-- The zero-total-mass property is retained at every cancellation step,
and the one-sign residual carries exactly the transported raw mass. -/
theorem cancellationError_zero (w:ℕ→I→I→ℝ) (f₀:I→ActualDensity μ) (k:ℕ) (p:I):
    (∫y,(cancellationError μ w f₀ k p).val y ∂μ)=0:=
  (actualDensitySplit μ _).zero_err

theorem cancellationResidual_mass (w:ℕ→I→I→ℝ) (f₀:I→ActualDensity μ):
    ∀k p,(∫ y,(cancellationResidual μ w f₀ k p).val y ∂μ)=
      ∫y,(rawMultiscaleDensity μ w f₀ k p).val y ∂μ := by
  intro k
  induction k with
  | zero =>
    intro p
    exact (actualDensitySplit μ (f₀ p)).rem_mass
  | succ k ih =>
    intro p
    rw [show (∫y,(cancellationResidual μ w f₀ (k+1) p).val y ∂μ)=
      ∫y,(cancellationInput μ w f₀ (k+1) p).val y ∂μ from (actualDensitySplit μ _).rem_mass]
    change (∫y,∑q,w k p q*(cancellationResidual μ w f₀ k q).val y ∂μ)=
      ∫y,∑q,w k p q*(rawMultiscaleDensity μ w f₀ k q).val y ∂μ
    rw [integral_finset_sum _ (fun q _=>(cancellationResidual μ w f₀ k q).integrable_val.const_mul _),
      integral_finset_sum _ (fun q _=>(rawMultiscaleDensity μ w f₀ k q).integrable_val.const_mul _)]
    simp_rw [integral_const_mul,ih]

lemma cancellationResidual_sign (w:ℕ→I→I→ℝ) (f₀:I→ActualDensity μ) (k:ℕ) (p:I)
    (h:0≤∫y,(rawMultiscaleDensity μ w f₀ k p).val y ∂μ):
    ∀y,0≤(cancellationResidual μ w f₀ k p).val y := by
  rw [←cancellationResidual_mass μ w f₀ k p] at h
  have H : 0≤∫y,(cancellationInput μ w f₀ k p).val y ∂μ :=
    (show (∫y,(cancellationResidual μ w f₀ k p).val y ∂μ)=_ from (actualDensitySplit μ _).rem_mass) ▸ h
  exact (actualDensitySplit μ _).rem_nonneg H

/-- Actual support nesting of all errors and remainders along the
literal parent coefficient transport. -/
theorem cancellation_support (w:ℕ→I→I→ℝ) (f₀:I→ActualDensity μ)
    (S:ℕ→I→Set Y) (hS:∀p,Function.support (f₀ p).val⊆S 0 p)
    (hNest:∀k p q,w k p q≠ 0 → S k q⊆S (k+1) p):
    ∀k p,Function.support (cancellationResidual μ w f₀ k p).val⊆S k p ∧
      Function.support (cancellationError μ w f₀ k p).val⊆S k p := by
  have hi : ∀k p,Function.support (cancellationInput μ w f₀ k p).val⊆S k p := by
    intro k
    induction k with
    | zero => exact hS
    | succ k ih =>
      intro p y hy
      by_contra hnot
      apply hy
      change ∑q,w k p q*(cancellationResidual μ w f₀ k q).val y=0
      apply sum_eq_zero
      intro q _
      by_cases hw:w k p q=0
      · simp [hw]
      · have hz:(cancellationResidual μ w f₀ k q).val y=0:=by
          exact not_not.mp (fun hne=>hnot (hNest k p q hw (ih q ((actualDensitySplit μ _).rem_support hne))))
        rw [hz,mul_zero]
  intro k p
  exact ⟨(actualDensitySplit μ _).rem_support.trans (hi k p),(actualDensitySplit μ _).err_support.trans (hi k p)⟩

def totalDensityNorm (f:I→ActualDensity μ):ℝ:=∑p,∫ y,|(f p).val y| ∂μ

lemma totalDensityNorm_nonneg (f:I→ActualDensity μ):0≤totalDensityNorm μ f:=
  sum_nonneg fun p _=>integral_nonneg fun _=>abs_nonneg _

lemma totalDensityNorm_split (w:ℕ→I→I→ℝ) (f₀:I→ActualDensity μ) (k:ℕ):
    totalDensityNorm μ (cancellationResidual μ w f₀ k)+totalDensityNorm μ (cancellationError μ w f₀ k)=
      totalDensityNorm μ (cancellationInput μ w f₀ k) := by
  unfold totalDensityNorm
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  exact densitySplit_norm (actualDensitySplit μ _)

lemma totalDensityNorm_transport (w:I→I→ℝ) (f:I→ActualDensity μ)
    (hw:∀p q,0≤w p q) (hc:∀q,∑p,w p q=1):
    totalDensityNorm μ (transportDensity μ w f)≤totalDensityNorm μ f:=by
  unfold totalDensityNorm
  have hbound (p:I):(∫y,|(transportDensity μ w f p).val y| ∂μ)≤∑q,w p q*(∫y,|(f q).val y| ∂μ) := by
    have H:=integral_mono (transportDensity μ w f p).integrable_val.abs
      (integrable_finset_sum _ (fun q _=>(f q).integrable_val.abs.const_mul (w p q)))
      (fun y=>by
        change |∑q,w p q*(f q).val y|≤∑q,w p q*|(f q).val y|
        refine (abs_sum_le_sum_abs _ _).trans_eq ?_
        apply sum_congr rfl
        intro q _
        rw [abs_mul,abs_of_nonneg (hw p q)])
    rw [integral_finset_sum _ (fun q _=>(f q).integrable_val.abs.const_mul (w p q))] at H
    simp_rw [integral_const_mul] at H
    exact H
  refine (sum_le_sum fun p _=>hbound p).trans_eq ?_
  exact sum_refinement_columns w (fun q=>∫y,|(f q).val y| ∂μ) hc

/-- Full finite multiscale scalar error budget, not just a one-level
conditional split: the actual recursive cancellation and its total
variation are constructed in this file. -/
theorem full_cancellation_budget (w:ℕ→I→I→ℝ) (f₀:I→ActualDensity μ)
    (hw:∀k p q,0≤w k p q) (hc:∀k q,∑p,w k p q=1):
    ∀N,(∑k∈range (N+1),totalDensityNorm μ (cancellationError μ w f₀ k))+
      totalDensityNorm μ (cancellationResidual μ w f₀ N)≤totalDensityNorm μ f₀ := by
  apply cancellation_telescoping
  · exact fun _=>totalDensityNorm_nonneg μ _
  · exact fun _=>totalDensityNorm_nonneg μ _
  · have H:=totalDensityNorm_split μ w f₀ 0
    change _+_=totalDensityNorm μ f₀ at H
    linarith
  · intro k
    have H:=totalDensityNorm_split μ w f₀ (k+1)
    have H':=totalDensityNorm_transport μ (w k) (cancellationResidual μ w f₀ k) (hw k) (hc k)
    change totalDensityNorm μ (cancellationInput μ w f₀ (k+1))≤_ at H'
    linarith

end
end R17
