import R17.ScalarCancellation
import R17.RefinementDefect

namespace R17
open MeasureTheory Finset Set Real
open scoped BigOperators ENNReal NNReal Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
variable {P Q:Type*} [Fintype P] [Fintype Q]

def scalarIncoming (w:P→Q→ℝ) (ρ:Q→Z→ℝ) (p:P) (x:Z):ℝ :=
  ∑ q,w p q*ρ q x

lemma incoming_integrable (w:P→Q→ℝ) {ρ:Q→Z→ℝ}
    (hr:∀q,Integrable (ρ q) μ) (p:P):
    Integrable (scalarIncoming w ρ p) μ := by
  unfold scalarIncoming
  exact integrable_finset_sum _ (fun q _=>(hr q).const_mul _)

/-- Actual parent density split after receiving fine residuals. Exact
zero-mass errors and one-sign remainder are constructed by DensitySplit
at every parent. The sum of parent norms pays no more than the child
remainder total under the true column-stochastic coefficients. -/
theorem scalar_cancellation_step (w:P→Q→ℝ) {ρ:Q→Z→ℝ}
    (hr:∀q,Integrable (ρ q) μ) (hw:∀p q,0≤w p q)
    (hc:∀q,∑ p,w p q=1):
    ∃ S:(p:P)→DensitySplit μ (scalarIncoming w ρ p),
      (∑ p,((∫ x,|(S p).err x| ∂μ)+(∫ x,|(S p).rem x| ∂μ)))≤
      ∑ q,∫ x,|ρ q x| ∂μ := by
  have hS (p:P):Nonempty (DensitySplit μ (scalarIncoming w ρ p)) :=
    density_split (incoming_integrable w hr p)
  let S:(p:P)→DensitySplit μ (scalarIncoming w ρ p):=fun p=>Classical.choice (hS p)
  refine ⟨S,?_⟩
  have he (p:P) :
      (∫ x,|(S p).err x| ∂μ)+(∫ x,|(S p).rem x| ∂μ) =
        ∫ x,|scalarIncoming w ρ p x| ∂μ := by
    rw [add_comm,densitySplit_norm]
  simp_rw [he]
  have hbound (p:P) :
      (∫ x,|scalarIncoming w ρ p x| ∂μ)≤∑ q,w p q*(∫ x,|ρ q x| ∂μ) := by
    have hi : Integrable (fun x=>∑ q,w p q*|ρ q x|) μ :=
      integrable_finset_sum _ (fun q _=>(hr q).abs.const_mul _)
    have H := integral_mono (incoming_integrable w hr p).abs hi (fun x=>by
      unfold scalarIncoming
      refine (abs_sum_le_sum_abs _ _).trans_eq ?_
      apply sum_congr rfl;intro q hq
      rw [abs_mul,abs_of_nonneg (hw p q)])
    rw [integral_finset_sum] at H
    · simp_rw [integral_const_mul] at H
      exact H
    · exact fun q _=>(hr q).abs.const_mul _
  refine (sum_le_sum fun p _=>hbound p).trans_eq ?_
  exact sum_refinement_columns w (fun q=>∫ x,|ρ q x| ∂μ) hc

/-- Exact global scalar cancellation accounting for finitely many
successive levels, once the actual one-step density splits are taken.
No geometric growth in N is lost. -/
theorem cancellation_telescoping (Rem Err:ℕ→ℝ) {V:ℝ}
    (hR:∀k,0≤Rem k) (hE:∀k,0≤Err k)
    (h0:Err 0+Rem 0≤V)
    (hstep:∀k,Err (k+1)+Rem (k+1)≤Rem k) :
    ∀ k, (∑ l∈range (k+1),Err l)+Rem k≤V := by
  intro k
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    rw [sum_range_succ]
    linarith [hstep k]

/-- Geometric upper majorant for the square-root scale tail charge (sqrt (1/2) < 3/4), uniform over N. This is the
scalar sum in source (5.4) after the true column transport. -/
theorem geometric_half_charge (E:ℕ→ℝ) (N:ℕ) (hE:∀k,0≤E k) :
    (∑ l∈range N, E l*(∑ k∈range (l+1),(3/4:ℝ)^(l-k)))≤
      4*∑ l∈range N,E l := by
  rw [mul_sum]
  apply sum_le_sum
  intro l hl
  have hG:(∑ k∈range (l+1),(3/4:ℝ)^(l-k))≤4:=by
    have hs : (∑ k∈range (l+1),(3/4:ℝ)^(l-k)) =
        ∑ k∈range (l+1),(3/4:ℝ)^k:=by
      simpa using (sum_range_reflect (fun k=>(3/4:ℝ)^k) (l+1))
    rw [hs]
    have H:=geom_sum_mul (3/4:ℝ) (l+1)
    nlinarith [pow_nonneg (by norm_num : 0≤(3/4:ℝ)) (l+1)]
  nlinarith [mul_le_mul_of_nonneg_left hG (hE l)]

end
end R17
