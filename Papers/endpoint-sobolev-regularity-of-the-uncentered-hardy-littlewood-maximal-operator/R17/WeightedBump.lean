import R17.CenterBump
import R17.ProductIBP

namespace R17
open MeasureTheory Set Metric Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {d:ℕ}

def bumpNormConstant (d:ℕ) (ρ:ℝ):ℝ :=
  (∫ z:X d,rawBump ρ z ∂volume)⁻¹

lemma normalizedBump_uniform_lipschitz {ρ:ℝ} (hρ:0<ρ) :
    LipschitzWith ⟨bumpNormConstant d ρ,inv_nonneg.mpr (rawBump_integral_pos (d:=d) hρ).le⟩
      (normalizedBump (d:=d) ρ) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change |bumpNormConstant d ρ*rawBump ρ x-
    bumpNormConstant d ρ*rawBump ρ y|≤bumpNormConstant d ρ*dist x y
  have hc : 0≤bumpNormConstant d ρ := inv_nonneg.mpr (rawBump_integral_pos (d:=d) hρ).le
  rw [←mul_sub,abs_mul,abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left
    (by simpa [Real.dist_eq] using (rawBump_lipschitz ρ).dist_le_mul x y)
    (inv_nonneg.mpr (rawBump_integral_pos (d:=d) hρ).le)

lemma normalizedBump_uniform_bound {ρ:ℝ} (hρ:0<ρ) (z:X d):
    ‖normalizedBump ρ z‖≤bumpNormConstant d ρ*ρ := by
  change |bumpNormConstant d ρ*rawBump ρ z|≤_
  have hc : 0≤bumpNormConstant d ρ:=inv_nonneg.mpr (rawBump_integral_pos (d:=d) hρ).le
  rw [abs_mul,abs_of_nonneg hc,abs_of_nonneg (show 0≤rawBump ρ z from le_max_left _ _)]
  apply mul_le_mul_of_nonneg_left _ hc
  exact max_le hρ.le (by linarith [norm_nonneg z])

/-- Clipped velocity coefficient with an actual normalized tent density.
Clipping only outside the support preserves the exact product, while
proving true global compact support, boundedness, positivity and a
uniform Lipschitz constant. -/
def weightedBump (ρ M:ℝ) (A:X d→ℝ) (z:X d):ℝ :=
  normalizedBump ρ z*max 0 (min M (A z))

theorem weightedBump_properties {ρ:ℝ} (hρ:0<ρ) (M:ℝ≥0)
    {A:X d→ℝ} {K:ℝ≥0} (hA:LipschitzWith K A)
    (hAB:∀ z∈ball (0:X d) ρ,0≤A z ∧ A z≤M) :
    (∀ z,weightedBump ρ M A z=normalizedBump ρ z*A z) ∧
    HasCompactSupport (weightedBump ρ M A) ∧
    (Function.support (weightedBump ρ M A)⊆ball 0 ρ) ∧
    (∀ z,0≤weightedBump ρ M A z) ∧
    Integrable (weightedBump ρ M A) volume ∧
    (∫ z,weightedBump ρ M A z ∂volume)≤M ∧
    LipschitzWith
      (⟨bumpNormConstant d ρ*ρ,mul_nonneg (inv_nonneg.mpr (rawBump_integral_pos (d:=d) hρ).le) hρ.le⟩ *K+
        M*⟨bumpNormConstant d ρ,inv_nonneg.mpr (rawBump_integral_pos (d:=d) hρ).le⟩)
      (weightedBump ρ M A) := by
  let ψ:=normalizedBump (d:=d) ρ
  let B:X d→ℝ:=fun z=>max 0 (min (M:ℝ) (A z))
  have hp:=normalizedBump_properties (d:=d) hρ
  have hB0 (z:X d):0≤B z:=le_max_left _ _
  have hB1 (z:X d):B z≤M:=max_le M.coe_nonneg (min_le_left _ _)
  have hBlip : LipschitzWith K B := (hA.const_min _).const_max _
  have hN : ∀ z,0≤weightedBump ρ M A z := fun z=>mul_nonneg (hp.1 z) (hB0 z)
  have hS : HasCompactSupport (weightedBump ρ M A) := hp.2.2.2.1.mul_right
  have hLip:=bounded_lipschitz_mul (F:=⟨bumpNormConstant d ρ*ρ,mul_nonneg (inv_nonneg.mpr (rawBump_integral_pos (d:=d) hρ).le) hρ.le⟩)
    (G:=M) (normalizedBump_uniform_lipschitz (d:=d) hρ)
    hBlip (normalizedBump_uniform_bound (d:=d) hρ)
    (fun z=>by rw [Real.norm_of_nonneg (hB0 z)];exact hB1 z)
  have hI:Integrable (weightedBump ρ M A) volume :=
    hLip.continuous.integrable_of_hasCompactSupport hS
  refine ⟨?_,hS,?_,hN,hI,?_,hLip⟩
  · intro z
    by_cases hz:z∈ball (0:X d) ρ
    · unfold weightedBump
      rw [min_eq_right (hAB z hz).2,max_eq_right (hAB z hz).1]
    · have hz':normalizedBump ρ z=0:=by
        by_contra hn
        exact hz (hp.2.2.2.2.1 hn)
      simp [weightedBump,hz']
  · intro z hz
    apply hp.2.2.2.2.1
    intro hz'
    exact hz (by simp [weightedBump,hz'])
  · have hmon := integral_mono hI (hp.2.1.mul_const (M:ℝ)) (fun z=>by
      change ψ z*B z≤ψ z*(M:ℝ)
      exact mul_le_mul_of_nonneg_left (hB1 z) (hp.1 z))
    rw [integral_mul_const,hp.2.2.1,one_mul] at hmon
    exact hmon

end
end R17
