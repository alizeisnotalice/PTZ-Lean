import R17.BandScaling

namespace R17
open MeasureTheory Set Metric Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1300000
variable {d:ℕ} [Nonempty (Fin d)]

def dilateDensity (s:ℝ) (β:X d→ℝ) (x:X d):ℝ:=s*β (s • x)

lemma dilateDensity_integrable {β:X d→ℝ} (hβ:Integrable β volume)
    {s:ℝ} (hs:s≠0):Integrable (dilateDensity s β) volume :=
  (hβ.comp_smul hs).const_mul s

/-- Actual normalized density error at scale one, from physical scale s,
with the same dimensionless error scale h and exact Haar factor. -/
def normalizeDensityError {β:X d→ℝ} {s D:ℝ} (hs:0<s)
    (E:DensityError β (s*D)) : DensityError (dilateDensity s β) D := by
  refine ⟨dilateDensity_integrable E.integrable hs.ne',E.scale,E.scale_pos,E.scale_le,
    s⁻¹ • E.anchor,?_,?_⟩
  · intro x hx
    have hβ:β (s • x)≠0:=by
      intro hz
      exact hx (by simp [dilateDensity,hz])
    have H:=E.support_diameter (s • x) hβ
    rw [dist_eq_norm] at H
    have he : s • (x-s⁻¹ • E.anchor)=s • x-E.anchor:=by
      simp [smul_sub,smul_smul,hs.ne']
    rw [←he,norm_smul,Real.norm_of_nonneg hs.le] at H
    rw [dist_eq_norm]
    exact le_of_mul_le_mul_left (by simpa [mul_assoc] using H) hs
  · intro hsmall
    unfold dilateDensity
    rw [integral_dilateDensity β hs,E.zero_mass hsmall,mul_zero]

/-- Both sides of the single-scale drop/cancellation bound scale by the
same genuine Euclidean derivative-volume factor. -/
theorem normalizeDensityError_cost {β:X d→ℝ} {s D:ℝ} (hs:0<s)
    (E:DensityError β (s*D)):
    errorCost (normalizeDensityError hs E)=(s*(s^d)⁻¹)*errorCost E := by
  unfold errorCost
  have he : (normalizeDensityError hs E).scale=E.scale:=rfl
  rw [he]
  change Real.sqrt E.scale*(∫x,|s*β (s • x)| ∂volume)=_
  rw [abs_integral_dilateDensity β hs]
  ring

end
end R17
