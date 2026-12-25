import R17.BallBands
import R17.DropBudget
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

namespace R17
open MeasureTheory MeasureTheory.Measure Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical Pointwise
noncomputable section
set_option maxHeartbeats 1700000
variable {d:ℕ} [Nonempty (Fin d)]

/-- Physical dilation of the actual input; no abstract scale-invariance
hypothesis. -/
def dilateInput (s:ℝ) (g:X d→ℝ) (x:X d):ℝ:=g (s • x)

theorem unitAvg_dilate (s:ℝ) (g:X d→ℝ) (c:X d) (r:ℝ) :
    unitAvg (dilateInput s g) c r=unitAvg g (s • c) (s*r) := by
  unfold unitAvg dilateInput R136.ballAvg
  congr 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  change g (s • (c+r • x))=g (s • c+(s*r) • x)
  rw [smul_add,smul_smul]

/-- Exact dilation of the genuine continuum-centre radius-band operator. -/
theorem signedBand_dilate (s:ℝ) (g:X d→ℝ) (J:Set ℝ) (α:ℝ) (x:X d) :
    signedBand J α (dilateInput s g) x=
      signedBand ((fun r=>s*r) '' J) α g (s • x) := by
  unfold signedBand
  congr 1
  ext a
  constructor
  · rintro ⟨p,hp,rfl⟩
    refine ⟨(s*p.1,p.2),⟨⟨p.1,hp.1,rfl⟩,hp.2⟩,?_⟩
    unfold bandValue
    rw [unitAvg_dilate,smul_sub,smul_smul]
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨r,hr,hpr⟩:=hp.1
    refine ⟨(r,p.2),⟨hr,hp.2⟩,?_⟩
    unfold bandValue
    rw [unitAvg_dilate,smul_sub,smul_smul]
    change s*r=p.1 at hpr
    change unitAvg g (s • x-(s*r) • p.2) (s*r)=_
    rw [hpr]

/-- True directional derivative of the dilated input at every original
differentiability point. -/
theorem fderiv_dilate_at {g:X d→ℝ} (s:ℝ) (x:X d)
    (hg:DifferentiableAt ℝ g (s • x)) :
    fderiv ℝ (dilateInput s g) x=s • fderiv ℝ g (s • x) := by
  have H:=hg.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul s)
  have hEq : (fderiv ℝ g (s • x)).comp (s • ContinuousLinearMap.id ℝ (X d)) =
      s • fderiv ℝ g (s • x) := by
    ext v
    simp
  exact H.fderiv.trans hEq

theorem unit_band_differentiable_dilation {g:X d→ℝ} {s:ℝ} (hs:s≠0)
    (x:X d) :
    DifferentiableAt ℝ (dilateInput s g) x↔DifferentiableAt ℝ g (s • x) := by
  constructor
  · intro hd
    have he:s⁻¹ • s • x=x:=by simp [smul_smul,hs]
    have H':DifferentiableAt ℝ (fun y=>dilateInput s g (s⁻¹ • y)) (s • x):=by
      rw [←he] at hd
      exact hd.comp (s • x) ((hasFDerivAt_id (s • x)).const_smul s⁻¹).differentiableAt
    have hh:(fun y=>dilateInput s g (s⁻¹ • y))=g:=by funext y;simp [dilateInput,smul_smul,hs]
    rw [hh] at H'
    exact H'
  · intro hg
    exact hg.comp x ((hasFDerivAt_id x).const_smul s).differentiableAt

theorem fderiv_dilate {g:X d→ℝ} {s:ℝ} (hs:s≠0) (x:X d):
    fderiv ℝ (dilateInput s g) x=s • fderiv ℝ g (s • x) := by
  by_cases h:DifferentiableAt ℝ g (s • x)
  · exact fderiv_dilate_at s x h
  · rw [fderiv_zero_of_not_differentiableAt h,
        fderiv_zero_of_not_differentiableAt (mt (unit_band_differentiable_dilation hs x).mp h),smul_zero]

/-- Exact Haar Jacobian for real signed directional densities. -/
theorem integral_dilateDensity (f:X d→ℝ) {s:ℝ} (hs:0<s):
    (∫ x,s*f (s • x) ∂volume)=(s*(s^d)⁻¹)*(∫x,f x ∂volume) := by
  rw [integral_const_mul]
  have H:=Measure.integral_comp_smul_of_nonneg (volume:Measure (X d)) f s (hR:=hs.le)
  simp only [finrank_euclideanSpace_fin,smul_eq_mul] at H
  rw [H]
  ring

theorem abs_integral_dilateDensity (f:X d→ℝ) {s:ℝ} (hs:0<s):
    (∫ x,|s*f (s • x)| ∂volume)=(s*(s^d)⁻¹)*(∫x,|f x| ∂volume) := by
  simp_rw [abs_mul,abs_of_pos hs]
  exact integral_dilateDensity (fun x=>|f x|) hs

end
end R17
