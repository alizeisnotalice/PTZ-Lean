import R17.SingleScaleReverse
import R17.BandScaling

namespace R17
open MeasureTheory MeasureTheory.Measure Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical Pointwise Gradient
noncomputable section
set_option maxHeartbeats 1500000
variable {n:ℕ}

lemma gradient_dilate {G:X (n+1)→ℝ} {s:ℝ} (hs:s≠0) (x:X (n+1)):
    gradient (dilateInput s G) x=s • gradient G (s • x) := by
  unfold gradient
  rw [fderiv_dilate hs,map_smul]

lemma dilateInput_compact {G:X (n+1)→ℝ} (hS:HasCompactSupport G)
    {s:ℝ} (hs:s≠0):HasCompactSupport (dilateInput s G) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (hS.image (continuous_const.smul continuous_id : Continuous (fun y:X (n+1)=>s⁻¹ • y)))
  intro x hx
  have hG:G (s • x)≠0:=hx
  exact ⟨s • x,subset_tsupport G hG,by simp [smul_smul,hs]⟩

lemma dilateInput_lipschitz {G:X (n+1)→ℝ} {K:ℝ≥0}
    (hG:LipschitzWith K G) {s:ℝ} (hs:0<s):
    LipschitzWith (K*⟨s,hs.le⟩) (dilateInput s G) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h:=hG.dist_le_mul (s • x) (s • y)
  change dist (G (s • x)) (G (s • y))≤_
  rw [show dist (s • x) (s • y)=s*dist x y by
    rw [dist_eq_norm,←smul_sub,norm_smul,Real.norm_of_nonneg hs.le,←dist_eq_norm]] at h
  simpa only [NNReal.coe_mul,NNReal.coe_mk,mul_assoc] using h

lemma dilateInput_contDiff {G:X (n+1)→ℝ} {k:WithTop ℕ∞}
    (hG:ContDiff ℝ k G) (s:ℝ) : ContDiff ℝ k (dilateInput s G) :=
  hG.comp (contDiff_const.smul contDiff_id)

/-- Actual reverse cone and physical ball scale exactly under positive
Euclidean dilation. No ambiguity involving centered vs non-centered
maximal or absolute value is introduced. -/
theorem reverseConeSet_dilate {G:X (n+1)→ℝ} {s:ℝ} (hs:0<s)
    (a v:X (n+1)) (R η:ℝ) :
    reverseConeSet (dilateInput s G) (s⁻¹ • a) v R η =
      (fun x:X (n+1)=>s • x) ⁻¹' reverseConeSet G a v (s*R) η := by
  ext x
  change (x∈closedBall (s⁻¹ • a) R ∧
      @inner ℝ _ _ v (gradient (dilateInput s G) x)≤η*‖gradient (dilateInput s G) x‖) ↔
    (s • x∈closedBall a (s*R) ∧
      @inner ℝ _ _ v (gradient G (s • x))≤η*‖gradient G (s • x)‖)
  rw [gradient_dilate hs.ne',real_inner_smul_right,norm_smul,Real.norm_of_nonneg hs.le]
  have he : s • (x-s⁻¹ • a)=s • x-a:=by simp [smul_sub,smul_smul,hs.ne']
  have hball : x∈closedBall (s⁻¹ • a) R↔s • x∈closedBall a (s*R) := by
    rw [mem_closedBall,mem_closedBall,dist_eq_norm,dist_eq_norm,←he,
      norm_smul,Real.norm_of_nonneg hs.le,mul_le_mul_left hs]
  rw [hball,show η*(s*‖gradient G (s • x)‖)=s*(η*‖gradient G (s • x)‖) by ring,
    mul_le_mul_left hs]

/-- Physical scaling identity of the full reverse-gradient integral,
using the actual Euclidean Haar Jacobian. -/
theorem reverseGradient_integral_dilate {G:X (n+1)→ℝ} {s:ℝ} (hs:0<s)
    (a v:X (n+1)) (R η:ℝ):
    (∫x in reverseConeSet (dilateInput s G) (s⁻¹ • a) v R η,
       ‖gradient (dilateInput s G) x‖ ∂volume)=
       (s*(s^(n+1))⁻¹)*(∫x in reverseConeSet G a v (s*R) η,
       ‖gradient G x‖ ∂volume) := by
  let S:=reverseConeSet (dilateInput s G) (s⁻¹ • a) v R η
  let S':=reverseConeSet G a v (s*R) η
  have hS : s • S=S':=by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      change x∈reverseConeSet (dilateInput s G) (s⁻¹ • a) v R η at hx
      rw [reverseConeSet_dilate hs] at hx
      exact hx
    · intro hy
      have hx:s⁻¹ • y∈S:=by
        change s⁻¹ • y∈reverseConeSet (dilateInput s G) (s⁻¹ • a) v R η
        rw [reverseConeSet_dilate hs]
        change s • (s⁻¹ • y)∈S'
        simpa [smul_smul,hs.ne'] using hy
      exact ⟨s⁻¹ • y,hx,by simp [smul_smul,hs.ne']⟩
  change (∫x in S,‖gradient (dilateInput s G) x‖ ∂volume)=_
  simp_rw [gradient_dilate hs.ne',norm_smul,Real.norm_of_nonneg hs.le]
  rw [integral_const_mul]
  have hJac:=Measure.setIntegral_comp_smul_of_pos (volume:Measure (X (n+1)))
    (fun y=>‖gradient G y‖) S hs
  simp only [finrank_euclideanSpace_fin,smul_eq_mul] at hJac
  rw [hJac,hS]
  ring

end
end R17
