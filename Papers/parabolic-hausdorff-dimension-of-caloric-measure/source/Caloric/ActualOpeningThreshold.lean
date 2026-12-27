import Caloric.ActualContactCover
import Caloric.ActualLiteralRateLemma
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Lipschitz

/-! Actual contact threshold on a physical graph. The positive-part
Rayleigh maximum is taken over the genuine Euclidean unit ball;
because a0≥1 this gives exactly the same opening as the top
eigenvalue on the unit sphere, including negative Hessians. Draft. -/
noncomputable section
open scoped Topology InnerProductSpace BigOperators
namespace Caloric.Actual
open Real Set Filter Metric

def rayleighSet {n : ℕ} (A : Spatial n→L[ℝ] Spatial n) : Set ℝ :=
  (fun e=>⟪A e,e⟫_ℝ) '' closedBall (0:Spatial n) 1

def rayleighMax {n : ℕ} (A : Spatial n→L[ℝ] Spatial n) : ℝ := sSup (rayleighSet A)

theorem rayleighSet_nonempty {n : ℕ} (A : Spatial n→L[ℝ] Spatial n) :
    (rayleighSet A).Nonempty :=
  ⟨0,0,by simp,by simp⟩

theorem rayleigh_inner_bound {n : ℕ} (A : Spatial n→L[ℝ] Spatial n)
    (e : Spatial n) :
    |⟪A e,e⟫_ℝ|≤‖A‖*‖e‖^2 := by
  change ‖⟪A e,e⟫_ℝ‖≤_
  calc
    _ ≤ ‖A e‖*‖e‖ := norm_inner_le_norm _ _
    _ ≤ (‖A‖*‖e‖)*‖e‖ := mul_le_mul_of_nonneg_right (A.le_opNorm e) (norm_nonneg _)
    _ = _ := by ring

theorem rayleighSet_bddAbove {n : ℕ} (A : Spatial n→L[ℝ] Spatial n) :
    BddAbove (rayleighSet A) := by
  refine ⟨‖A‖,?_⟩
  rintro _ ⟨e,he,rfl⟩
  rw [mem_closedBall,dist_zero_right] at he
  have hsq : ‖e‖^2≤1 := by nlinarith [norm_nonneg e]
  calc
    ⟪A e,e⟫_ℝ ≤ |⟪A e,e⟫_ℝ| := le_abs_self _
    _ ≤ ‖A‖*‖e‖^2 := rayleigh_inner_bound A e
    _ ≤ ‖A‖ := by simpa using mul_le_mul_of_nonneg_left hsq (norm_nonneg A)

theorem rayleighMax_le_iff {n : ℕ} (A : Spatial n→L[ℝ] Spatial n) {a : ℝ}
    (ha : 0≤a) :
    rayleighMax A≤a ↔ ∀ e,⟪A e,e⟫_ℝ≤a*‖e‖^2 := by
  constructor
  · intro h e
    by_cases he:e=0
    · simp [he]
    have hen : 0<‖e‖ := norm_pos_iff.mpr he
    let u := ‖e‖⁻¹ • e
    have hu : ‖u‖=1 := by
      unfold u
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hen),inv_mul_cancel₀ hen.ne']
    have huB : u∈closedBall (0:Spatial n) 1 := by
      rw [mem_closedBall,dist_zero_right,hu]
    have hh := (le_csSup (rayleighSet_bddAbove A)
      (show ⟪A u,u⟫_ℝ∈rayleighSet A from ⟨u,huB,rfl⟩)).trans h
    have heq : ⟪A u,u⟫_ℝ=⟪A e,e⟫_ℝ/‖e‖^2 := by
      simp only [u,map_smul,real_inner_smul_left,real_inner_smul_right]
      field_simp [hen.ne']
    rw [heq] at hh
    exact (div_le_iff₀ (by positivity : 0<‖e‖^2)).mp hh
  · intro h
    apply csSup_le (rayleighSet_nonempty A)
    rintro _ ⟨e,he,rfl⟩
    rw [mem_closedBall,dist_zero_right] at he
    have hsq : ‖e‖^2≤1 := by nlinarith [norm_nonneg e]
    refine (h e).trans ?_
    simpa using mul_le_mul_of_nonneg_left hsq ha

theorem rayleighMax_diff_le {n : ℕ} (A B : Spatial n→L[ℝ] Spatial n) :
    rayleighMax A≤rayleighMax B+‖A-B‖ := by
  apply csSup_le (rayleighSet_nonempty A)
  rintro _ ⟨e,he,rfl⟩
  rw [mem_closedBall,dist_zero_right] at he
  have hB : ⟪B e,e⟫_ℝ≤rayleighMax B :=
    le_csSup (rayleighSet_bddAbove B)
      ⟨e,(by rwa [mem_closedBall,dist_zero_right]),rfl⟩
  have hd := (le_abs_self ⟪(A-B) e,e⟫_ℝ).trans (rayleigh_inner_bound (A-B) e)
  simp only [ContinuousLinearMap.sub_apply,inner_sub_left] at hd
  have hsq : ‖e‖^2≤1 := by nlinarith [norm_nonneg e]
  have hm := mul_le_mul_of_nonneg_left hsq (norm_nonneg (A-B))
  linarith

theorem rayleighMax_continuous (n : ℕ) :
    Continuous (rayleighMax : (Spatial n→L[ℝ] Spatial n)→ℝ) := by
  apply LipschitzWith.continuous (K:=1)
  apply LipschitzWith.of_dist_le_mul
  intro A B
  rw [Real.dist_eq,NNReal.coe_one,one_mul,dist_eq_norm]
  apply abs_le.mpr
  constructor
  · have h := rayleighMax_diff_le B A
    rw [norm_sub_rev] at h
    linarith
  · linarith [rayleighMax_diff_le A B]

def contactOpening {n : ℕ} (v : OrdinaryST n→ℝ) (a0 : ℝ) (z : OrdinaryST n) :=
  max a0 (max (rayleighMax (spatialHessian v z))
    (max (-timeDerivative v z) (‖spatialGradient v z‖^2/(2*v z))))

theorem contactOpening_ge {n : ℕ} (v : OrdinaryST n→ℝ) (a0 : ℝ) (z : OrdinaryST n) :
    a0≤contactOpening v a0 z := le_max_left _ _

theorem contactOpening_slope {n : ℕ} (v : OrdinaryST n→ℝ) (a0 : ℝ) (z : OrdinaryST n) :
    ‖spatialGradient v z‖^2/(2*v z)≤contactOpening v a0 z :=
  (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem contactOpening_continuous {n : ℕ} {v : OrdinaryST n→ℝ}
    (hv : ContDiff ℝ 2 v) (hv0 : ∀ z,0<v z) (a0 : ℝ) :
    Continuous (contactOpening v a0) := by
  apply continuous_const.max
  apply ((rayleighMax_continuous n).comp (spatialHessian_continuous hv)).max
  exact (timeDerivative_continuous hv).neg.max
    (((smooth_spatialGradient hv).continuous.norm.pow 2).div
      (continuous_const.mul hv.continuous) (fun w=>mul_ne_zero (by norm_num) (hv0 w).ne'))

theorem contactOpening_le_iff {n : ℕ} {v : OrdinaryST n→ℝ} {z : OrdinaryST n}
    {a0 a : ℝ} (ha0 : 1≤a0) (hv : 0<v z) :
    contactOpening v a0 z≤a ↔ contactAdmissible v a0 a z := by
  constructor
  · intro h
    rcases max_le_iff.mp h with ⟨h1,h2⟩
    rcases max_le_iff.mp h2 with ⟨hH,h3⟩
    rcases max_le_iff.mp h3 with ⟨hT,hS⟩
    refine ⟨h1,(rayleighMax_le_iff _ (by linarith)).mp hH,by linarith,?_⟩
    have hh := (div_le_iff₀ (by positivity : 0<2*v z)).mp hS
    nlinarith
  · rintro ⟨h1,hH,hT,hS⟩
    apply max_le_iff.mpr
    refine ⟨h1,max_le_iff.mpr ⟨(rayleighMax_le_iff _ (by linarith)).mpr hH,
      max_le_iff.mpr ⟨by linarith,?_⟩⟩⟩
    apply (div_le_iff₀ (by positivity : 0<2*v z)).mpr
    nlinarith

/-- All actual derivatives in the contact coordinates coincide with
the already-proved physical heat defect and gradient energy. -/
theorem contact_ordinary_jets {n : ℕ} {v : OrdinaryST n→ℝ}
    (hv : ContDiff ℝ 2 v) (z : OrdinaryST n) :
    heatDefect v z=physDefect v z ∧ ‖spatialGradient v z‖^2=physGradientSq v z := by
  constructor
  · unfold heatDefect physDefect physLap timeDerivative ordinaryPartial
    congr 1
    unfold Matrix.trace
    apply Finset.sum_congr rfl
    intro i hi
    rw [Matrix.diag_apply,HessianMatrix_apply,spatialHessian_inner hv]
    unfold ordinarySecond ordinaryPartial
    change fderiv ℝ (fderiv ℝ v) z (physSpaceDir n i) (physSpaceDir n i)=
      fderiv ℝ (fun w=>fderiv ℝ v w (physSpaceDir n i)) z (physSpaceDir n i)
    have h := ((fderiv_smooth_two hv).differentiable (by norm_num) z).hasFDerivAt
    rw [(h.clm_apply (hasFDerivAt_const (physSpaceDir n i) z)).fderiv]
    simp
  · exact (actual_spatial_gradient_energy_eq (hv.differentiable (by norm_num) z)).symm

end Caloric.Actual
