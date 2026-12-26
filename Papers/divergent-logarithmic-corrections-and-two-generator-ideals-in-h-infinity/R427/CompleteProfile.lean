import R427.ActualHardyMultiplierExistence
namespace R427
open Set Filter Complex Finset Metric Topology
open scoped BigOperators ComplexInnerProductSpace ENNReal
noncomputable section
open Classical
set_option maxHeartbeats 3000000
local notation "conj" => starRingEnd ℂ
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The precise conditional profile statement, with the genuine bounded
Hardy multiplication operator constructed from F. -/
theorem paper_general_profile_bound {F : ℂ→(E→L[ℂ] ℂ)} (hF : DifferentiableOn ℂ F unitDisk)
    (hbound : ∀ z∈unitDisk,‖F z‖≤1)
    {τ : ℂ→ℂ} (hτ : DifferentiableOn ℂ τ unitDisk)
    (w : ℕ→ℝ) (hw : ∀ n,0≤w n) (hws : Summable w) (htotal : ∑' n,w n≤1)
    {c K : ℝ} (hc : 0<c) (hK : 0<K)
    (horder : ∀ u : L2Seq ℂ,c*(∑' n,cumulativeMass w n*‖u n‖^2)≤
      ‖(actualHardyRowMultiplier F hF 1 (by norm_num) hbound).adjoint u‖^2)
    (hFprofile : ∀ z∈unitDisk,‖F z‖^2≤K*radialProfile w ‖z‖)
    (hgate : ∀ z∈unitDisk,‖τ z‖≤‖F z‖^2) :
    ∃ G : ℂ→E,DifferentiableOn ℂ G unitDisk ∧
      (∀ z∈unitDisk,‖G z‖≤17*K/Real.sqrt c) ∧ ∀ z∈unitDisk,F z (G z)=τ z :=
  paper_general_toeplitz_profile hτ _ (actualHardyRowMultiplier_eval F hF 1 (by norm_num) hbound)
    w hw hws htotal hc hK horder hFprofile hgate

/-- Common bounded scalar factor for general coefficient Riesz profiles;
normalization and removable-zero extension are fully internal. -/
theorem paper_riesz_common_scalar_factor {F : ℂ→(E→L[ℂ] ℂ)} (hF : DifferentiableOn ℂ F unitDisk)
    (hFbound : ∀ z∈unitDisk,‖F z‖≤1) {c K : ℝ} (hc : 0<c) (hK : 0<K) (hR : ActualCoeffRiesz F c K)
    {h τ : ℂ→ℂ} (hh : DifferentiableOn ℂ h unitDisk) (hτ : DifferentiableOn ℂ τ unitDisk)
    {M : ℝ} (hM : 0≤M) (hhbound : ∀ z∈unitDisk,‖h z‖≤M)
    (hgate : ∀ z∈unitDisk,‖τ z‖≤‖h z • F z‖^2) :
    ∃ G : ℂ→E,DifferentiableOn ℂ G unitDisk ∧
      (∀ z∈unitDisk,‖G z‖≤17*K/Real.sqrt c*M) ∧ ∀ z∈unitDisk,(h z • F z) (G z)=τ z := by
  by_cases hn : EqOn h 0 unitDisk
  · refine ⟨0,differentiableOn_const _,fun z hz=>by simp; positivity,?_⟩
    intro z hz
    have hh0 : h z=0 := hn hz
    have H : ‖τ z‖≤0 := by simpa [norm_smul,hh0] using hgate z hz
    have hτ0 : τ z=0 := norm_eq_zero.mp (le_antisymm H (norm_nonneg _))
    simp [hh0,hτ0]
  · obtain ⟨τ0,hτ0,hgate0,hdiv⟩ := target_div_scalar_square hF hFbound hh hτ hn hgate
    obtain ⟨G0,hG0,hGn,hEq⟩ := paper_riesz_profile_bound hF hFbound hc hK hR hτ0 hgate0
    refine ⟨fun z=>h z • G0 z,hh.smul hG0,?_,?_⟩
    · intro z hz
      rw [norm_smul,mul_comm]
      exact mul_le_mul (hGn z hz) (hhbound z hz) (norm_nonneg _) (by positivity)
    · intro z hz
      rw [ContinuousLinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,hEq z hz,← mul_assoc,← pow_two]
      exact hdiv z hz

/-- Larger powers are covered by the same quadratic theorem. -/
theorem paper_radial_all_larger_powers {F : ℂ→(E→L[ℂ] ℂ)} (hF : DifferentiableOn ℂ F unitDisk)
    (hrad : IsRadialNorm F) (hFbound : ∀ z∈unitDisk,‖F z‖≤1)
    {τ : ℂ→ℂ} (hτ : DifferentiableOn ℂ τ unitDisk)
    {q : ℝ} (hq : 2≤q) (hgate : ∀ z∈unitDisk,‖τ z‖≤‖F z‖^q) :
    ∃ G : ℂ→E,DifferentiableOn ℂ G unitDisk ∧
      (∀ z∈unitDisk,‖G z‖≤17) ∧ ∀ z∈unitDisk,F z (G z)=τ z := by
  apply paper_radial_row_theorem hF hrad hFbound hτ
  intro z hz
  refine (hgate z hz).trans ?_
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) (hFbound _ hz) (by norm_num) (by exact_mod_cast hq)
end
end R427
