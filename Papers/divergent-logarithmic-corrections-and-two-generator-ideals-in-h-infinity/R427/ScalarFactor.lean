import R427.RieszProfile
import Mathlib.Analysis.Complex.RemovableSingularity
namespace R427
open Set Filter Complex Finset Metric Topology
open scoped BigOperators ComplexInnerProductSpace ENNReal
noncomputable section
open Classical
set_option maxHeartbeats 2500000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

lemma scalar_nonzero_punctured {h : ℂ→ℂ} (hh : DifferentiableOn ℂ h unitDisk)
    (hn : ¬ EqOn h 0 unitDisk) {z : ℂ} (hz : z∈unitDisk) :
    ∀ᶠ t in 𝓝[≠] z,h t≠0 := by
  rcases (hh.analyticOnNhd isOpen_ball z hz).eventually_eq_zero_or_eventually_ne_zero with he|he
  · exact (hn ((hh.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0:ℂ) 1).isPreconnected hz he)).elim
  · exact he

/-- Analytic division of the target by h² using the actual removable
singularity theorem, including all zeros simultaneously. -/
lemma target_div_scalar_square {F : ℂ→(E→L[ℂ] ℂ)} (hF : DifferentiableOn ℂ F unitDisk)
    (hFbound : ∀ z∈unitDisk,‖F z‖≤1)
    {h τ : ℂ→ℂ} (hh : DifferentiableOn ℂ h unitDisk) (hτ : DifferentiableOn ℂ τ unitDisk)
    (hn : ¬ EqOn h 0 unitDisk) (hgate : ∀ z∈unitDisk,‖τ z‖≤‖h z • F z‖^2) :
    ∃ τ0 : ℂ→ℂ,DifferentiableOn ℂ τ0 unitDisk ∧
      (∀ z∈unitDisk,‖τ0 z‖≤‖F z‖^2) ∧ ∀ z∈unitDisk,h z^2*τ0 z=τ z := by
  let q := fun z=>τ z/(h z)^2
  let τ0 := fun z=>if h z=0 then limUnder (𝓝[≠] z) q else q z
  have hq (z : ℂ) (hz : z∈unitDisk) (hne : h z≠0) : ‖q z‖≤‖F z‖^2 := by
    unfold q
    rw [norm_div,norm_pow]
    exact (div_le_iff₀ (pow_pos (norm_pos_iff.mpr hne) _)).2 (by
      have H := hgate z hz
      rw [norm_smul,mul_pow] at H
      simpa [mul_comm] using H)
  have hτ0 : DifferentiableOn ℂ τ0 unitDisk := by
    intro z hz
    by_cases hz0 : h z=0
    · have hP := scalar_nonzero_punctured hh hn hz
      obtain ⟨S,hS,hS'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hP
      let V := S∩unitDisk
      have hV : V∈𝓝 z := inter_mem hS (isOpen_ball.mem_nhds hz)
      have hVne : ∀ t∈V\{z},h t≠0 := by
        intro t ht
        exact hS' ⟨ht.1.1,ht.2⟩
      have hD : DifferentiableOn ℂ q (V\{z}) := by
        intro t ht
        exact ((hτ t ht.1.2).mono (fun _ hu=>hu.1.2)).div
          (((hh t ht.1.2).mono (fun _ hu=>hu.1.2)).pow _) (pow_ne_zero _ (hVne t ht))
      have hB : BddAbove (norm ∘ q '' (V\{z})) := by
        refine ⟨1,?_⟩
        rintro r ⟨t,ht,rfl⟩
        exact (hq t ht.1.2 (hVne t ht)).trans (by nlinarith [norm_nonneg (F t),hFbound t ht.1.2])
      let Q := Function.update q z (limUnder (𝓝[≠] z) q)
      have hQ := (Complex.differentiableOn_update_limUnder_of_bddAbove hV hD hB).differentiableAt hV
      have he : τ0=ᶠ[𝓝 z] Q := by
        filter_upwards [hV] with t ht
        by_cases htz : t=z
        · subst t; simp [τ0,Q,hz0]
        · have hne := hVne t ⟨ht,by simpa using htz⟩
          simp [τ0,Q,hne,htz]
      exact (hQ.congr_of_eventuallyEq he).differentiableWithinAt
    · have Hh : ContinuousAt h z := (hh.differentiableAt (isOpen_ball.mem_nhds hz)).continuousAt
      have hN : ∀ᶠ t in 𝓝 z,h t≠0 := Hh.eventually (isOpen_compl_singleton.mem_nhds hz0)
      have he : τ0=ᶠ[𝓝 z] q := hN.mono (fun t ht=>by simp [τ0,ht])
      have Hd := (hτ.differentiableAt (isOpen_ball.mem_nhds hz)).div
        ((hh.differentiableAt (isOpen_ball.mem_nhds hz)).pow 2) (pow_ne_zero 2 hz0)
      exact (Hd.congr_of_eventuallyEq he).differentiableWithinAt
  refine ⟨τ0,hτ0,?_,?_⟩
  · intro z hz
    have hP := scalar_nonzero_punctured hh hn hz
    have hD := (hτ0.differentiableAt (isOpen_ball.mem_nhds hz)).continuousAt.norm.continuousWithinAt (s:={z}ᶜ)
    have hFcont := ((hF.differentiableAt (isOpen_ball.mem_nhds hz)).continuousAt.norm.pow 2).continuousWithinAt (s:={z}ᶜ)
    have hE : ∀ᶠ t in 𝓝[≠] z,‖τ0 t‖≤‖F t‖^2 := by
      filter_upwards [hP,(show ∀ᶠ t in 𝓝 z,t∈unitDisk from isOpen_ball.mem_nhds hz).filter_mono nhdsWithin_le_nhds] with t ht htz
      simpa [τ0,ht] using hq t htz ht
    exact le_of_tendsto_of_tendsto hD hFcont hE
  · intro z hz
    by_cases hzero : h z=0
    · have H : ‖τ z‖≤0 := by simpa [norm_smul,hzero] using hgate z hz
      have ht : τ z=0 := norm_eq_zero.mp (le_antisymm H (norm_nonneg _))
      simp [hzero,ht]
    · simp [τ0,hzero,q,mul_div_cancel₀ _ (pow_ne_zero _ hzero)]

/-- Common bounded analytic scalar factor version of §6 (for the genuine
radial rows), with exact multiplicative norm loss. -/
theorem paper_radial_common_scalar_factor {F : ℂ→(E→L[ℂ] ℂ)} (hF : DifferentiableOn ℂ F unitDisk)
    (hrad : IsRadialNorm F) (hFbound : ∀ z∈unitDisk,‖F z‖≤1)
    {h τ : ℂ→ℂ} (hh : DifferentiableOn ℂ h unitDisk) (hτ : DifferentiableOn ℂ τ unitDisk)
    {M : ℝ} (hM : 0≤M) (hhbound : ∀ z∈unitDisk,‖h z‖≤M)
    (hgate : ∀ z∈unitDisk,‖τ z‖≤‖h z • F z‖^2) :
    ∃ G : ℂ→E,DifferentiableOn ℂ G unitDisk ∧
      (∀ z∈unitDisk,‖G z‖≤17*M) ∧ ∀ z∈unitDisk,(h z • F z) (G z)=τ z := by
  by_cases hn : EqOn h 0 unitDisk
  · refine ⟨0,differentiableOn_const _,fun z hz=>by simp; positivity,?_⟩
    intro z hz
    have hh0 : h z=0 := hn hz
    have H : ‖τ z‖≤0 := by simpa [norm_smul,hh0] using hgate z hz
    have hτ0 : τ z=0 := norm_eq_zero.mp (le_antisymm H (norm_nonneg _))
    simp [hh0,hτ0]
  · obtain ⟨τ0,hτ0,hgate0,hdiv⟩ := target_div_scalar_square hF hFbound hh hτ hn hgate
    obtain ⟨G0,hG0,hGn,hEq⟩ := paper_radial_row_theorem hF hrad hFbound hτ0 hgate0
    refine ⟨fun z=>h z • G0 z,hh.smul hG0,?_,?_⟩
    · intro z hz
      rw [norm_smul,mul_comm]
      exact mul_le_mul (hGn z hz) (hhbound z hz) (norm_nonneg _) (by norm_num)
    · intro z hz
      rw [ContinuousLinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,hEq z hz,← mul_assoc,← pow_two]
      exact hdiv z hz

end
end R427
