import Caloric.ActualMollifiedHeatEquation
import Caloric.ActualContactRateReceiver

/-! Literal entropy-chain and integrated energy identity for the
actual smooth mollification. The leading I coefficient is one.
The compact cutoff error is bounded uniformly through the already
proved positive-time bound on V. Draft. -/
noncomputable section
open scoped Topology InnerProductSpace BigOperators MeasureTheory ENNReal NNReal
namespace Caloric.Actual
open Set Filter Real MeasureTheory

def physicalEntropyPrimitive (x : ℝ) := x*log x-x

theorem physicalEntropyPrimitive_deriv {x : ℝ} (hx : 0<x) :
    HasDerivAt physicalEntropyPrimitive (log x) x := by
  have h := ((hasDerivAt_id x).mul (Real.hasDerivAt_log hx.ne')).sub (hasDerivAt_id x)
  convert h using 1
  · rfl
  · simp only [id_eq]
    field_simp [hx.ne'] <;> ring

theorem physDefect_entropy {n : ℕ} {v : OrdinaryST n→ℝ} (hv : ContDiff ℝ 2 v)
    (hpos : ∀ z,0<v z) (z : OrdinaryST n) :
    physDefect (physicalEntropyPrimitive∘v) z=
      log (v z)*physDefect v z+physGradientSq v z/v z := by
  have hComp : ContDiff ℝ 2 (physicalEntropyPrimitive∘v) := by
    change ContDiff ℝ 2 (fun w=>v w*log (v w)-v w)
    exact (hv.mul (hv.log (fun w=>(hpos w).ne'))).sub hv
  have h := actual_phys_chain hv (F1:=log) (F2:=fun x=>x⁻¹)
    (fun w=>physicalEntropyPrimitive_deriv (hpos w))
    (fun w=>Real.hasDerivAt_log (hpos w).ne') hComp z
  simpa [div_eq_mul_inv,mul_comm] using h

def actualSmoothEnergy {n : ℕ} (μ : Measure (SpaceTime n)) (ε : ℝ) (ψ : OrdinaryST n→ℝ) :=
  ∫ z,ψ z*physGradientSq (actualSmoothV μ ε) z/actualSmoothV μ ε z

theorem actual_physGradientSq_continuous {n : ℕ} {v : OrdinaryST n→ℝ}
    (hv : ContDiff ℝ 2 v) : Continuous (physGradientSq v) := by
  unfold physGradientSq
  exact continuous_finsetSum _ (fun i _=>
    (ordinaryPartial_continuous (physSpaceDir n i) (hv.of_le (by norm_num))).pow 2)

/-- Integral entropy-chain exactly as in the manuscript, with a
compact physical C² test and the same v throughout. -/
theorem actual_entropy_integrated {n : ℕ} {ψ v f : OrdinaryST n→ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ)
    (hv : ContDiff ℝ 2 v) (hvpos : ∀ z,0<v z)
    (hf : Continuous f)
    (hPDE : ∀ z,ψ z≠0 → physDefect v z=f z) :
    (∫ z,ψ z*physGradientSq v z/v z)=
      -(∫ z,ψ z*f z*log (v z))+
      ∫ z,physicalEntropyPrimitive (v z)*physAdjoint ψ z := by
  let F : OrdinaryST n→ℝ := physicalEntropyPrimitive∘v
  have hFc : ContDiff ℝ 2 F := (hv.mul (hv.log (fun z=>(hvpos z).ne'))).sub hv
  have hi₁ : Integrable (fun z=>ψ z*f z*log (v z)) :=
    ((hψ.continuous.mul hf).mul (hv.continuous.log (fun z=>(hvpos z).ne'))).integrable_of_hasCompactSupport hψc.mul_right.mul_right
  have hi₂ : Integrable (fun z=>ψ z*physGradientSq v z/v z) :=
    ((hψ.continuous.mul (actual_physGradientSq_continuous hv)).div hv.continuous (fun z=>(hvpos z).ne')).integrable_of_hasCompactSupport (by
        apply HasCompactSupport.of_support_subset_isCompact hψc
        intro z hz
        by_contra h
        apply hz
        have h0 : ψ z=0 := image_eq_zero_of_notMem_tsupport h
        simp [h0])
  have hIBP := actual_phys_IBP hψ hψc hFc
  have he : (fun z=>ψ z*physDefect F z)=
    (fun z=>ψ z*f z*log (v z)+ψ z*physGradientSq v z/v z) := by
    funext z
    rw [show F=physicalEntropyPrimitive∘v from rfl,physDefect_entropy hv hvpos z]
    by_cases hz:ψ z=0
    · simp [hz]
    · rw [hPDE z hz]
      ring
  rw [he,integral_add hi₁ hi₂] at hIBP
  change _=_+(∫ z,F z*physAdjoint ψ z)
  linarith

theorem actual_smooth_entropy_energy_identity {n : ℕ}
    {P : Measure (SpatialPath n)} (hP : WienerLaw P) {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (hΩC : Ωᶜ.Nonempty) (hz : originST n∈Ω)
    {ε T : ℝ} (hε : 0<ε) (hT : 0<T) (heT : ε^2<T)
    {ψ : OrdinaryST n→ℝ} (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ)
    (hψTime : ∀ z,ψ z≠0 → T≤z.2) :
    let μ:=elapsedExitMeasure P .forward Ω (originST n)
    actualSmoothEnergy μ ε ψ=smoothNegativeLogV μ ε ψ+
      ∫ z,physicalEntropyPrimitive (actualSmoothV μ ε z)*physAdjoint ψ z := by
  letI := hP.probability
  let μ := elapsedExitMeasure P .forward Ω (originST n)
  letI : IsFiniteMeasure μ := by unfold μ elapsedExitMeasure;infer_instance
  have hG := ordinaryGreen_locallyIntegrable hP hΩ hΩC hz
  have hv : ContDiff ℝ 2 (actualSmoothV μ ε) :=
    (actualSmoothV_contDiff hε μ hG).of_le (by norm_num)
  have hvpos := actualSmoothV_positive μ hε (fun z=>(ordinaryGreen_bounds hP hΩ hΩC hz z).1)
  have hf := actualSmoothF_continuous μ hε
  have hPDE : ∀ z,ψ z≠0 → physDefect (actualSmoothV μ ε) z=actualSmoothF μ ε z := by
    intro z hp
    exact actual_mollified_heat_equation hP hΩ hΩC hz hε z (heT.trans_le (hψTime z hp))
  exact actual_entropy_integrated hψ hψc hv hvpos hf hPDE

set_option maxHeartbeats 1000000 in
theorem actual_smooth_entropy_error_uniform {n : ℕ}
    {P : Measure (SpatialPath n)} (hP : WienerLaw P) {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (hΩC : Ωᶜ.Nonempty) (hz : originST n∈Ω)
    {T : ℝ} (hT : 0<T)
    {ψ : OrdinaryST n→ℝ} (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ)
    (hψTime : ∀ z∈tsupport ψ,T≤z.2) :
    ∃ K : ℝ,0≤K ∧ ∀ ε : ℝ,0<ε → ε≤1 → ε^2≤T/2 →
      |∫ z,physicalEntropyPrimitive (actualSmoothV (elapsedExitMeasure P .forward Ω (originST n)) ε z)*
        physAdjoint ψ z|≤K := by
  let μ := elapsedExitMeasure P .forward Ω (originST n)
  let B := (4*π*(T/2))^(-(n:ℝ)/2)+1
  have hB : 0<B := add_pos_of_nonneg_of_pos (Real.rpow_nonneg (by positivity) _) zero_lt_one
  have hc : Continuous physicalEntropyPrimitive := Real.continuous_mul_log.sub continuous_id
  have hKc : IsCompact (Icc (0:ℝ) B) := isCompact_Icc
  have hH : ContinuousOn physicalEntropyPrimitive (Icc (0:ℝ) B) := hc.continuousOn
  obtain ⟨M,hM⟩ := hKc.exists_bound_of_continuousOn hH
  let D := max M 0
  let K := D*(∫ z,|physAdjoint ψ z|)
  have hK : 0≤K := mul_nonneg (le_max_right _ _) (integral_nonneg fun _=>abs_nonneg _)
  refine ⟨K,hK,?_⟩
  intro ε hε he1 heT
  let v := actualSmoothV μ ε
  have hv := (actualSmoothV_contDiff hε μ (ordinaryGreen_locallyIntegrable hP hΩ hΩC hz)).continuous
  have hvpos := actualSmoothV_positive μ hε (fun z=>(ordinaryGreen_bounds hP hΩ hΩC hz z).1)
  have hAdj := physAdjoint_continuous hψ
  have hAdjc := physAdjoint_compact hψc
  have hi : Integrable (fun z=>physicalEntropyPrimitive (v z)*physAdjoint ψ z) :=
    ((hc.comp hv).mul hAdj).integrable_of_hasCompactSupport hAdjc.mul_left
  have hpoint (z : OrdinaryST n) :
      ‖physicalEntropyPrimitive (v z)*physAdjoint ψ z‖≤D*|physAdjoint ψ z| := by
    by_cases he:physAdjoint ψ z=0
    · simp [he]
    · have hSupp : z∈tsupport ψ :=
        by_contra fun hn=>he (physAdjoint_zero_off_tsupport hn)
      have hV : v z≤B := actualSmoothV_positive_halfspace hP hΩ hΩC hz hε he1 hT heT z (hψTime z hSupp)
      rw [norm_mul,Real.norm_eq_abs (physAdjoint ψ z)]
      exact mul_le_mul_of_nonneg_right ((hM (v z) ⟨(hvpos z).le,hV⟩).trans (le_max_left _ _)) (abs_nonneg _)
  calc
    _=‖∫ z,physicalEntropyPrimitive (v z)*physAdjoint ψ z‖ := (Real.norm_eq_abs _).symm
    _≤∫ z,‖physicalEntropyPrimitive (v z)*physAdjoint ψ z‖ := norm_integral_le_integral_norm _
    _≤∫ z,D*|physAdjoint ψ z| := integral_mono hi.norm
      ((hAdj.integrable_of_hasCompactSupport hAdjc).abs.const_mul D) hpoint
    _=_ := integral_const_mul _ _

end Caloric.Actual
