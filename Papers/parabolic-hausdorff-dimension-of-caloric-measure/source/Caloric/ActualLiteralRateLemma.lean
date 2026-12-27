import Caloric.ActualRateLemma
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Full numbered rates lemma for the actual space-time Green
regularization of the actual exit measure, every admissible fixed
geometric cutoff, and genuine spatial gradient. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory InnerProductSpace Gradient BigOperators
namespace Caloric.Actual
open Set Filter Metric Real MeasureTheory Function

theorem actual_spatial_gradient_energy_eq {n : ℕ} {v : OrdinaryST n→ℝ} {z : OrdinaryST n}
    (hv : DifferentiableAt ℝ v z) :
    physGradientSq v z=‖gradient (fun x=>v (x,z.2)) z.1‖^2 := by
  let j : Spatial n→OrdinaryST n := fun x=>(x,z.2)
  let L : Spatial n→L[ℝ] OrdinaryST n :=
    ContinuousLinearMap.inl ℝ (Spatial n) ℝ
  have hj : HasFDerivAt j L z.1 := by
    exact (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
  have hh : HasFDerivAt (fun x=>v (x,z.2)) ((fderiv ℝ v z).comp L) z.1 :=
    hv.hasFDerivAt.comp z.1 hj
  unfold physGradientSq gradient
  rw [hh.fderiv,←(EuclideanSpace.basisFun (Fin n) ℝ).sum_sq_inner_left]
  apply Finset.sum_congr rfl
  intro i hi
  rw [InnerProductSpace.toDual_symm_apply]
  rfl

/-- Compactness converts precisely the manuscript's fixed cutoff
conditions into uniform small-scale source plateau and exclusion. -/
theorem actual_geometric_cutoff_source_conditions {n : ℕ} {F U A : Set (SpaceTime n)}
    (hF : IsCompact F) (hU : IsOpen U) (hA : IsOpen A) (hFA : F⊆A)
    {φ : OrdinaryST n→ℝ} (hφc : HasCompactSupport φ)
    (hφU : paraMake '' tsupport φ⊆U) (hφA : ∀ y∈A,φ (paraValue y)^2=1) :
    ∃ δ>0,∀ ε>0,ε≤δ →
      (∀ y∈F,∀ z,sourceKernel ε y z≠0 → φ z^2=1) ∧
      (∀ y∉U,∀ z,sourceKernel ε y z≠0 → φ z^2=0) := by
  let L := paraMake '' tsupport φ
  have hL : IsCompact L := hφc.image continuous_paraMake
  obtain ⟨δ₁,hδ₁,hA'⟩ := hF.exists_thickening_subset_open hA hFA
  obtain ⟨δ₂,hδ₂,hU'⟩ := hL.exists_thickening_subset_open hU hφU
  let δ := min δ₁ δ₂
  refine ⟨δ,lt_min hδ₁ hδ₂,?_⟩
  intro ε hε hε'
  constructor
  · intro y hy z hz
    have H := actualMollifier_source_support hε z y hz
    have H' : paraMake z∈thickening δ₁ F :=
      ball_subset_thickening hy _ (H.trans_le (hε'.trans (min_le_left _ _)))
    simpa using hφA (paraMake z) (hA' H')
  · intro y hy z hz
    by_contra he
    have h0 : φ z≠0 := fun h=>he (by simp [h])
    have hLz : paraMake z∈L := ⟨z,subset_tsupport _ h0,rfl⟩
    have H := actualMollifier_source_support hε z y hz
    have H' : y∈thickening δ₂ L := ball_subset_thickening hLz _ (by
      rw [mem_ball,dist_comm]
      exact H.trans_le (hε'.trans (min_le_right _ _)))
    exact hy (hU' H')

/-- Literal public Lemma 2 including the square cutoff, first-exit
mass, and actual Riesz gradient in its energy. Hypotheses are
exactly the carrier estimates of the proved Lemma 1 and the chosen
cutoff described immediately before Lemma 2. -/
theorem actual_literal_rate_lemma {n : ℕ}
    {P : Measure (SpatialPath n)} (hP : WienerLaw P) {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (hΩC : Ωᶜ.Nonempty) (hz : originST n∈Ω)
    {F U A V : Set (SpaceTime n)} (hF : IsCompact F)
    (hU : IsOpen U) (hFU : F⊆U) (hUcomp : IsCompact (closure U))
    (hUV : closure U⊆V) (hVT : ∀ y∈V,0<timeValue y.2)
    (hA : IsOpen A) (hFA : F⊆A)
    {s C r₀ η : ℝ} (hs₁ : ((n+1:ℕ):ℝ)<s) (hs₂ : s<((n+2:ℕ):ℝ))
    (hC : 0<C) (hr₀ : 0<r₀) (hη : 0≤η)
    (hExcess : ((elapsedExitMeasure P .forward Ω (originST n)) (closure U\F)).toReal≤η)
    (hMass : ∀ y∈F,∀ r : ℝ,0<r → r<r₀ →
      elapsedExitMeasure P .forward Ω (originST n) (ball y r)≤ENNReal.ofReal (C*r^s))
    (hGreen : ∀ y∈F,∀ r : ℝ,0<r → r<r₀ → ∀ w∈ball y r,
      actualG (elapsedExitMeasure P .forward Ω (originST n)) w≤C*r^(s-(n:ℝ)))
    {φ : OrdinaryST n→ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hφrange : ∀ z,φ z^2≤1)
    (hφU : paraMake '' tsupport φ⊆U) (hφA : ∀ y∈A,φ (paraValue y)^2=1)
    {T : ℝ} (hT : 0<T) (hφT : ∀ z∈tsupport φ,T≤z.2) :
    let μ := elapsedExitMeasure P .forward Ω (originST n)
    let d := ((n+2:ℕ):ℝ)-s
    let m := (μ F).toReal
    let ψ : OrdinaryST n→ℝ := fun z=>φ z^2
    let I (ε : ℝ) := ∫ z,ψ z*‖gradient (fun x=>actualSmoothV μ ε (x,z.2)) z.1‖^2/
      actualSmoothV μ ε z
    (∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ),m≤smoothMass μ ε ψ ∧ smoothMass μ ε ψ≤1) ∧
    (((2-d)*m:ℝ):EReal)≤liminf (fun ε=>((I ε/log ε⁻¹:ℝ):EReal)) (𝓝[>] (0:ℝ)) ∧
    limsup (fun ε=>((smoothEntropy μ ε ψ/log ε⁻¹:ℝ):EReal)) (𝓝[>] (0:ℝ))≤
      ((d*m+((n+2:ℕ):ℝ)*η:ℝ):EReal) := by
  letI := hP.probability
  let μ := elapsedExitMeasure P .forward Ω (originST n)
  letI : IsFiniteMeasure μ := by unfold μ elapsedExitMeasure;infer_instance
  let ψ : OrdinaryST n→ℝ := fun z=>φ z^2
  have hψ : ContDiff ℝ 2 ψ := hφ.pow 2
  have hψS : tsupport ψ⊆tsupport φ := by
    apply closure_mono
    intro z hz
    exact fun h=>hz (by simp [ψ,h])
  have hψc : HasCompactSupport ψ := hφc.of_isClosed_subset isClosed_closure hψS
  have hψR : ∀ z,0≤ψ z ∧ ψ z≤1 := fun z=>
    ⟨sq_nonneg _,hφrange z⟩
  obtain ⟨δ,hδ,hSource⟩ := actual_geometric_cutoff_source_conditions hF hU hA hFA hφc hφU hφA
  have hSmall : (μ (U\F)).toReal≤η :=
    (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono
      (Set.diff_subset_diff_left subset_closure))).trans hExcess
  have hR := actual_rate_lemma_for_cutoff hP hΩ hΩC hz hF.measurableSet hU.measurableSet hFU
    hs₁ hs₂ hC hr₀ hT hη hδ hSmall hMass hGreen hψ hψc hψR
    (fun z hz=>hφT z (hψS hz))
    (fun ε he hd=>(hSource ε he hd).1)
    (fun ε he hd=>(hSource ε he hd).2)
  let I (ε : ℝ) := ∫ z,ψ z*‖gradient (fun x=>actualSmoothV μ ε (x,z.2)) z.1‖^2/
      actualSmoothV μ ε z
  have hE : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ),I ε=actualSmoothEnergy μ ε ψ := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    unfold I actualSmoothEnergy
    apply integral_congr_ae
    exact ae_of_all _ (fun z=>by
      have hv := (actualSmoothV_contDiff hε μ (ordinaryGreen_locallyIntegrable hP hΩ hΩC hz)).differentiable
        (by simp) z
      dsimp only
      rw [actual_spatial_gradient_energy_eq hv])
  have hEq : (fun ε=>((I ε/log ε⁻¹:ℝ):EReal))=ᶠ[𝓝[>] (0:ℝ)]
      (fun ε=>((actualSmoothEnergy μ ε ψ/log ε⁻¹:ℝ):EReal)) :=
    hE.mono fun ε h=>by dsimp only;rw [h]
  change _ ∧ _ ≤ liminf (fun ε=>((I ε/log ε⁻¹:ℝ):EReal)) _ ∧ _
  rw [liminf_congr hEq]
  have hα : 2-(((n+2:ℕ):ℝ)-s)=s-(n:ℝ) := by push_cast;ring
  rw [hα]
  exact hR

end Caloric.Actual
