import Caloric.ActualMollifierGradient
import Mathlib.Order.LiminfLimsup
import Mathlib.Data.EReal.Basic

/-! Literal positive-scale limit rates with actual energy,
entropy, first-exit source, genuine cutoffs and contact carrier.
The EReal liminf/limsup are the ordinary extended real limits.
Draft. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory InnerProductSpace
namespace Caloric.Actual
open Set Filter Metric Real MeasureTheory

theorem actual_log_scale_tendsto :
    Tendsto (fun ε : ℝ=>log ε⁻¹) (𝓝[>] (0:ℝ)) atTop := by
  simpa only [Real.log_inv,Function.comp_def] using tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero

theorem actual_small_scale_events {δ r₀ T : ℝ} (hδ : 0<δ) (hr₀ : 0<r₀) (hT : 0<T) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ),0<ε ∧ ε≤δ ∧ ε≤1 ∧ 2*ε<r₀ ∧ ε^2≤T/2 ∧ ε^2<T := by
  let ρ := min δ (min 1 (min (r₀/3) (√T/2)))
  have hρ : 0<ρ := lt_min hδ (lt_min zero_lt_one (lt_min (by positivity) (by positivity)))
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ),ε<ρ :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hρ)
  filter_upwards [self_mem_nhdsWithin,hev] with ε hε hε'
  have h₁ : ε<δ := hε'.trans_le (min_le_left _ _)
  have h₂ : ε<1 := hε'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have h₃ : ε<r₀/3 := hε'.trans_le ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have h₄ : ε<√T/2 := hε'.trans_le ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  have hε0 : 0<ε := hε
  have heSq : ε^2≤T/4 := by
    nlinarith [sq_sqrt hT.le]
  exact ⟨hε0,h₁.le,h₂.le,by linarith,by linarith,by linarith⟩

theorem actual_rate_liminf_from_eventual {g : ℝ→ℝ} {A : ℝ}
    (h : ∀ δ>0,∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ),A-δ≤g ε) :
    (A:EReal)≤liminf (fun ε=>(g ε:EReal)) (𝓝[>] (0:ℝ)) := by
  by_contra! he
  obtain ⟨b,hb,hb'⟩ := EReal.exists_between_coe_real he
  have hBA : b<A := EReal.coe_lt_coe_iff.mp hb'
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ),(b:EReal)≤(g ε:EReal) :=
    (h (A-b) (sub_pos.mpr hBA)).mono (fun ε hε=>by
    apply EReal.coe_le_coe_iff.2
    linarith)
  exact hb.not_ge (le_liminf_of_le (by isBoundedDefault) hev)

theorem actual_rate_limsup_from_eventual {g : ℝ→ℝ} {A : ℝ}
    (h : ∀ δ>0,∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ),g ε≤A+δ) :
    limsup (fun ε=>(g ε:EReal)) (𝓝[>] (0:ℝ))≤(A:EReal) := by
  by_contra! he
  obtain ⟨b,hb,hb'⟩ := EReal.exists_between_coe_real he
  have hAB : A<b := EReal.coe_lt_coe_iff.mp hb
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ),(g ε:EReal)≤(b:EReal) :=
    (h (b-A) (sub_pos.mpr hAB)).mono (fun ε hε=>by
    apply EReal.coe_le_coe_iff.2
    linarith)
  exact hb'.not_ge (limsup_le_of_le (by isBoundedDefault) hev)

/-- Literal rate inequalities for every fixed genuine C² compact
cutoff satisfying the manuscript's plateau, time, excess source
conditions. The separate geometric cutoff theorem constructs one
for every η>0. -/
theorem actual_rate_lemma_for_cutoff {n : ℕ}
    {P : Measure (SpatialPath n)} (hP : WienerLaw P) {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (hΩC : Ωᶜ.Nonempty) (hz : originST n∈Ω)
    {F U : Set (SpaceTime n)} (hF : MeasurableSet F) (hU : MeasurableSet U) (hFU : F⊆U)
    {s C₀ r₀ T η δ : ℝ} (hs₁ : ((n+1:ℕ):ℝ)<s) (hs₂ : s<((n+2:ℕ):ℝ))
    (hC₀ : 0<C₀) (hr₀ : 0<r₀) (hT : 0<T) (hη : 0≤η) (hδ : 0<δ)
    (hSmall : ((elapsedExitMeasure P .forward Ω (originST n)) (U\F)).toReal≤η)
    (hMass : ∀ y∈F,∀ r : ℝ,0<r → r<r₀ →
      elapsedExitMeasure P .forward Ω (originST n) (ball y r)≤ENNReal.ofReal (C₀*r^s))
    (hGreen : ∀ y∈F,∀ r : ℝ,0<r → r<r₀ → ∀ w∈ball y r,
      actualG (elapsedExitMeasure P .forward Ω (originST n)) w≤C₀*r^(s-(n:ℝ)))
    {ψ : OrdinaryST n→ℝ} (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ)
    (hψrange : ∀ z,0≤ψ z ∧ ψ z≤1) (hψTime : ∀ z∈tsupport ψ,T≤z.2)
    (hψF : ∀ ε>0,ε≤δ → ∀ y∈F,∀ z,sourceKernel ε y z≠0 → ψ z=1)
    (hψU : ∀ ε>0,ε≤δ → ∀ y∉U,∀ z,sourceKernel ε y z≠0 → ψ z=0) :
    let μ := elapsedExitMeasure P .forward Ω (originST n)
    let d := ((n+2:ℕ):ℝ)-s
    let α := s-(n:ℝ)
    let m := (μ F).toReal
    (∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ),m≤smoothMass μ ε ψ ∧ smoothMass μ ε ψ≤1) ∧
    ((α*m:ℝ):EReal)≤liminf (fun ε=>((actualSmoothEnergy μ ε ψ/log ε⁻¹:ℝ):EReal)) (𝓝[>] (0:ℝ)) ∧
    limsup (fun ε=>((smoothEntropy μ ε ψ/log ε⁻¹:ℝ):EReal)) (𝓝[>] (0:ℝ))≤
      ((d*m+((n+2:ℕ):ℝ)*η:ℝ):EReal) := by
  let μ := elapsedExitMeasure P .forward Ω (originST n)
  let d := ((n+2:ℕ):ℝ)-s
  let α := s-(n:ℝ)
  let m := (μ F).toReal
  obtain ⟨C,V₀,hC,hV₀,hR⟩ := actual_contact_rate_receiver hP hΩ hΩC hz hF hU hFU
    hs₁ hs₂ hC₀ hr₀ hT hη hSmall hMass hGreen hψ.continuous hψc hψrange
    (fun z h=>hψTime z (subset_tsupport _ h))
  obtain ⟨K,hK,hError⟩ := actual_smooth_entropy_error_uniform hP hΩ hΩC hz hT hψ hψc hψTime
  have hSmallE := actual_small_scale_events hδ hr₀ hT
  have hfinite : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ),
      (m≤smoothMass μ ε ψ ∧ smoothMass μ ε ψ≤1) ∧
      (α*m)*log ε⁻¹-(log C*m+log V₀*η+K)≤actualSmoothEnergy μ ε ψ ∧
      smoothEntropy μ ε ψ≤(d*m+((n+2:ℕ):ℝ)*η)*log ε⁻¹+log C*(m+η) := by
    filter_upwards [hSmallE] with ε he
    obtain ⟨he0,heδ,he1,heR,heT,heT'⟩ := he
    have H := hR ε he0 he1 heR heT (hψF ε he0 heδ) (hψU ε he0 heδ)
    have heq := actual_smooth_entropy_energy_identity hP hΩ hΩC hz he0 hT heT' hψ hψc
      (fun z h=>hψTime z (subset_tsupport _ h))
    have hErr := hError ε he0 he1 heT
    have hneg := (neg_le_of_abs_le hErr)
    have hJ := H.2.2.2
    have hH := H.2.2.1
    refine ⟨⟨H.1,H.2.1⟩,?_,?_⟩
    · change actualSmoothEnergy μ ε ψ=smoothNegativeLogV μ ε ψ+
        (∫ z,physicalEntropyPrimitive (actualSmoothV μ ε z)*physAdjoint ψ z) at heq
      nlinarith [hJ,hneg,heq]
    · nlinarith [hH]
  refine ⟨hfinite.mono (fun _ h=>h.1),?_,?_⟩
  · apply actual_rate_liminf_from_eventual
    intro β hβ
    let D := log C*m+log V₀*η+K
    have hlog := actual_log_scale_tendsto.eventually_gt_atTop (max 1 (D/β))
    filter_upwards [hfinite,hlog] with ε he hℓ
    have hℓ0 : 0<log ε⁻¹ := lt_trans zero_lt_one ((le_max_left _ _).trans_lt hℓ)
    apply (le_div_iff₀ hℓ0).2
    have hβℓ : D<β*log ε⁻¹ := by
      have h := (le_max_right (1:ℝ) (D/β)).trans_lt hℓ
      exact (div_lt_iff₀ hβ).1 h |>.trans_eq (mul_comm _ _)
    nlinarith [he.2.1]
  · apply actual_rate_limsup_from_eventual
    intro β hβ
    let D := log C*(m+η)
    have hlog := actual_log_scale_tendsto.eventually_gt_atTop (max 1 (D/β))
    filter_upwards [hfinite,hlog] with ε he hℓ
    have hℓ0 : 0<log ε⁻¹ := lt_trans zero_lt_one ((le_max_left _ _).trans_lt hℓ)
    apply (div_le_iff₀ hℓ0).2
    have hβℓ : D<β*log ε⁻¹ := by
      have h := (le_max_right (1:ℝ) (D/β)).trans_lt hℓ
      exact (div_lt_iff₀ hβ).1 h |>.trans_eq (mul_comm _ _)
    nlinarith [he.2.2]

end Caloric.Actual
