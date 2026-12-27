import Caloric.ActualIntegratedContact

/-! Upper-dimensional consequence of the actual contact/entropy
machinery, in the original forward elapsed-time coordinates.
All positive scales and all poles/clocks are handled; no analytic
contact inequality is taken as an extra premise. Draft. -/
set_option maxHeartbeats 800000
noncomputable section
open scoped Topology MeasureTheory ENNReal NNReal
namespace Caloric.Actual
open Set Real MeasureTheory Filter Metric Function

/-- A positive linear growth cannot be bounded by a fixed
logarithmic term on an unbounded positive scale. -/
theorem linear_log_eventual_impossible {g C K : ℝ} (hg : 0<g) (hC : 0≤C)
    (h : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ),g*log ε⁻¹≤K+C*log (2+log ε⁻¹)) :
    False := by
  let R := 2*(C+1)/g
  have hR : 0<R := by unfold R;positivity
  have hRatio : C/R≤g/2 := by
    apply (div_le_iff₀ hR).2
    unfold R
    field_simp [hg.ne']
    linarith
  have hlog := actual_log_scale_tendsto.eventually_gt_atTop
    (max 0 (2*(|K|+C*|log R|+g+1)/g))
  obtain ⟨ε,he,heℓ⟩ := (h.and hlog).exists
  let ℓ := log ε⁻¹
  have hℓ : 0<ℓ := (le_max_left _ _).trans_lt heℓ
  have hl : log (2+ℓ)≤(2+ℓ)/R+log R-1 := by
    have hh := Real.log_le_sub_one_of_pos (show 0<(2+ℓ)/R by positivity)
    rw [Real.log_div (by positivity : (2+ℓ:ℝ)≠0) hR.ne'] at hh
    linarith
  have hC' := mul_le_mul_of_nonneg_left hl hC
  have hRatio' := mul_le_mul_of_nonneg_right hRatio (show 0≤2+ℓ by positivity)
  have hG : 2*(|K|+C*|log R|+g+1)/g<ℓ :=
    (le_max_right _ _).trans_lt heℓ
  have hG' := (div_lt_iff₀ hg).mp hG
  change g*ℓ≤K+C*log (2+ℓ) at he
  have heq : C*((2+ℓ)/R)=(C/R)*(2+ℓ) := by ring
  rw [mul_sub,mul_add,heq] at hC'
  nlinarith [le_abs_self K,mul_le_mul_of_nonneg_left (le_abs_self (log R)) hC]

/-- Core contradiction for a genuine positive compact exit carrier
with the estimates of contact Lemma 1. The upper 4/3 is derived
from the actual rates and actual integrated opening comparison. -/
theorem actual_contact_carrier_bound {n : ℕ}
    {P : Measure (SpatialPath n)} (hP : WienerLaw P) {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (hΩC : Ωᶜ.Nonempty) (hz : originST n∈Ω)
    {F V : Set (SpaceTime n)} (hF : IsCompact F) (hV : IsOpen V)
    (hFV : F⊆V) (hVT : ∀ y∈V,0<timeValue y.2)
    (hFm : 0<elapsedExitMeasure P .forward Ω (originST n) F)
    {s C₀ r₀ : ℝ} (hs₁ : ((n+1:ℕ):ℝ)<s) (hs₂ : s<((n+2:ℕ):ℝ))
    (hC₀ : 0<C₀) (hr₀ : 0<r₀)
    (hMass : ∀ y∈F,∀ r : ℝ,0<r → r<r₀ →
      elapsedExitMeasure P .forward Ω (originST n) (ball y r)≤ENNReal.ofReal (C₀*r^s))
    (hGreen : ∀ y∈F,∀ r : ℝ,0<r → r<r₀ → ∀ w∈ball y r,
      actualG (elapsedExitMeasure P .forward Ω (originST n)) w≤C₀*r^(s-(n:ℝ))) :
    s≤(n:ℝ)+4/3 := by
  by_contra! hS
  letI := hP.probability
  let μ := elapsedExitMeasure P .forward Ω (originST n)
  letI : IsFiniteMeasure μ := by unfold μ elapsedExitMeasure;infer_instance
  let m := (μ F).toReal
  have hm : 0<m := ENNReal.toReal_pos hFm.ne' (measure_ne_top μ F)
  have hFn : F.Nonempty := by by_contra! he;rw [he,measure_empty] at hFm;exact hFm.false
  let d := ((n+2:ℕ):ℝ)-s
  let α := s-(n:ℝ)
  have hd : 0≤d := by unfold d;linarith
  have hα : 0<α := by unfold α;push_cast at hs₁;linarith
  have hg0 : 0<α/2-d := by unfold α d;push_cast;linarith
  let η := (α/2-d)*m/(2*((n+2:ℕ):ℝ))
  have hη : 0<η := by unfold η;positivity
  let gap := α*m/2-(d*m+((n+2:ℕ):ℝ)*η)
  have hgap : 0<gap := by
    have he : gap=(α/2-d)*m/2 := by
      unfold gap η
      field_simp [show ((n+2:ℕ):ℝ)≠0 by positivity]
      ring
    rw [he];positivity
  obtain ⟨U,φ,T,δ,hU,hFU,hUcomp,hUV,hExcess,hφ,hφc,hφR,hT,hδ,hφTime,hφU,hPlateau,hSource⟩ :=
    actual_contact_cutoff_exists μ hF hFn hV hFV hVT hη
  let ψ : OrdinaryST n→ℝ := fun z=>φ z^2
  have hψ : ContDiff ℝ 2 ψ := hφ.pow 2
  have hψS : tsupport ψ⊆tsupport φ := by
    apply closure_mono;intro z hz;exact fun h=>hz (by simp [ψ,h])
  have hψc : HasCompactSupport ψ := hφc.of_isClosed_subset isClosed_closure hψS
  have hψR (z) : 0≤ψ z ∧ ψ z≤1 :=
    ⟨sq_nonneg _,by unfold ψ;nlinarith [(hφR z).1,(hφR z).2]⟩
  have hφN : (tsupport φ).Nonempty := by
    obtain ⟨y,hy⟩ := hFn
    obtain ⟨A,hA,hFA,hAOne⟩ := hPlateau
    have hOne := hAOne y (hFA hy)
    exact ⟨paraValue y,subset_tsupport _ (fun h=>by simp [h] at hOne)⟩
  have hSmall : (μ (U\F)).toReal≤η :=
    (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono
      (Set.sdiff_subset_sdiff_left subset_closure))).trans hExcess
  obtain ⟨C,V₀,hC,hV₀,hRates⟩ := actual_contact_rate_receiver hP hΩ hΩC hz hF.measurableSet hU.measurableSet hFU
    hs₁ hs₂ hC₀ hr₀ hT hη.le hSmall hMass hGreen hψ.continuous hψc hψR
    (fun z hz=>hφTime z (hψS (subset_tsupport _ hz)))
  obtain ⟨K,hK,hErr⟩ := actual_smooth_entropy_error_uniform hP hΩ hΩC hz hT hψ hψc
    (fun z hz=>hφTime z (hψS hz))
  let t0 := T/2
  have ht0 : 0<t0 := by unfold t0;positivity
  let B := (4*π*(t0/2))^(-(n:ℝ)/2)+1
  have hB : 0<B := add_pos_of_nonneg_of_pos (rpow_nonneg (by positivity) _) zero_lt_one
  let A := log C*(m+η)+d*m+((n+2:ℕ):ℝ)*η
  have hlogC := Real.log_nonneg hC
  have hA : 0≤A := by unfold A;positivity
  obtain ⟨a0,ha0,CE,hCE,hIntegrated⟩ :=
    actual_integrated_contact_uniform (t0:=t0) hφ hφc hφN hB hm hA
      (fun z hz=>by have h := hφTime z hz;unfold t0;linarith)
  have hevents := actual_small_scale_events hδ hr₀ ht0
  apply linear_log_eventual_impossible hgap hCE (K:=log C*(m+η)+(log C*m+log V₀*η+K)/2)
  filter_upwards [hevents] with ε he
  obtain ⟨he0,heδ,he1,heR,heT,heT'⟩ := he
  let ℓ := log ε⁻¹
  have hℓ : 0≤ℓ := log_nonneg (one_le_inv₀ he0 |>.2 he1)
  have hsmallT : ε^2≤T/2 := by unfold t0 at heT;linarith
  have hsmallT' : ε^2<T := by linarith
  have HH := hRates ε he0 he1 heR hsmallT (hSource ε he0 heδ).1 (hSource ε he0 heδ).2
  have hIdentity := actual_smooth_entropy_energy_identity hP hΩ hΩC hz he0 hT hsmallT' hψ hψc
    (fun z hz=>hφTime z (hψS (subset_tsupport _ hz)))
  have hErr' := hErr ε he0 he1 hsmallT
  have hNeg := neg_le_of_abs_le hErr'
  let v := actualSmoothV μ ε
  have hv : ContDiff ℝ 2 v :=
    (actualSmoothV_contDiff he0 μ (ordinaryGreen_locallyIntegrable hP hΩ hΩC hz)).of_le (by norm_num)
  have hv0 := actualSmoothV_positive μ he0 (fun z=>(ordinaryGreen_bounds hP hΩ hΩC hz z).1)
  have hBound (z) (ht : t0≤z.2) : 0<v z ∧ v z≤B :=
    ⟨hv0 z,actualSmoothV_positive_halfspace hP hΩ hΩC hz he0 he1 ht0 heT z ht⟩
  have hPDE (z) (ht : t0<z.2) : physDefect v z=actualSmoothF μ ε z :=
    actual_mollified_heat_equation hP hΩ hΩC hz he0 z (heT'.trans ht)
  have hF (z) (ht : t0<z.2) : 0≤physDefect v z := by
    rw [hPDE z ht];exact actualSmoothF_nonneg μ he0 z
  have hMeq : physicalContactMass ψ v=smoothMass μ ε ψ := by
    unfold physicalContactMass smoothMass
    apply integral_congr_ae
    apply ae_of_all
    intro z
    dsimp only
    by_cases h:ψ z=0
    · simp [h]
    · rw [hPDE z (by have ht := hφTime z (hψS (subset_tsupport _ h));unfold t0;linarith)]
  have hHeq : physicalContactEntropy ψ v=smoothEntropy μ ε ψ := by
    unfold physicalContactEntropy smoothEntropy
    apply integral_congr_ae
    apply ae_of_all
    intro z
    dsimp only
    by_cases h:ψ z=0
    · simp [h]
    · rw [hPDE z (by have ht := hφTime z (hψS (subset_tsupport _ h));unfold t0;linarith)]
  have hIEq : physicalContactEnergy ψ v=actualSmoothEnergy μ ε ψ := rfl
  have hH1 : smoothEntropy μ ε ψ≤A*(1+ℓ) := by
    have h := HH.2.2.1
    change smoothEntropy μ ε ψ≤(log C+d*ℓ)*m+(log C+((n+2:ℕ):ℝ)*ℓ)*η at h
    unfold A
    nlinarith [Real.log_nonneg hC,mul_nonneg (Real.log_nonneg hC) (mul_nonneg (add_nonneg hm.le hη.le) hℓ)]
  have hY := hIntegrated v hv hv0 hBound (fun z ht=>hF z ht) ℓ hℓ
    (by rw [hMeq];exact HH.1) (by rw [hMeq];exact HH.2.1)
    (by rw [hHeq];exact hH1)
  rw [hIEq,hHeq] at hY
  have hIUpper := hY.1.trans hY.2
  have hJ := HH.2.2.2
  change (α*ℓ-log C)*m-log V₀*η≤smoothNegativeLogV μ ε ψ at hJ
  change actualSmoothEnergy μ ε ψ=smoothNegativeLogV μ ε ψ+_ at hIdentity
  have hILower : α*m*ℓ-(log C*m+log V₀*η+K)≤actualSmoothEnergy μ ε ψ := by
    nlinarith
  have hH2 := HH.2.2.1
  change smoothEntropy μ ε ψ≤(log C+d*ℓ)*m+(log C+((n+2:ℕ):ℝ)*ℓ)*η at hH2
  change gap*ℓ≤_
  unfold gap
  nlinarith

end Caloric.Actual
