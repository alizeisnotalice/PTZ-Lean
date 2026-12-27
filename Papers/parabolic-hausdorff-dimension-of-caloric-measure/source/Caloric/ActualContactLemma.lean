import Caloric.ActualContactGrowth

/-! Literal published Lemma 1, all three conclusions, for actual
caloric measure forward origin. The set Q is the true parabolic
metric ball. Pointwise bound for every w∈Q is equivalent to its
supremum bound. Draft. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory InnerProductSpace
namespace Caloric.Actual
open Set Metric Real Filter MeasureTheory

theorem uniform_centered_growth_global {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (F : Set X) {s R C : ℝ} (hs : 0<s) (hR : 0<R)
    (hMass : ∀ z∈F,∀ ρ : ℝ,0<ρ → ρ≤R → μ (ball z ρ)≤
      ENNReal.ofReal C*ENNReal.ofReal (ρ^s)) :
    ∃ D : ℝ,0≤D ∧ ∀ z∈F,∀ ρ : ℝ,0<ρ → μ (ball z ρ)≤
      ENNReal.ofReal D*ENNReal.ofReal (ρ^s) := by
  let D := ENNReal.ofReal C+μ univ*(ENNReal.ofReal (R^s))⁻¹
  have hR' : ENNReal.ofReal (R^s)≠0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hD : D≠∞ := by unfold D;finiteness
  refine ⟨D.toReal,ENNReal.toReal_nonneg,?_⟩
  rw [ENNReal.ofReal_toReal hD]
  intro z hz ρ hρ
  by_cases hp:ρ≤R
  · exact (hMass z hz ρ hρ hp).trans (mul_le_mul_left (show ENNReal.ofReal C≤D from le_self_add) _)
  · have hRR : ENNReal.ofReal (R^s)≤ENNReal.ofReal (ρ^s) :=
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hR.le (le_of_not_ge hp) hs.le)
    have hcalc : μ univ≤(μ univ*(ENNReal.ofReal (R^s))⁻¹)*ENNReal.ofReal (ρ^s) := by
      calc
        _=(μ univ*(ENNReal.ofReal (R^s))⁻¹)*ENNReal.ofReal (R^s) := by
          rw [mul_assoc,ENNReal.inv_mul_cancel hR' ENNReal.ofReal_ne_top,mul_one]
        _≤_ := mul_le_mul_right hRR _
    exact (measure_mono (subset_univ _)).trans
      (hcalc.trans (mul_le_mul_left (show μ univ*(ENNReal.ofReal (R^s))⁻¹≤D from le_add_self) _))

theorem actual_contact_lemma {n : ℕ} (hn : 0<n)
    {P : Measure (SpatialPath n)} (hP : WienerLaw P)
    {Ω : Set (SpaceTime n)} (hΩ : IsOpen Ω) (hΩC : Ωᶜ.Nonempty)
    (hz0 : originST n∈Ω) {V : Set (SpaceTime n)} (hV : IsOpen V)
    (hVTime : ∀ z∈V,0<timeValue z.2) {s : ℝ≥0}
    (hs : ((n+1:ℕ):ℝ)<(s:ℝ))
    (hd : (s:ℝ≥0∞)<upperMeasureDim ((caloricMeasure P .forward Ω (originST n)).restrict V)) :
    ∃ F : Set (SpaceTime n),∃ C r₀ : ℝ,
      F⊆V ∧ IsCompact F ∧ 0<caloricMeasure P .forward Ω (originST n) F ∧
      0<C ∧ 0<r₀ ∧
      ∀ z∈F,∀ r : ℝ,0<r → r<r₀ →
        caloricMeasure P .forward Ω (originST n) (ball z r)≤ENNReal.ofReal (C*r^(s:ℝ)) ∧
        actualG (elapsedExitMeasure P .forward Ω (originST n)) z=0 ∧
        (∀ w∈ball z r,actualG (elapsedExitMeasure P .forward Ω (originST n)) w≤
          C*r^((s:ℝ)-(n:ℝ))) := by
  letI := hP.probability
  let μ := caloricMeasure P .forward Ω (originST n)
  letI : IsFiniteMeasure μ := by unfold μ caloricMeasure;infer_instance
  have hns : (n:ℝ)<(s:ℝ) := by push_cast at hs;linarith
  obtain ⟨F,N,hFV,hFfront,hF,hFm,hGrowth,hZero⟩ :=
    actual_contact_compact_zero hP hΩ hΩC hz0 hV.measurableSet hVTime hns hd
  have hs' : (s:ℝ)<((n+2:ℕ):ℝ) := by
    have H := hd.trans_le (actual_upperDim_le_ambient hn (μ.restrict V))
    exact_mod_cast H
  have hposS : (0:ℝ)<(s:ℝ) := (Nat.cast_nonneg n).trans_lt hns
  let R := (1/((N:ℝ)+1))/2
  have hR : 0<R := by unfold R;positivity
  have hR' : R<1/((N:ℝ)+1) := by unfold R;linarith [show 0<1/((N:ℝ)+1) by positivity]
  have hMassR : ∀ z∈F,∀ ρ : ℝ,0<ρ → ρ≤R → μ (ball z ρ)≤
      ENNReal.ofReal ((N:ℝ)+1)*ENNReal.ofReal (ρ^(s:ℝ)) := by
    intro z hz ρ hρ hρR
    have h := hGrowth z hz ρ hρ (hρR.trans_lt hR')
    rw [ENNReal.ofReal_add (Nat.cast_nonneg N) zero_le_one,ENNReal.ofReal_natCast,ENNReal.ofReal_one]
    exact h
  obtain ⟨D,hD,hMass⟩ := uniform_centered_growth_global μ F hposS hR hMassR
  have hFE : F.Nonempty := by
    by_contra! he
    rw [he,measure_empty] at hFm
    exact (lt_irrefl _ hFm)
  obtain ⟨z₀,hz₀,hmin⟩ := hF.exists_isMinOn hFE
    (continuous_timeValue.comp continuous_snd).continuousOn
  let T := timeValue z₀.2
  have hT : 0<T := hVTime z₀ (hFV hz₀)
  let r₀ := min R (min 1 (√T/2))
  have hr₀ : 0<r₀ := lt_min hR (lt_min zero_lt_one (by positivity))
  let G := contactGrowthConst n (s:ℝ) D T
  let C := (N:ℝ)+1+G+1
  have hG : 0≤G := contactGrowthConst_nonneg _ _ _
  have hC : 0<C := by unfold C;positivity
  refine ⟨F,C,r₀,hFV,hF,hFm,hC,hr₀,?_⟩
  intro z hz r hr hrr
  have hTz : T≤timeValue z.2 := hmin hz
  have hrR : r≤R := hrr.le.trans (min_le_left _ _)
  have hM := hMass z hz
  have hM' : ∀ ρ : ℝ,0<ρ → elapsedExitMeasure P .forward Ω (originST n) (ball z ρ)≤
      ENNReal.ofReal D*ENNReal.ofReal (ρ^(s:ℝ)) := by
    rw [elapsedExitMeasure_origin_identity P hΩ]
    exact hM
  have hZ : actualG (elapsedExitMeasure P .forward Ω (originST n)) z=0 := hZero z hz
  refine ⟨?_,hZ,?_⟩
  · have h := hMassR z hz r hr hrR
    refine h.trans ?_
    rw [←ENNReal.ofReal_mul (by positivity : 0≤(N:ℝ)+1)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (show (N:ℝ)+1≤C by unfold C;linarith) (by positivity))
  · intro w hw
    have H := (actual_contact_growth_at hP hΩ hΩC hz0 z hs hs' hT hTz hM' hZ).2
      r hr (hrr.le.trans (min_le_right _ _)) w hw
    exact H.trans (mul_le_mul_of_nonneg_right (show G≤C by unfold C;linarith [(Nat.cast_nonneg N : 0≤(N:ℝ))]) (by positivity))

end Caloric.Actual
