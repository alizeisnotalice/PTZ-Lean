import Caloric.ActualContactUpper
import Mathlib.Analysis.SpecificLimits.Basic

/-! Actual upper part of published Theorem 1, all poles, open
domains and both clocks, and existence of a full Borel carrier at
the dimension bound. This does not assert the separate lower
construction. Draft. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter Metric Real MeasureTheory Function

theorem elapsedExitMeasure_positive_time_full {n : ℕ}
    {P : Measure (SpatialPath n)} (hP : WienerLaw P) {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (c : Clock) {z : SpaceTime n} (hz : z∈Ω) :
    elapsedExitMeasure P c Ω z ({w : SpaceTime n | 0<timeValue w.2}ᶜ)=0 := by
  have hMeas : MeasurableSet {w : SpaceTime n | 0<timeValue w.2} :=
    (isOpen_lt continuous_const (continuous_timeValue.comp continuous_snd)).measurableSet
  unfold elapsedExitMeasure
  rw [Measure.map_apply (elapsedExitPoint_measurable hΩ z) hMeas.compl,
    Measure.restrict_apply (elapsedExitPoint_measurable hΩ z hMeas.compl)]
  apply measure_mono_null (t:={p : SpatialPath n | p 0≠0})
  · intro p hp
    change p 0≠0
    intro h
    have hfin : exitTime c Ω z p≠⊤ := hp.2
    have hp := hp.1
    change ¬0<timeValue (elapsedExitPoint c Ω z p).2 at hp
    have hτ := exitTime_pos_of_start_inside (c:=c) hΩ hz h
    have hτ' : 0<(exitTime c Ω z p).toReal := ENNReal.toReal_pos hτ.ne' hfin
    exact hp (by simpa [elapsedExitPoint] using hτ')
  · exact ae_iff.mp (wiener_zero_ae hP)

theorem upperMeasureDim_map_isometric_homeomorph {X Y : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (e : X≃ₜ Y) (he : Isometry e) (μ : Measure X) :
    upperMeasureDim (Measure.map e μ)=upperMeasureDim μ := by
  have he' : Isometry e.symm := by
    intro x y
    simpa using (he (e.symm x) (e.symm y)).symm
  apply le_antisymm
  · apply (le_upperMeasureDim_iff μ _).mpr
    intro A hA hFull
    let B := e.symm ⁻¹' A
    have hB : MeasurableSet B := e.symm.continuous.measurable hA
    have hBfull : Measure.map e μ Bᶜ=0 := by
      rw [Measure.map_apply e.continuous.measurable hB.compl]
      have heq : e ⁻¹' Bᶜ=Aᶜ := by ext x;simp [B]
      rwa [heq]
    have hDim : dimH B=dimH A := by
      have heq : e '' A=B := by
        ext y
        constructor
        · rintro ⟨x,hx,rfl⟩;simpa [B] using hx
        · intro hy;exact ⟨e.symm y,hy,e.apply_symm_apply y⟩
      rw [←heq,he.dimH_image]
    exact (upperMeasureDim_le_carrier _ hB hBfull).trans_eq hDim
  · apply (le_upperMeasureDim_iff (Measure.map e μ) _).mpr
    intro B hB hFull
    let A := e ⁻¹' B
    have hA : MeasurableSet A := e.continuous.measurable hB
    have hFull' : μ Aᶜ=0 := by
      rw [Measure.map_apply e.continuous.measurable hB.compl,preimage_compl] at hFull
      exact hFull
    have hDim : dimH A=dimH B := by
      have heq : e.symm '' B=A := by
        ext x
        constructor
        · rintro ⟨y,hy,rfl⟩;simpa [A] using hy
        · intro hx;exact ⟨e x,hx,e.symm_apply_apply x⟩
      rw [←heq,he'.dimH_image]
    exact (upperMeasureDim_le_carrier _ hA hFull').trans_eq hDim

/-- Upper claim at the elapsed origin. -/
theorem actual_caloric_upper_origin {n : ℕ} (hn : 0<n)
    {P : Measure (SpatialPath n)} (hP : WienerLaw P) {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (hΩC : Ωᶜ.Nonempty) (hz : originST n∈Ω) :
    upperMeasureDim (caloricMeasure P .forward Ω (originST n))≤
      ((n:ℝ≥0∞)+4/3) := by
  let μ := caloricMeasure P .forward Ω (originST n)
  let V : Set (SpaceTime n) := {w | 0<timeValue w.2}
  have hV : IsOpen V := isOpen_lt continuous_const (continuous_timeValue.comp continuous_snd)
  have hEq := elapsedExitMeasure_origin_identity P hΩ
  have hVC : μ Vᶜ=0 := by unfold μ;rw [←hEq];exact elapsedExitMeasure_positive_time_full hP hΩ .forward hz
  have hRestr : μ.restrict V=μ :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hVC)
  by_contra! hbad
  obtain ⟨s,hs,hs'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hbad
  have hns : (n:ℝ)+4/3<(s:ℝ) := by
    have h := (ENNReal.toReal_lt_toReal (by finiteness) ENNReal.coe_ne_top).mpr hs
    rw [ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_div] at h
    norm_num at h
    exact h
  have hs₁ : ((n+1:ℕ):ℝ)<(s:ℝ) := by push_cast;linarith
  have hs₂ : (s:ℝ)<((n+2:ℕ):ℝ) := by
    exact_mod_cast hs'.trans_le (actual_upperDim_le_ambient hn μ)
  have hd : (s:ℝ≥0∞)<upperMeasureDim (μ.restrict V) := by simpa [hRestr] using hs'
  obtain ⟨F,C,r₀,hFV,hF,hFm,hC,hr₀,hCarrier⟩ :=
    actual_contact_lemma hn hP hΩ hΩC hz hV (fun y hy=>hy) hs₁ hd
  have hDim := actual_contact_carrier_bound hP hΩ hΩC hz hF hV hFV (fun y hy=>hy)
    (by rw [hEq];exact hFm) hs₁ hs₂ hC hr₀
    (fun y hy r hr hr' =>by rw [hEq];exact (hCarrier y hy r hr hr').1)
    (fun y hy r hr hr' w hw=>(hCarrier y hy r hr hr').2.2 w hw)
  exact hns.not_ge hDim

/-- Actual all-open-domain all-pole upper claim in both physical
clocks. The genuine parabolic metric is preserved by the
translated/reflected elapsed-coordinate homeomorphism. -/
theorem actual_caloric_upper {n : ℕ} (hn : 0<n)
    {P : Measure (SpatialPath n)} (hP : WienerLaw P) {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (c : Clock) {z : SpaceTime n} (hz : z∈Ω) :
    upperMeasureDim (caloricMeasure P c Ω z)≤((n:ℝ≥0∞)+4/3) := by
  by_cases hΩC:Ωᶜ.Nonempty
  · have h := actual_caloric_upper_origin hn hP
      (actualElapsedDomain_open hΩ c z) (actualElapsedDomain_compl_nonempty hΩC c z)
      (actualElapsedDomain_origin hz c)
    rw [←elapsedExitMeasure_origin P c z Ω,elapsedExitMeasure_eq_map P c hΩ z] at h
    change upperMeasureDim (Measure.map (elapsedCoordinateHomeomorph c z) (caloricMeasure P c Ω z))≤_ at h
    rw [upperMeasureDim_map_isometric_homeomorph (elapsedCoordinateHomeomorph c z)
      (elapsedCoordinate_isometry c z)] at h
    exact h
  · have hΩ' : Ω=univ := Set.compl_empty_iff.mp (Set.not_nonempty_iff_eq_empty.mp hΩC)
    have hμ : caloricMeasure P c Ω z=0 := by
      apply Measure.measure_univ_eq_zero.mp
      rw [caloricMeasure_total P hΩ z]
      have hEmpty : finiteExitSet c Ω z=∅ := by
        ext p;simp [finiteExitSet,exitTime,hitTimes,hΩ']
      rw [hEmpty,measure_empty]
    rw [hμ]
    exact (upperMeasureDim_le_carrier _ MeasurableSet.empty (by simp)).trans (by simp)

section Carrier
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

theorem upperMeasureDim_carrier_at_bound (μ : Measure X) (b : ℝ≥0)
    (h : upperMeasureDim μ≤(b:ℝ≥0∞)) :
    ∃ E : Set X,MeasurableSet E ∧ μ Eᶜ=0 ∧ dimH E≤(b:ℝ≥0∞) := by
  let q (j : ℕ) := ENNReal.ofReal ((b:ℝ)+1/((j:ℝ)+1))
  have hbq (j) : (b:ℝ≥0∞)<q j := by
    unfold q
    rw [←ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg b.coe_nonneg).2 (lt_add_of_pos_right _ (by positivity))
  have hE (j) : ∃ E : Set X,MeasurableSet E ∧ μ Eᶜ=0 ∧ dimH E<q j := by
    have hh := h.trans_lt (hbq j)
    simp only [upperMeasureDim,iInf_lt_iff] at hh
    obtain ⟨E,hE,hfull,hDim⟩ := hh
    exact ⟨E,hE,hfull,hDim⟩
  choose E hE hFull hDim using hE
  let A := ⋂ j,E j
  refine ⟨A,MeasurableSet.iInter hE,?_,?_⟩
  · unfold A
    rw [compl_iInter,measure_iUnion_null_iff]
    exact hFull
  · have hT : Tendsto q atTop (𝓝 (b:ℝ≥0∞)) := by
      have hh : Tendsto (fun j : ℕ=>(b:ℝ)+1/((j:ℝ)+1)) atTop (𝓝 (b:ℝ)) := by
        simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
      change Tendsto (ENNReal.ofReal ∘ fun j : ℕ=>(b:ℝ)+1/((j:ℝ)+1)) atTop (𝓝 (b:ℝ≥0∞))
      simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hh
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds hT
      (fun j=>(dimH_mono (iInter_subset E j)).trans (hDim j).le)

end Carrier

end Caloric.Actual
