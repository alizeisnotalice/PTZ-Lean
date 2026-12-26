import R193.ActualPowerDensityDilation

namespace R193.Actual
open Set MeasureTheory Filter Topology
open scoped ENNReal Pointwise
noncomputable section
set_option maxHeartbeats 5000000

def positiveTailClock (σ T x : ℝ) : ℝ := (max (1-T+T*x^σ) 0)^(1/σ)

theorem positiveTailClock_nonneg (σ T x : ℝ) : 0≤positiveTailClock σ T x :=
  Real.rpow_nonneg (le_max_right _ _) _

theorem positiveTailClock_mono {σ T : ℝ} (hσ : 0<σ) (hT : 0≤T) :
    MonotoneOn (positiveTailClock σ T) (Ici 0) := by
  intro x hx y hy hxy
  unfold positiveTailClock
  apply Real.rpow_le_rpow (le_max_right _ _) (max_le_max (add_le_add_left
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hxy hσ.le) hT) _) le_rfl)
  positivity

theorem positiveTailClock_continuous {σ : ℝ} (hσ : 0<σ) (T : ℝ) :
    Continuous (positiveTailClock σ T) :=
  (Real.continuous_rpow_const (one_div_nonneg.mpr hσ.le)).comp
    ((continuous_const.add (continuous_const.mul (Real.continuous_rpow_const hσ.le))).max continuous_const)

theorem positiveTailClock_one {σ T : ℝ} : positiveTailClock σ T 1=1 := by
  unfold positiveTailClock
  rw [Real.one_rpow,mul_one,show 1-T+T=1 by ring,max_eq_left (by norm_num),Real.one_rpow]

theorem densityLaw_div_apply {w : ℝ→ℝ} (hw : Measurable w) {m : ℝ} (hm : 0<m)
    {S : Set ℝ} (hS : MeasurableSet S) :
    realDensityLaw (fun x=>w x/m) S=ENNReal.ofReal (1/m)*realDensityLaw w S := by
  rw [realDensityLaw_apply (hw.div_const m) hS,realDensityLaw_apply hw hS,
    ←lintegral_const_mul _ hw.ennreal_ofReal]
  apply lintegral_congr
  intro x
  rw [←ENNReal.ofReal_mul (by positivity : 0≤1/m)]
  congr 1
  ring

theorem powerDensity_div {γ : ℝ} {w : ℝ→ℝ} (hn : ∀ x,0≤w x)
    (hp : PowerConcaveDensity1D γ w) {m : ℝ} (hm : 0<m) :
    PowerConcaveDensity1D γ (fun x=>w x/m) := by
  intro x y hx hy s hs hs1
  have H := hp x y ((div_pos_iff_of_pos_right hm).1 hx) ((div_pos_iff_of_pos_right hm).1 hy) s hs hs1
  simp only [Real.div_rpow (hn _) hm.le]
  have H' := div_le_div_of_nonneg_right H (Real.rpow_nonneg hm.le γ)
  convert H' using 1 <;> ring

/-- Exact restriction normalized at genuine interior quantiles. -/
theorem actual_power_cut_dilation {n : ℕ} {μ : Measure (RealCoords n)}
    [IsProbabilityMeasure μ] {σ : ℝ} (hσ : 0<σ) (hσ1 : σ<1)
    (hμ : PowerConcaveMeasure σ μ) {c : RealCoords n→ℝ}
    (hc : Continuous c) (hAff : IsActualAffine c) (hnull : ∀ t,μ {x | c x=t}=0)
    (hbd : ∃ R,∀ᵐ x ∂μ,|c x|≤R) {a b : ℝ}
    (ha : a∈needleInterior μ c) (hb : b∈needleInterior μ c) (hab : a<b)
    {m : ℝ} (hm : 0<m) (hmass : (μ.map c).real (Icc a b)=m)
    {S : Set ℝ} (hS : IsCompact S) {T : ℝ} (hT : 1<T) :
    (μ.map c).real ((realDilation S T)ᶜ∩Icc a b)/m≤
      positiveTailClock σ T ((μ.map c).real (Sᶜ∩Icc a b)/m) := by
  let p := needleDensity μ c
  let w := needleCutDensity μ c a b
  let v := fun x=>w x/m
  let ν := μ.map c
  have hI : Icc a b⊆needleInterior μ c := (needleInterior_convex c).ordConnected.out ha hb
  have hpcont := (needleDensity_continuousOn hσ hσ1 hμ hc hAff hnull hbd).mono hI
  have hwn := needleCutDensity_nonneg hσ hμ hc hAff hnull hbd ha hb
  have hw := needleCutDensity_measurable hσ hσ1 hμ hc hAff hnull hbd ha hb
  have hpow := powerDensity_div hwn (needleCut_powerConcave hσ hσ1 hμ hc hAff hnull hbd ha hb) hm
  have hv := hw.div_const m
  have hvn : ∀ x,0≤v x := fun x=>div_nonneg (hwn x) hm.le
  have hlev : ∀ r>0,IsCompact (densityLevel v r) := by
    intro r hr
    have he : densityLevel v r=Icc a b∩(p ⁻¹' Ici (r*m)) := by
      ext x
      by_cases hx : x∈Icc a b
      · simp [densityLevel,v,w,needleCutDensity,hx,le_div_iff₀ hm,p]
      · simp [densityLevel,v,w,needleCutDensity,hx,not_le_of_gt hr]
    rw [he]
    exact isCompact_Icc.of_isClosed_subset (hpcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
      inter_subset_left
  obtain ⟨z,hz,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hpcont
  have hmode : ∃ z,0<v z∧∀ x,v x≤v z := by
    refine ⟨z,?_,?_⟩
    · change 0<w z/m
      rw [show w z=p z from indicator_of_mem hz p]
      exact div_pos (needleDensity_rightDeriv_positive hσ hμ hc hAff hnull hbd (hI hz)).1 hm
    · intro x
      apply div_le_div_of_nonneg_right _ hm.le
      by_cases hx : x∈Icc a b
      · rw [show w x=p x from indicator_of_mem hx p,show w z=p z from indicator_of_mem hz p]
        exact hmax hx
      · rw [show w x=0 from indicator_of_notMem hx p]
        exact hwn z
  have hwmeasure := needleCutDensity_restricted_measure hσ hσ1 hμ hc hAff hnull hbd ha hb hab.le
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_map hc.measurable.aemeasurable
  have hprob : realDensityLaw v univ=1 := by
    rw [densityLaw_div_apply hw hm MeasurableSet.univ,hwmeasure,Measure.restrict_apply MeasurableSet.univ,univ_inter,
      ←ENNReal.ofReal_toReal (measure_ne_top ν (Icc a b)),show (ν (Icc a b)).toReal=m from hmass,
      ←ENNReal.ofReal_mul (by positivity : 0≤1/m),one_div,mul_comm, mul_inv_cancel₀ hm.ne',ENNReal.ofReal_one]
  have hmeasure : ∀ A : Set ℝ, MeasurableSet A → (realDensityLaw v).real A=ν.real (A∩Icc a b)/m := by
    intro A hA
    change (realDensityLaw v A).toReal=_
    rw [densityLaw_div_apply hw hm hA,hwmeasure,Measure.restrict_apply hA,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity : 0≤1/m)]
    change (1/m)*ν.real (A∩Icc a b)=_
    ring
  have H := actual_power_density_dilation_compact hσ hσ1 hv hvn hlev hpow hprob hmode hS hT
  rw [hmeasure _ (actual_realDilation_open hS (by linarith)).measurableSet.compl,
    hmeasure _ hS.measurableSet.compl] at H
  exact H

/-- True σ-dilation on every nonconstant bounded affine projection
of any actual positive concave probability. No pre-assumed density. -/
theorem actual_power_affine_dilation {n : ℕ} {μ : Measure (RealCoords n)}
    [IsProbabilityMeasure μ] {σ : ℝ} (hσ : 0<σ) (hσ1 : σ<1)
    (hμ : PowerConcaveMeasure σ μ) {c : RealCoords n→ℝ}
    (hc : Continuous c) (hAff : IsActualAffine c) (hnull : ∀ t,μ {x | c x=t}=0)
    (hbd : ∃ R,∀ᵐ x ∂μ,|c x|≤R) {S : Set ℝ} (hS : IsCompact S) {T : ℝ} (hT : 1<T) :
    (μ.map c).real (realDilation S T)ᶜ≤positiveTailClock σ T ((μ.map c).real Sᶜ) := by
  let ν := μ.map c
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_map hc.measurable.aemeasurable
  have hex : ∀ N : ℕ, ∃ a b : ℝ, a∈needleInterior μ c∧b∈needleInterior μ c∧a<b∧
      ν.real (Icc a b)=1-2/((N:ℝ)+3) := by
    intro N
    let ε := 1/((N:ℝ)+3)
    have hε : 0<ε := by positivity
    have hε1 : ε<1/2 := by
      dsimp [ε]
      apply (div_lt_iff₀ (by positivity)).2
      linarith [show 0≤(N:ℝ) by positivity]
    obtain ⟨a,ha⟩ := needleCDF_exists_value hc.measurable hnull hbd hε.le (by linarith)
    obtain ⟨b,hb⟩ := needleCDF_exists_value hc.measurable hnull hbd (by linarith : 0≤1-ε) (by linarith)
    have haI : a∈needleInterior μ c := by
      change 0<needleCDF μ c a∧needleCDF μ c a<1
      rw [ha]; exact ⟨hε,by linarith⟩
    have hbI : b∈needleInterior μ c := by
      change 0<needleCDF μ c b∧needleCDF μ c b<1
      rw [hb]; exact ⟨by linarith,by linarith⟩
    have hab : a<b := by
      apply lt_of_not_ge
      intro h
      have H := needleCDF_mono (μ:=μ) c h
      rw [ha,hb] at H
      linarith
    have hνa : ν {a}=0 := by rw [Measure.map_apply hc.measurable (measurableSet_singleton _)]; exact hnull a
    have hset : Ioc a b=Icc a b\{a} := by ext x; simp
    have hmass : ν.real (Icc a b)=ν.real (Ioc a b) := by
      rw [hset,measureReal_diff_null (μ:=ν) (by simp [measureReal_def,hνa]) (by simp)]
    have hν : ν.real (Ioc a b)=needleCDF μ c b-needleCDF μ c a := by
      rw [measureReal_def,Measure.map_apply hc.measurable measurableSet_Ioc]
      exact needleCDF_interval_difference (μ:=μ) hc.measurable hab.le
    refine ⟨a,b,haI,hbI,hab,?_⟩
    rw [hmass,hν,ha,hb]
    dsimp [ε]
    ring
  choose a b ha hb hab hmass using hex
  let m := fun N : ℕ=>1-2/((N:ℝ)+3)
  have hm : ∀ N,0<m N := by
    intro N
    dsimp [m]
    have H : (2:ℝ)/((N:ℝ)+3)<1 := (div_lt_one (by positivity)).2 (by linarith [show 0≤(N:ℝ) by positivity])
    linarith
  have hml : Tendsto m atTop (𝓝 1) := by
    have hl : Tendsto (fun N : ℕ=>1/((N:ℝ)+3)) atTop (𝓝 0) := by
      have hl := tendsto_one_div_add_atTop_nhds_zero_nat
      have h := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
        (fun N=>by positivity : ∀ N : ℕ, (0:ℝ)≤1/((N:ℝ)+3))
        (fun N=>one_div_le_one_div_of_le (by positivity) (by linarith : (N:ℝ)+1≤(N:ℝ)+3))
      exact h
    simpa [m,div_eq_mul_inv] using ((tendsto_const_nhds (x:=(1:ℝ))).sub
      ((tendsto_const_nhds (x:=(2:ℝ))).mul hl))
  have hlim (A : Set ℝ) (hA : MeasurableSet A) :
      Tendsto (fun N=>ν.real (A∩Icc (a N) (b N))/m N) atTop (𝓝 (ν.real A)) := by
    have hcut : Tendsto (fun N=>ν.real (A∩Icc (a N) (b N))) atTop (𝓝 (ν.real A)) := by
      have hlo : Tendsto (fun N=>ν.real A-(1-m N)) atTop (𝓝 (ν.real A)) := by
        simpa using (tendsto_const_nhds (x:=ν.real A)).sub ((tendsto_const_nhds (x:=(1:ℝ))).sub hml)
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
      · intro N
        have H := measureReal_inter_add_diff (μ:=ν) (s:=A) (t:=Icc (a N) (b N)) measurableSet_Icc
        have HC := measureReal_add_measureReal_compl (μ:=ν) (s:=Icc (a N) (b N)) measurableSet_Icc
        rw [measureReal_univ_eq_one,hmass N] at HC
        have hsub : ν.real (A\Icc (a N) (b N))≤ν.real (Icc (a N) (b N))ᶜ := measureReal_mono (diff_subset_compl _ _)
        change ν.real A-(1-m N)≤_
        dsimp [m]
        linarith
      · intro N
        exact measureReal_mono inter_subset_left
    simpa using hcut.div hml one_ne_zero
  have hL := hlim (realDilation S T)ᶜ (actual_realDilation_open hS (by linarith)).measurableSet.compl
  have hR := (positiveTailClock_continuous hσ T).continuousAt.tendsto.comp (hlim Sᶜ hS.measurableSet.compl)
  exact le_of_tendsto_of_tendsto hL hR (Eventually.of_forall fun N=>
    actual_power_cut_dilation hσ hσ1 hμ hc hAff hnull hbd (ha N) (hb N) (hab N) (hm N) (hmass N) hS hT)

end
end R193.Actual
