import R193.ActualPowerConcaveStates

/-! Affine projections of compact-set log-concave probabilities:
a nonconstant affine projection is atom-free. The proof uses actual
positive masses in shrinking one-sided strips, not a density theorem. -/
namespace R193.Actual
open Set MeasureTheory Filter Topology
open scoped ENNReal Pointwise
noncomputable section
set_option maxHeartbeats 4000000

theorem affine_projection_atom_no_above {n : ℕ} {μ : Measure (RealCoords n)}
    [IsProbabilityMeasure μ] (hμ : LogConcaveMeasure μ)
    {c : RealCoords n→ℝ} (hc : Continuous c) (hAff : IsActualAffine c) {t : ℝ}
    (hatom : 0<μ.real {x | c x=t}) : μ.real {x | t<c x}=0 := by
  classical
  by_contra hpos0
  let A := {x | c x=t}
  let B0 := {x | t<c x}
  have hB0 : 0<μ.real B0 := lt_of_le_of_ne measureReal_nonneg (Ne.symm hpos0)
  have hA : MeasurableSet A := (isClosed_eq hc continuous_const).measurableSet
  have hB0m : MeasurableSet B0 := measurableSet_lt measurable_const hc.measurable
  obtain ⟨K,hKB,hK,hKlim⟩ := compact_mass_approximation μ hB0m
  have hKpos : ∀ᶠ N in atTop, 0<μ.real (K N) := hKlim.eventually (Ioi_mem_nhds hB0)
  obtain ⟨N,hN⟩ := hKpos.exists
  let B := K N
  have hB : IsCompact B := hK N
  have hBp : 0<μ.real B := hN
  have hBn : B.Nonempty := by
    by_contra h
    have he : B=∅ := not_nonempty_iff_eq_empty.mp h
    rw [he,measureReal_empty] at hBp
    exact lt_irrefl _ hBp
  obtain ⟨y,hy,hymax⟩ := hB.exists_isMaxOn hBn hc.continuousOn
  let R := c y-t+1
  have hR : 0<R := by
    have hh : t<c y := hKB N hy
    dsimp [R]; linarith
  let s : ℕ→ℝ := fun k=>1/((k:ℝ)+2)
  have hs : ∀ k,0<s k := fun _=>by unfold s; positivity
  have hs1 : ∀ k,s k<1 := by
    intro k
    unfold s
    apply (div_lt_one (by positivity)).2
    have H : (0:ℝ)≤k := by positivity
    linarith
  let C : ℕ→Set (RealCoords n) := fun k=>{x | t<c x∧c x<t+s k*R}
  have hC : ∀ k,MeasurableSet (C k) := fun k=>
    (measurableSet_lt measurable_const hc.measurable).inter (measurableSet_lt hc.measurable measurable_const)
  have hsub : ∀ k,(1-s k)•A+s k•B⊆C k := by
    intro k X hX
    obtain ⟨Y,hY,Z,hZ,rfl⟩ := mem_add.mp hX
    obtain ⟨x,hx,rfl⟩ := mem_smul_set.mp hY
    obtain ⟨z,hz,rfl⟩ := mem_smul_set.mp hZ
    have hx' : c x=t := hx
    have hzl : t<c z := hKB N hz
    have hzu : c z≤c y := hymax hz
    change t<c ((1-s k)•x+s k•z)∧c ((1-s k)•x+s k•z)<t+s k*R
    rw [hAff,hx']
    constructor
    · nlinarith [mul_pos (hs k) (sub_pos.mpr hzl)]
    · dsimp [R]
      nlinarith [mul_nonneg (hs k).le (sub_nonneg.mpr hzu),hs k]
  have H : ∀ k,(μ.real A)^(1-s k)*(μ.real B)^(s k)≤μ.real (C k) := fun k=>
    logConcave_measurable_mix hμ hA hB.measurableSet (hs k) (hs1 k) (hsub k)
  have Hlower : ∀ k,min (μ.real A) (μ.real B)≤μ.real (C k) := by
    intro k
    let r := min (μ.real A) (μ.real B)
    have hr : 0<r := lt_min hatom hBp
    have H' := (mul_le_mul (Real.rpow_le_rpow hr.le (min_le_left _ _) (by linarith [hs1 k]))
      (Real.rpow_le_rpow hr.le (min_le_right _ _) (hs k).le)
      (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg measureReal_nonneg _)).trans (H k)
    rw [←Real.rpow_add hr,show 1-s k+s k=1 by ring,Real.rpow_one] at H'
    exact H'
  have hAnt : Antitone C := by
    intro k l hkl x hx
    have hsl : s l≤s k := by
      unfold s
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hkl 2)
    exact ⟨hx.1,hx.2.trans_le (add_le_add_left (mul_le_mul_of_nonneg_right hsl hR.le) _)⟩
  have hslim : Tendsto s atTop (𝓝 0) := by
    unfold s
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
    · exact fun k=>by positivity
    · exact fun k=>one_div_le_one_div_of_le (by positivity) (by linarith)
  have hInter : (⋂ k,C k)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have h0 := mem_iInter.mp hx 0
    have hlim : Tendsto (fun k=>t+s k*R) atTop (𝓝 t) := by
      simpa using tendsto_const_nhds.add (hslim.mul tendsto_const_nhds)
    have H := ge_of_tendsto hlim (Eventually.of_forall (fun k=>(mem_iInter.mp hx k).2.le))
    exact not_le_of_gt h0.1 H
  have hlim := tendsto_measure_iInter_atTop (μ:=μ) (fun k=>(hC k).nullMeasurableSet)
    hAnt ⟨0,measure_ne_top μ _⟩
  rw [hInter,measure_empty] at hlim
  have hlimR : Tendsto (fun k=>μ.real (C k)) atTop (𝓝 0) := by
    simpa using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
  have hh := ge_of_tendsto hlimR (Eventually.of_forall Hlower)
  exact not_le_of_gt (lt_min hatom hBp) hh

theorem affine_projection_atom_constant {n : ℕ} {μ : Measure (RealCoords n)}
    [IsProbabilityMeasure μ] (hμ : LogConcaveMeasure μ)
    {c : RealCoords n→ℝ} (hc : Continuous c) (hAff : IsActualAffine c) {t : ℝ}
    (hatom : 0<μ.real {x | c x=t}) : ∀ᵐ x ∂μ,c x=t := by
  have hright := affine_projection_atom_no_above hμ hc hAff hatom
  have hAffn : IsActualAffine (-c) := by
    intro x y s
    change -c ((1-s)•x+s•y)=(1-s)*(-c x)+s*(-c y)
    rw [hAff]
    ring
  have hset : {x : RealCoords n | (-c) x= -t}={x | c x=t} := by
    ext x
    simp [Pi.neg_apply]
  have hatomn : 0<μ.real {x : RealCoords n | (-c) x= -t} := by rwa [hset]
  have hleft := affine_projection_atom_no_above hμ hc.neg hAffn hatomn
  have hset' : {x : RealCoords n | -t<(-c) x}={x | c x<t} := by
    ext x
    simp [Pi.neg_apply]
  change μ.real {x : RealCoords n | -t<(-c) x}=0 at hleft
  rw [hset'] at hleft
  have hr0 : μ {x | t<c x}=0 := ((ENNReal.toReal_eq_zero_iff _).mp hright).resolve_right (measure_ne_top _ _)
  have hl0 : μ {x | c x<t}=0 := ((ENNReal.toReal_eq_zero_iff _).mp hleft).resolve_right (measure_ne_top _ _)
  have hR := measure_zero_iff_ae_nmem.mp hr0
  have hL := measure_zero_iff_ae_nmem.mp hl0
  filter_upwards [hR,hL] with x hx hy
  exact le_antisymm (le_of_not_gt hx) (le_of_not_gt hy)

theorem affine_projection_no_atom {n : ℕ} {μ : Measure (RealCoords n)}
    [IsProbabilityMeasure μ] (hμ : LogConcaveMeasure μ)
    {c : RealCoords n→ℝ} (hc : Continuous c) (hAff : IsActualAffine c)
    (hnc : ¬∃ t : ℝ, ∀ᵐ x ∂μ,c x=t) :
    ∀ t, μ {x | c x=t}=0 := by
  intro t
  by_contra h
  have hp : 0<μ.real {x | c x=t} := ENNReal.toReal_pos h (measure_ne_top _ _)
  exact hnc ⟨t,affine_projection_atom_constant hμ hc hAff hp⟩

end
end R193.Actual
