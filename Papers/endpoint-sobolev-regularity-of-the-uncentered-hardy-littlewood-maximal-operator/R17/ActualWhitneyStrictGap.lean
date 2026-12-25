import R17.WhitneyDeepBall
namespace R17
open MeasureTheory Set Metric Real Filter R136
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {d:ℕ}[Nonempty (Fin d)]

lemma exceptional_distance_bound {O:Set (X d)}(hO:IsOpen O){R:ℝ}(hR:0<R)
    (hvol:volume O<volume (ball (0:X d) R)):
    Oᶜ.Nonempty ∧ ∀x∈O,0< infDist x Oᶜ ∧ infDist x Oᶜ ≤ R:=by
  have hn:Oᶜ.Nonempty:=by
    by_contra h
    have he:Oᶜ=∅:=not_nonempty_iff_eq_empty.mp h
    have hOeq:O=univ:=by rw [←compl_compl O,he,compl_empty]
    exact (not_le_of_gt hvol) (measure_mono (by rw [hOeq];exact subset_univ _))
  refine ⟨hn,?_⟩
  intro x hx
  refine ⟨(hO.isClosed_compl.notMem_iff_infDist_pos hn).mp (by simpa using hx),?_⟩
  apply le_of_not_gt
  intro h
  have hB:ball x R⊆O:=by
    intro y hy
    by_contra hy'
    have hh:infDist x Oᶜ ≤ dist x y:=infDist_le_dist_of_mem hy'
    have hy'':dist y x<R:=hy
    rw [dist_comm x y] at hh
    linarith
  have hVol:volume (ball x R)=volume (ball (0:X d) R):=by rw [volume_ball_scale x hR,volume_ball_scale (0:X d) hR]
  exact (not_le_of_gt hvol) (hVol.symm.trans_le (measure_mono hB))

lemma exceptional_deep_distance {O:Set (X d)}(hn:Oᶜ.Nonempty)(x:X d){r:ℝ}
    (hB:ball x r⊆O):r≤ infDist x Oᶜ:=by
  apply (le_infDist hn).mpr
  intro y hy
  by_contra h
  have hh:y∈ball x r:=by
    rw [mem_ball,dist_comm]
    exact lt_of_not_ge h
  exact hy (hB hh)

/-- Exact strict-gap local concentration estimate for a single datum:
if the maximal value exceeds the local reference level uniformly on a
cube, then output variation on the true small-radius-dominance set
is paid by input variation inside the genuine weak-max exceptional
set in the triple cube. The only premise not proved here is the
separate actual maximizing-sample differential/selection theorem. -/
theorem actual_whitney_strict_gap_charge (hd:2≤d)(a A:ℝ)(ha:0<a)(hA:a≤A):
    ∃C:ℝ,0<C ∧ ∃ L:ℝ,0<L ∧
    ∀α:ℝ,a≤α→α≤A→∀g:X d→ℝ,Integrable g volume→(∀x,0≤g x)→
    ∀G:PolarGradient univ g,∀H:X d→X d,Measurable H→
    ∀U:PolarGradient univ (actualMaxReal α g),LocallyIntegrable (actualMaxReal α g) volume→
    (∀E:Set (X d),MeasurableSet E→U.mass E=∫⁻x in E,ENNReal.ofReal ‖H x‖)→
    ActualTailMaximizerData α g H→∀c:X d,∀R:ℝ,0<R→
    ∀t:ℝ,0<t→(1+A)*t≤R→∀m ε:ℝ,0<ε→
    (∀x∈openCube c R,m+2*ε<actualMaxReal α g x)→
    volume (whitneyExceptional g c R m ε L A)<volume (ball (0:X d) R)→
    U.mass ((openCube c R)∩{x|largeMax α t g x<actualMaxReal α g x})≤
      ENNReal.ofReal C*G.mass ((whitneyExceptional g c R m ε L A)∩openCube c (3*R)):=by
  obtain ⟨C,hC,HC⟩:=actual_whitney_contact_charge hd a A ha hA
  have hd0:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hAp:0<A:=ha.trans_le hA
  have hAp0:0≤A:=hAp.le
  let L:=32*(d:ℝ)*(1+A)
  have hL:0<L:=by unfold L;positivity
  refine ⟨C,hC,L,hL,?_⟩
  intro α hα hαA g hg hN G H hHm U hUloc hUden hSel c R hR t ht htr m ε hε hGap hvol
  let u:=actualMaxReal α g
  let O:=whitneyExceptional g c R m ε L A
  let Q:=openCube c R
  let E:Set (X d):=Q∩{x|largeMax α t g x<u x}
  let E1:Set (X d):=E∩{x|H x≠0}
  let E2:Set (X d):=E1∩{x|0< infDist x Oᶜ ∧ infDist x Oᶜ ≤ R}
  have hα0:0≤α:=ha.le.trans hα
  have hO:IsOpen O:=whitneyExceptional_open g c R m ε L A
  obtain ⟨hOne,hDist⟩:=exceptional_distance_bound hO hR hvol
  have hu:Measurable u:=(posMax_measurable hα0 _).ennreal_toReal
  have hLarge:Measurable (largeMax α t g):=(largeMax_lipschitz ht hα0 hg G).continuous.measurable
  have hE:MeasurableSet E:=(openCube_measurable c R).inter (measurableSet_lt hLarge hu)
  have hE1:MeasurableSet E1:=hE.inter ((measurableSet_eq_fun hHm measurable_const).compl)
  have hE2:MeasurableSet E2:=hE1.inter ((measurableSet_lt measurable_const (continuous_infDist_pt _).measurable).inter
    (measurableSet_le (continuous_infDist_pt _).measurable measurable_const))
  have hUac:U.mass≪volume:=by
    intro S hS
    let T:=toMeasurable volume S
    have hT:MeasurableSet T:=measurableSet_toMeasurable _ _
    have hT0:volume T=0:=by rw [measure_toMeasurable,hS]
    apply measure_mono_null (subset_toMeasurable _ _)
    rw [hUden T hT,Measure.restrict_eq_zero.mpr hT0,lintegral_zero_measure]
  have hEq:U.mass E=U.mass E1:=by
    have hZero:U.mass (E\E1)=0:=by
      rw [hUden _ (hE.diff hE1)]
      have hZ:∀ᵐx ∂(volume:Measure (X d)).restrict (E\E1),ENNReal.ofReal ‖H x‖=0:=by
        filter_upwards [ae_restrict_mem (μ:=volume) (hE.diff hE1)] with x hx
        have he:H x=0:=by
          by_cases h:H x=0
          · exact h
          · exact (hx.2 ⟨hx.1,h⟩).elim
        simp [he]
      rw [lintegral_congr_ae hZ,lintegral_zero]
    have he:E=ᵐ[U.mass]E1:=by
      have hh:∀ᵐ x ∂U.mass,x∉E\E1:=by rw [ae_iff];simpa using hZero
      filter_upwards [hh] with x hx
      apply propext
      change x∈E↔x∈E1
      exact ⟨fun h=>by_contra (fun hn=>hx ⟨h,hn⟩),fun h=>h.1⟩
    exact measure_congr he
  have hFin:∀ᵐx ∂volume,R136.posMax α (fun y=>ENNReal.ofReal (g y)) x≠⊤:=
    apertureMax_ae_finite (by omega) hα0 _ (by
      rw [←ofReal_integral_eq_lintegral_ofReal hg (Eventually.of_forall hN)]
      exact ENNReal.ofReal_ne_top)
  have hDeep:∀ᵐx ∂volume, x∈E1→∃rr:ℝ,0<rr∧rr≤t∧∃z:X d,‖z‖≤1∧
      ballAvg g (x+(α*rr) • z) rr=u x ∧ L*rr≤ infDist x Oᶜ ∧ x∈O:=by
    filter_upwards [hSel] with x hs hx
    obtain hz|⟨rr,hrr,z,hz,hMax,hOpt,q,hDiff⟩:=hs
    · exact (hx.2 hz).elim
    have hSmall:rr≤t:=by
      apply le_of_not_gt
      intro h
      have hNorm:‖(α*rr) • z‖≤α*rr:=by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
        exact (mul_le_mul_of_nonneg_left hz (by positivity)).trans_eq (mul_one _)
      have HH:=largeMax_ge_avg ht hg x ((α*rr) • z) h.le hNorm
      rw [hMax] at HH
      exact (not_lt_of_ge HH) hx.1.2
    have HGap:m+ε<ballAvg g (x+(α*rr) • z) rr:=by rw [hMax];linarith [hGap x hx.1.1]
    have hB:=actual_whitney_deep_ball hg.locallyIntegrable c x z hR hrr hSmall htr hε hL hα0 hαA hx.1.1 hz HGap
    have hxO:x∈O:=hB (mem_ball_self (mul_pos hL hrr))
    exact ⟨rr,hrr,hSmall,z,hz,hMax,exceptional_deep_distance hOne x hB,hxO⟩
  have hEq2:U.mass E1=U.mass E2:=by
    have he:E1=ᵐ[(volume:Measure (X d))]E2:=by
      filter_upwards [hDeep] with x hx
      apply propext
      change x∈E1↔x∈E2
      constructor
      · intro hx1
        obtain ⟨rr,hrr,hrrt,z,hz,hMax,hDepth,hOx⟩:=hx hx1
        exact ⟨hx1,(hDist x hOx)⟩
      · exact fun h=>h.1
    exact measure_congr (hUac.ae_le he)
  have hSub:E2⊆closedCube c R∩{x|0< infDist x Oᶜ ∧ infDist x Oᶜ ≤ R}:=by
    intro x hx
    exact ⟨openCube_subset_closedCube c R hx.1.1.1,hx.2⟩
  have hContact(k:ℕ):∀ᵐx ∂(volume:Measure (X d)).restrict (E2∩whitneyLayer O (closedCube c R) R k),
      actualMaxReal α g x=signedBand (Ioc 0 (whitneyBandRadius d A R k)) α g x:=by
    filter_upwards [ae_restrict_of_ae hDeep,ae_restrict_of_ae hFin,
      ae_restrict_mem (μ:=volume) (hE2.inter (whitneyLayer_compact (O:=O) (closedCube_isCompact c hR.le) R k).measurableSet)] with x hD hF hx
    obtain ⟨rr,hrr,hrrt,z,hz,hMax,hDepth,hOx⟩:=hD hx.1.1
    have hp:0<whitneyBandRadius d A R k:=by
      unfold whitneyBandRadius whitneyMeshRadius
      have h:=whitneyRadius_pos hR k
      positivity
    have hr:rr≤whitneyBandRadius d A R k:=by
      have hh:rr≤whitneyRadius R k/L:=(le_div_iff₀ hL).mpr ((mul_comm rr L).le.trans (hDepth.trans hx.2.2.2))
      have he:whitneyRadius R k/L=whitneyBandRadius d A R k:=by unfold L whitneyBandRadius whitneyMeshRadius;field_simp <;> ring
      exact hh.trans_eq he
    exact (actual_max_smallBand_contact hg hN hα0 hp hrr hr x z hz hF hMax).symm
  change U.mass E≤_
  rw [hEq,hEq2]
  exact HC α hα hαA g hg G U hUloc hUac O E2 hO hE2 c R hR hSub hContact


theorem actual_whitney_strict_gap_charge_ae (hd:2≤d)(a A:ℝ)(ha:0<a)(hA:a≤A):
    ∃C:ℝ,0<C ∧ ∃ L:ℝ,0<L ∧
    ∀α:ℝ,a≤α→α≤A→∀g:X d→ℝ,Integrable g volume→(∀x,0≤g x)→
    ∀G:PolarGradient univ g,∀H:X d→X d,Measurable H→
    ∀U:PolarGradient univ (actualMaxReal α g),LocallyIntegrable (actualMaxReal α g) volume→
    (∀E:Set (X d),MeasurableSet E→U.mass E=∫⁻x in E,ENNReal.ofReal ‖H x‖)→
    ActualTailMaximizerData α g H→∀c:X d,∀R:ℝ,0<R→
    ∀t:ℝ,0<t→(1+A)*t≤R→∀m ε:ℝ,0<ε→
    (∀ᵐx ∂(volume:Measure (X d)),x∈openCube c R→m+2*ε<actualMaxReal α g x)→
    volume (whitneyExceptional g c R m ε L A)<volume (ball (0:X d) R)→
    U.mass ((openCube c R)∩{x|largeMax α t g x<actualMaxReal α g x})≤
      ENNReal.ofReal C*G.mass ((whitneyExceptional g c R m ε L A)∩openCube c (3*R)):=by
  obtain ⟨C,hC,HC⟩:=actual_whitney_contact_charge hd a A ha hA
  have hd0:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hAp:0<A:=ha.trans_le hA
  have hAp0:0≤A:=hAp.le
  let L:=32*(d:ℝ)*(1+A)
  have hL:0<L:=by unfold L;positivity
  refine ⟨C,hC,L,hL,?_⟩
  intro α hα hαA g hg hN G H hHm U hUloc hUden hSel c R hR t ht htr m ε hε hGap hvol
  let u:=actualMaxReal α g
  let O:=whitneyExceptional g c R m ε L A
  let Q:=openCube c R
  let E:Set (X d):=Q∩{x|largeMax α t g x<u x}
  let E1:Set (X d):=E∩{x|H x≠0}
  let E2:Set (X d):=E1∩{x|0< infDist x Oᶜ ∧ infDist x Oᶜ ≤ R}
  have hα0:0≤α:=ha.le.trans hα
  have hO:IsOpen O:=whitneyExceptional_open g c R m ε L A
  obtain ⟨hOne,hDist⟩:=exceptional_distance_bound hO hR hvol
  have hu:Measurable u:=(posMax_measurable hα0 _).ennreal_toReal
  have hLarge:Measurable (largeMax α t g):=(largeMax_lipschitz ht hα0 hg G).continuous.measurable
  have hE:MeasurableSet E:=(openCube_measurable c R).inter (measurableSet_lt hLarge hu)
  have hE1:MeasurableSet E1:=hE.inter ((measurableSet_eq_fun hHm measurable_const).compl)
  have hE2:MeasurableSet E2:=hE1.inter ((measurableSet_lt measurable_const (continuous_infDist_pt _).measurable).inter
    (measurableSet_le (continuous_infDist_pt _).measurable measurable_const))
  have hUac:U.mass≪volume:=by
    intro S hS
    let T:=toMeasurable volume S
    have hT:MeasurableSet T:=measurableSet_toMeasurable _ _
    have hT0:volume T=0:=by rw [measure_toMeasurable,hS]
    apply measure_mono_null (subset_toMeasurable _ _)
    rw [hUden T hT,Measure.restrict_eq_zero.mpr hT0,lintegral_zero_measure]
  have hEq:U.mass E=U.mass E1:=by
    have hZero:U.mass (E\E1)=0:=by
      rw [hUden _ (hE.diff hE1)]
      have hZ:∀ᵐx ∂(volume:Measure (X d)).restrict (E\E1),ENNReal.ofReal ‖H x‖=0:=by
        filter_upwards [ae_restrict_mem (μ:=volume) (hE.diff hE1)] with x hx
        have he:H x=0:=by
          by_cases h:H x=0
          · exact h
          · exact (hx.2 ⟨hx.1,h⟩).elim
        simp [he]
      rw [lintegral_congr_ae hZ,lintegral_zero]
    have he:E=ᵐ[U.mass]E1:=by
      have hh:∀ᵐ x ∂U.mass,x∉E\E1:=by rw [ae_iff];simpa using hZero
      filter_upwards [hh] with x hx
      apply propext
      change x∈E↔x∈E1
      exact ⟨fun h=>by_contra (fun hn=>hx ⟨h,hn⟩),fun h=>h.1⟩
    exact measure_congr he
  have hFin:∀ᵐx ∂volume,R136.posMax α (fun y=>ENNReal.ofReal (g y)) x≠⊤:=
    apertureMax_ae_finite (by omega) hα0 _ (by
      rw [←ofReal_integral_eq_lintegral_ofReal hg (Eventually.of_forall hN)]
      exact ENNReal.ofReal_ne_top)
  have hDeep:∀ᵐx ∂volume, x∈E1→∃rr:ℝ,0<rr∧rr≤t∧∃z:X d,‖z‖≤1∧
      ballAvg g (x+(α*rr) • z) rr=u x ∧ L*rr≤ infDist x Oᶜ ∧ x∈O:=by
    filter_upwards [hSel,hGap] with x hs hGapp hx
    obtain hz|⟨rr,hrr,z,hz,hMax,hOpt,q,hDiff⟩:=hs
    · exact (hx.2 hz).elim
    have hSmall:rr≤t:=by
      apply le_of_not_gt
      intro h
      have hNorm:‖(α*rr) • z‖≤α*rr:=by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
        exact (mul_le_mul_of_nonneg_left hz (by positivity)).trans_eq (mul_one _)
      have HH:=largeMax_ge_avg ht hg x ((α*rr) • z) h.le hNorm
      rw [hMax] at HH
      exact (not_lt_of_ge HH) hx.1.2
    have HGap:m+ε<ballAvg g (x+(α*rr) • z) rr:=by rw [hMax];linarith [hGapp hx.1.1]
    have hB:=actual_whitney_deep_ball hg.locallyIntegrable c x z hR hrr hSmall htr hε hL hα0 hαA hx.1.1 hz HGap
    have hxO:x∈O:=hB (mem_ball_self (mul_pos hL hrr))
    exact ⟨rr,hrr,hSmall,z,hz,hMax,exceptional_deep_distance hOne x hB,hxO⟩
  have hEq2:U.mass E1=U.mass E2:=by
    have he:E1=ᵐ[(volume:Measure (X d))]E2:=by
      filter_upwards [hDeep] with x hx
      apply propext
      change x∈E1↔x∈E2
      constructor
      · intro hx1
        obtain ⟨rr,hrr,hrrt,z,hz,hMax,hDepth,hOx⟩:=hx hx1
        exact ⟨hx1,(hDist x hOx)⟩
      · exact fun h=>h.1
    exact measure_congr (hUac.ae_le he)
  have hSub:E2⊆closedCube c R∩{x|0< infDist x Oᶜ ∧ infDist x Oᶜ ≤ R}:=by
    intro x hx
    exact ⟨openCube_subset_closedCube c R hx.1.1.1,hx.2⟩
  have hContact(k:ℕ):∀ᵐx ∂(volume:Measure (X d)).restrict (E2∩whitneyLayer O (closedCube c R) R k),
      actualMaxReal α g x=signedBand (Ioc 0 (whitneyBandRadius d A R k)) α g x:=by
    filter_upwards [ae_restrict_of_ae hDeep,ae_restrict_of_ae hFin,
      ae_restrict_mem (μ:=volume) (hE2.inter (whitneyLayer_compact (O:=O) (closedCube_isCompact c hR.le) R k).measurableSet)] with x hD hF hx
    obtain ⟨rr,hrr,hrrt,z,hz,hMax,hDepth,hOx⟩:=hD hx.1.1
    have hp:0<whitneyBandRadius d A R k:=by
      unfold whitneyBandRadius whitneyMeshRadius
      have h:=whitneyRadius_pos hR k
      positivity
    have hr:rr≤whitneyBandRadius d A R k:=by
      have hh:rr≤whitneyRadius R k/L:=(le_div_iff₀ hL).mpr ((mul_comm rr L).le.trans (hDepth.trans hx.2.2.2))
      have he:whitneyRadius R k/L=whitneyBandRadius d A R k:=by unfold L whitneyBandRadius whitneyMeshRadius;field_simp <;> ring
      exact hh.trans_eq he
    exact (actual_max_smallBand_contact hg hN hα0 hp hrr hr x z hz hF hMax).symm
  change U.mass E≤_
  rw [hEq,hEq2]
  exact HC α hα hαA g hg G U hUloc hUac O E2 hO hE2 c R hR hSub hContact

end
end R17
