import R136.BVLipschitzCutoff
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2200000

lemma singular_submeasure_zero_on_equal_ac {d:ℕ} {ν μ ζ:Measure (BVSpace d)}
    (hν:ν≤μ) (hSing:ν⟂ₘ volume) (hζ:ζ≪volume) {A:Set (BVSpace d)} (hA:MeasurableSet A)
    (hEq:μ.restrict A=ζ.restrict A):ν A=0:=by
  obtain ⟨N,hN,hνN,hVol⟩:=hSing
  have hνR:ν.restrict Nᶜ=ν:=Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff];simpa using hνN)
  apply le_antisymm ?_ (zero_le _)
  calc
    ν A=(ν.restrict Nᶜ) A:=by rw [hνR]
    _=ν (A∩Nᶜ):=Measure.restrict_apply hA
    _≤μ (A∩Nᶜ):=hν _
    _=(μ.restrict A) Nᶜ:=by rw [Measure.restrict_apply hN.compl,inter_comm]
    _=(ζ.restrict A) Nᶜ:=by rw [hEq]
    _≤ζ Nᶜ:=Measure.restrict_le_self _
    _=0:=hζ hVol

/-- The true maximal-output Cantor variation vanishes once the output has
an actual finite gradient and is locally integrable. This proves the
Cantor-elimination argument of Theorem 1.2 from the actual contact theorem,
the actual constant-step trace inequality, and the actual large-radius
Lipschitz bound. The global output-BV existence theorem itself is a separate
preprint (2612.07139). -/
theorem actual_maximal_no_Cantor_of_actualBV {n:ℕ} {α:ℝ} (hα:0<α)
    {g:BVSpace (n+1)→ℝ} (hm:Measurable g) (hg:Integrable g volume) (hn:∀y,0≤g y)
    (G:PolarGradient univ g)
    (hUloc:LocallyIntegrable (actualMaxReal α g) volume)
    (K:PolarGradient univ (actualMaxReal α g)):
    haveI:IsFiniteMeasure K.mass:=⟨K.finite⟩
    actualCantorMass K.mass n=0:=by
  letI:IsFiniteMeasure K.mass:=⟨K.finite⟩
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  let U:=actualMaxReal α g
  let M:=posMax α (fun y=>ENNReal.ofReal (g y))
  let ν:=actualCantorMass K.mass n
  have hν:ν≤K.mass:=actualCantorMass_le _ _
  have hνH:=actualCantorMass_null K.mass n
  have hνS:=actualCantorMass_singular K.mass n
  let S:=strongContinuityLocus g∩strongContinuityLocus U
  have hS:MeasurableSet S:=(strongContinuityLocus_measurable hg).inter (strongContinuityLocus_local_measurable hUloc)
  have hνSfull:∀ᵐ x ∂ν,x∈S:=by
    filter_upwards [actualBV_diffuse_strongApprox_ae hg G ν hνH,
      actualBV_diffuse_local_strongApprox_ae hUloc K ν hνH] with x hx hy
    exact ⟨hx,hy⟩
  have hStrong (x:BVSpace (n+1)) (hx:x∈S):
      strongApproxValue g x (actualPreciseRep g x) ∧ strongApproxValue U x (U x) ∧ M x≠⊤ ∧
      actualPreciseRep g x≤U x:=by
    have hL:=hx.1
    rw [strongContinuityLocus_canonical hg] at hL
    obtain ⟨V,hV⟩:=hx.2
    have hVal:=strong_input_output_contact_value hα hm hg hn hUloc hL hV
    have hFin: M x≠⊤:=(strong_input_max_finite hα.le hm hg hn hL).1
    have hVu:strongApproxValue U x (U x):=by
      rw [hVal] at hV
      exact hV
    refine ⟨hL,hVu,hFin,?_⟩
    have H:=ENNReal.toReal_mono hFin (strong_input_max_finite hα.le hm hg hn hL).2
    simpa only [ENNReal.toReal_ofReal (strongApproxValue_nonneg hg.locallyIntegrable hn hL)] using H
  let A:=S∩{x|U x=actualPreciseRep g x}
  have hA:MeasurableSet A:=hS.inter (measurableSet_eq_fun (actualMaxReal_measurable hα.le g) (actualPreciseRep_measurable hg))
  have hGA:G.mass A=0:=by
    have H:=actual_strongContinuity_strict_contact α hα hg hn G
    rw [ae_restrict_iff' (strongContinuityLocus_measurable hg)] at H
    have hAe:∀ᵐ x ∂G.mass,x∉A:=by
      filter_upwards [H] with x hx hxA
      have hs:=hStrong x hxA.1
      have hE:ENNReal.ofReal (actualPreciseRep g x)=M x:=by
        rw [←hxA.2]
        exact ENNReal.ofReal_toReal hs.2.2.1
      have hlt:=hx hxA.1.1
      rw [hE] at hlt
      exact lt_irrefl _ hlt
    rw [ae_iff] at hAe
    simpa using hAe
  have hKA:K.mass A=0:=by
    have H:=actualBV_mass_eq_on_strongContact hg.locallyIntegrable hUloc G K hA
      (fun x hx=>by
        have hs:=hStrong x hx.1
        exact ⟨actualPreciseRep g x,hs.1,hx.2 ▸ hs.2.1⟩)
    have H' := congrArg (fun μ:Measure (BVSpace (n+1))=>μ univ) H
    simpa [hGA] using H'.symm
  have hνA:ν A=0:=le_antisymm ((hν A).trans_eq hKA) (zero_le _)
  let B(k:ℕ):Set (BVSpace (n+1)):=S∩{x|U x=largeMax α (dyadicRadius k) g x}
  have hB(k:ℕ):MeasurableSet (B k):=hS.inter (measurableSet_eq_fun (actualMaxReal_measurable hα.le g)
    (largeMax_lipschitz (dyadicRadius_pos k) hα.le hg G).continuous.measurable)
  have hνB(k:ℕ):ν (B k)=0:=by
    have hPart(j:ℕ):ν (B k∩ball (0:BVSpace (n+1)) ((j:ℝ)+1))=0:=by
      let C:=B k∩ball (0:BVSpace (n+1)) ((j:ℝ)+1)
      have hC:MeasurableSet C:=(hB k).inter measurableSet_ball
      obtain ⟨w,H,hw,hH,hApprox⟩:=largeMax_local_AC_comparator (dyadicRadius_pos k) hα.le hg hn G j
      have hEq:=actualBV_mass_eq_on_strongContact hUloc hw.locallyIntegrable K H hC
        (fun x hx=>by
          have hs:=hStrong x hx.1.1
          refine ⟨U x,hs.2.1,?_⟩
          rw [hx.1.2]
          exact hApprox x hx.2)
      exact singular_submeasure_zero_on_equal_ac hν hνS hH hC hEq
    have hCover:B k⊆⋃j:ℕ,B k∩ball (0:BVSpace (n+1)) ((j:ℝ)+1):=by
      intro x hx
      obtain ⟨j,hj⟩:=exists_nat_gt ‖x‖
      refine mem_iUnion.mpr ⟨j,hx,?_⟩
      simp only [mem_ball,dist_zero_right]
      linarith
    exact le_antisymm ((measure_mono hCover).trans (measure_iUnion_null hPart).le) (zero_le _)
  have hCover:S⊆A∪⋃k,B k:=by
    intro x hx
    have hs:=hStrong x hx
    by_cases h:U x=actualPreciseRep g x
    · exact Or.inl ⟨hx,h⟩
    · have hLt:actualPreciseRep g x<U x:=lt_of_le_of_ne hs.2.2.2 (Ne.symm h)
      have hL0:=strongApproxValue_nonneg hg.locallyIntegrable hn hs.1
      have hStrict:ENNReal.ofReal (actualPreciseRep g x)<M x:=by
        rw [←ENNReal.ofReal_toReal hs.2.2.1]
        exact (ENNReal.ofReal_lt_ofReal_iff (hL0.trans_lt hLt)).mpr hLt
      obtain ⟨k,hk⟩:=strict_contact_large_radius hα.le hm hg hn hs.1 hStrict
      exact Or.inr (mem_iUnion.mpr ⟨k,hx,hk⟩)
  have hSzero:ν S=0:=le_antisymm ((measure_mono hCover).trans (measure_union_null hνA (measure_iUnion_null hνB)).le) (zero_le _)
  have hR:ν.restrict S=ν:=Measure.restrict_eq_self_of_ae_mem hνSfull
  have hνzero:ν=0:=hR.symm.trans (Measure.restrict_eq_zero.mpr hSzero)
  exact hνzero

/-- Invariance by equality a.e. removes the measurable-representative
restriction in the no-Cantor theorem. -/
theorem actual_maximal_no_Cantor {n:ℕ} {α:ℝ} (hα:0<α)
    {g:BVSpace (n+1)→ℝ} (hg:Integrable g volume) (hn:∀y,0≤g y)
    (G:PolarGradient univ g) (hUloc:LocallyIntegrable (actualMaxReal α g) volume)
    (K:PolarGradient univ (actualMaxReal α g)):
    haveI:IsFiniteMeasure K.mass:=⟨K.finite⟩
    actualCantorMass K.mass n=0:=by
  let g':=fun y=>|hg.1.mk g y|
  have hm':Measurable g':=hg.1.stronglyMeasurable_mk.measurable.abs
  have he:g=ᵐ[(volume:Measure (BVSpace (n+1)))]g':=by
    filter_upwards [hg.1.ae_eq_mk] with y hy
    unfold g'
    rw [←hy,abs_of_nonneg (hn y)]
  have hi':Integrable g' volume:=hg.congr he
  have hM:=posMax_ae_congr_all (he.fun_comp ENNReal.ofReal) α
  have hU:actualMaxReal α g=actualMaxReal α g':=by
    funext x
    exact congrArg ENNReal.toReal (congrFun hM x)
  have H:=actual_maximal_no_Cantor_of_actualBV hα hm' hi' (fun _=>abs_nonneg _) (polarGradient_ae_congr G he)
    (hU ▸ hUloc) (polarGradient_ae_congr K (Eventually.of_forall fun x=>congrFun hU x))
  exact H

end
end R136
