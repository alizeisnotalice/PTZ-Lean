import R136.BVZeroDensityNull
import R136.BVStepTraceTail
import R136.ActualApertureNecessity
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

/-- At every actual input step, aperture at least one makes both maximal
traces equal its finite actual pointwise maximal value, in density. -/
theorem actualMax_constant_trace_density {d:ℕ} [Nonempty (Fin d)] {α:ℝ} (hα:1≤α)
    {g:BVSpace d→ℝ} (hm:Measurable g) (hg:Integrable g volume) (hn:∀y,0≤g y)
    (x e:BVSpace d) (he:‖e‖=1) {a b:ℝ} (hab:a≤b)
    (hE:Tendsto (fun r:ℝ=>posBallAvg (stepError g a b x e) x r) (𝓝[>] 0) (𝓝 0))
    {δ:ℝ} (hδ:0<δ):
    Tendsto (fun r:ℝ=>volume {y:BVSpace d|y∈ball x r ∧ δ≤|actualMaxReal α g y-actualMaxReal α g x|}/volume (ball x r))
      (𝓝[>] 0) (𝓝 0):=by
  have hα':0<α:=zero_lt_one.trans_le hα
  let M:=posMax α (fun y=>ENNReal.ofReal (g y))
  let U:=actualMaxReal α g
  let p:=U x
  have ha:=step_trace_nonneg hm hn x e he hab hE
  have hb:0≤b:=ha.trans hab
  have hFin:M x≠⊤:=step_model_finite_value hα'.le ha hab hm hg hn x e hE
  have hMx:M x=ENNReal.ofReal p:=(ENNReal.ofReal_toReal hFin).symm
  have hBound:=step_model_contact_lower hα'.le ha hab hm hn x e he hE
  rw [capRate_eq_one hα e he,mul_one,add_tsub_cancel_of_le (ENNReal.ofReal_le_ofReal hab)] at hBound
  have hTrace(y:BVSpace d):upperTraceBound (M x) (ENNReal.ofReal b) x e y=M x:=by unfold upperTraceBound;rw [max_eq_left hBound];split_ifs <;> rfl
  let η:=ENNReal.ofReal (δ/2)
  have hη:0<η:=ENNReal.ofReal_pos.mpr (by positivity)
  dsimp [M] at hTrace
  let BadHi(r:ℝ):Set (BVSpace d):={y|y∈ball x r ∧ M y+η<M x}
  let BadLo(r:ℝ):Set (BVSpace d):={y|y∈ball x r ∧ M x+η<M y}
  have hHi:Tendsto (fun r=>volume (BadHi r)/volume (ball x r)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa only [BadHi,M,hTrace] using step_lower_trace_density hα'.le ha hab hm hg hn x e hE hη ENNReal.ofReal_ne_top
  have hd:0<d:=by simpa only [Fintype.card_fin] using (Fintype.card_pos (α:=Fin d))
  have hLo:Tendsto (fun r=>volume (BadLo r)/volume (ball x r)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa only [BadLo,M,hTrace] using step_upper_trace_density hd hα' ha hab hm hg hn x e he hE hη ENNReal.ofReal_ne_top
  have HT:Tendsto (fun r=>volume (BadHi r)/volume (ball x r)+volume (BadLo r)/volume (ball x r)) (𝓝[>] (0:ℝ)) (𝓝 0):=by simpa using hHi.add hLo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds HT (Eventually.of_forall fun _=>zero_le _)
  apply Eventually.of_forall
  intro r
  rw [←ENNReal.add_div]
  apply ENNReal.div_le_div_right
  refine (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [posMax_nonnegative_ae_finite hα'.le hg hn] with y hyfin hy
  change y∈ball x r ∧ δ≤|U y-p| at hy
  by_cases hB:M y+η<M x
  · exact Or.inl ⟨hy.1,hB⟩
  by_cases hB':M x+η<M y
  · exact Or.inr ⟨hy.1,hB'⟩
  have H:=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hyfin,ENNReal.ofReal_ne_top⟩) (le_of_not_gt hB)
  have HH:=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hFin,ENNReal.ofReal_ne_top⟩) (le_of_not_gt hB')
  rw [ENNReal.toReal_add hyfin ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (by positivity)] at H
  rw [ENNReal.toReal_add hFin ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (by positivity)] at HH
  change p≤U y+δ/2 at H
  change U y≤p+δ/2 at HH
  have Habs:|U y-p|≤δ/2:=abs_le.mpr ⟨by linarith,by linarith⟩
  exact ((not_le_of_gt (show δ/2<δ by linarith)) (hy.2.trans Habs)).elim

theorem actualMax_continuity_hausdorff_ae {n:ℕ} (hn:1≤n) {α:ℝ} (hα:1≤α)
    {g:BVSpace (n+1)→ℝ} (hm:Measurable g) (hg:Integrable g volume) (hN:∀y,0≤g y)
    (G:PolarGradient univ g) (hUloc:LocallyIntegrable (actualMaxReal α g) volume)
    (K:PolarGradient univ (actualMaxReal α g)):
    ∀ᵐ x ∂μH[(n:ℝ)],x∈strongContinuityLocus (actualMaxReal α g):=by
  letI:Nonempty (Fin (n+1)):=⟨0⟩
  let U:=actualMaxReal α g
  have hUm:Measurable U:=actualMaxReal_measurable (zero_le_one.trans hα) g
  have hUN:∀y,0≤U y:=fun _=>ENNReal.toReal_nonneg
  filter_upwards [actualBV_nonnegative_step_ae hn hm hg hN G,
    actualBV_nonnegative_local_step_ae hn hUm hUloc hUN K] with x hx hxU
  obtain ⟨a,b,e,he,hab,hE⟩:=hx
  obtain ⟨c,d,f,hf,hcd,hF⟩:=hxU
  have H:=constant_density_identifies_strong_trace hUm x f hf c d (U x) hF
    (fun δ hδ=>actualMax_constant_trace_density hα hm hg hN x e he hab hE hδ)
  refine ⟨U x,?_⟩
  unfold strongApproxValue
  rw [H.1,H.2] at hF
  have hEq:stepError U (U x) (U x) x f=(fun y=>ENNReal.ofReal |U y-U x|):=by funext y;simp [stepError]
  rw [hEq] at hF
  exact hF

/-- Genuine absolute continuity of the maximal output variation for
aperture ≥1. The exact global BV existence is the separate R17 paper
dependency; no additional jump or contact hypothesis is required. -/
theorem actualMax_mass_ac_of_variation {n:ℕ} (hn:1≤n) {α:ℝ} (hα:1≤α)
    {g:BVSpace (n+1)→ℝ} (hm:Measurable g) (hg:Integrable g volume) (hN:∀y,0≤g y)
    (G:PolarGradient univ g) (hUloc:LocallyIntegrable (actualMaxReal α g) volume)
    (K:PolarGradient univ (actualMaxReal α g)):
    K.mass≪volume:=by
  letI:IsFiniteMeasure K.mass:=⟨K.finite⟩
  let U:=actualMaxReal α g
  have hAE:=actualMax_continuity_hausdorff_ae hn hα hm hg hN G hUloc K
  have hAEK:= (actualBV_mass_ac_hausdorff hUloc K).ae_le hAE
  have hN0:K.mass (strongContinuityLocus U)ᶜ=0:=by simpa only [ae_iff,mem_setOf_eq,mem_compl_iff] using hAEK
  let μ:=K.mass.singularPart volume
  letI:IsFiniteMeasure μ:=⟨((K.mass.singularPart_le volume) univ).trans_lt K.finite⟩
  let A:=HcorePieces μ n
  have hAK(j:ℕ):K.mass (A j)=0:=by
    let T:=A j∩strongContinuityLocus U
    have hH:μH[(n:ℝ)] T<⊤:=(measure_mono inter_subset_left).trans_lt ((HcorePieces_spec μ n).1 j).2
    have hT:K.mass T=0:=actualBV_continuity_finite_hausdorff_null hUloc K hH inter_subset_right
    have hSub:A j⊆T∪(strongContinuityLocus U)ᶜ:=by
      intro x hx; by_cases h:x∈strongContinuityLocus U
      · exact Or.inl ⟨hx,h⟩
      · exact Or.inr h
    exact measure_mono_null hSub (measure_union_null hT hN0)
  have hCore:μ (Hcore μ n)=0:=measure_iUnion_null fun j=>le_antisymm (((K.mass.singularPart_le volume) (A j)).trans_eq (hAK j)) (zero_le _)
  have hCant:=actual_maximal_no_Cantor (zero_lt_one.trans_le hα) hg hN G hUloc K
  change μ.restrict (Hcore μ n)ᶜ=0 at hCant
  have hCompl:μ (Hcore μ n)ᶜ=0:=Measure.restrict_eq_zero.mp hCant
  have hμ:μ=0:=by
    refine Measure.measure_univ_eq_zero.mp ?_
    have H:μ univ≤μ (Hcore μ n)+μ (Hcore μ n)ᶜ:=by rw [←union_compl_self (Hcore μ n)];exact measure_union_le _ _
    rw [hCore,hCompl,zero_add] at H
    exact le_antisymm H (zero_le _)
  have hDec:=K.mass.rnDeriv_add_singularPart volume
  change volume.withDensity (K.mass.rnDeriv volume)+μ=K.mass at hDec
  rw [hμ,add_zero] at hDec
  rw [←hDec]
  exact withDensity_absolutelyContinuous _ _

end
end R136
