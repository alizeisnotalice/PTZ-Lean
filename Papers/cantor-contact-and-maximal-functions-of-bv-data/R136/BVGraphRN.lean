import R136.BVJumpHeight
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

lemma surface_on_continuity_complement_ac {n:ℕ} (hn:1≤n) {u:BVSpace (n+1)→ℝ}
    (hm:Measurable u) (hu:LocallyIntegrable u volume) (hN:∀ y,0≤u y) (G:PolarGradient univ u)
    {A:Set (BVSpace (n+1))} (hAm:MeasurableSet A) (hA:A⊆(strongContinuityLocus u)ᶜ):
    (surfaceMeasure n).restrict A≪G.mass:=by
  intro S hS
  rw [Measure.restrict_apply' hAm,surfaceMeasure_null_iff]
  let T:Set (BVSpace (n+1)):=(S∩A)∩actualJumpSet u
  have hμ:G.mass T=0:=measure_mono_null (inter_subset_left.trans inter_subset_left) hS
  have hH:μH[(n:ℝ)] T=0:=actualJumpSet_hausdorff_null_of_mass_null hm hu G inter_subset_right hμ
  have H:(S∩A:Set (BVSpace (n+1))) ≤ᵐ[μH[(n:ℝ)]] T:=by
    filter_upwards [actualJumpSet_eq_continuity_complement_ae hn hm hu hN G] with x hx hxA
    exact ⟨hxA,Eq.mpr hx (hA hxA.2)⟩
  exact le_antisymm ((measure_mono_ae H).trans_eq hH) (zero_le _)

theorem jumpHeight_density_restricted_ae {n:ℕ} (hn:1≤n) {u:BVSpace (n+1)→ℝ}
    (hm:Measurable u) (hu:LocallyIntegrable u volume) (hN:∀ y,0≤u y) (G:PolarGradient univ u)
    {A:Set (BVSpace (n+1))} (hAm:MeasurableSet A) (hA:A⊆(strongContinuityLocus u)ᶜ):
    ∀ᵐ x ∂(surfaceMeasure n).restrict A,
       BVJumpHeight G.mass x≠⊤ ∧ Tendsto (fun r:ℝ=>((G.mass.restrict A) (closedBall x r)).toReal/r^n)
         (𝓝[>] 0) (𝓝 ((BVJumpHeight G.mass x).toReal*(unitVolume n).toReal)):=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  let ν:=(surfaceMeasure n).restrict A
  have hνH:ν≪(μH[(n:ℝ)]:Measure (BVSpace (n+1))):=
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans (surfaceMeasure_ac_hausdorff n)
  have hνμ:=surface_on_continuity_complement_ac hn hm hu hN G hAm hA
  have hDensity:=Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet G.mass hAm
  filter_upwards [hνH.ae_le (actualJumpSet_eq_continuity_complement_ae hn hm hu hN G),
    hνH.ae_le (actualBV_jump_polar_density_hausdorff_ae hn hm hu G),
    hνμ.ae_le hDensity,ae_restrict_mem (μ:=surfaceMeasure n) hAm] with x hx hD hRatio hxA
  have hxJ:x∈actualJumpSet u:=by
    have H:x∈(strongContinuityLocus u)ᶜ:=hA hxA
    exact Eq.mpr hx H
  obtain ⟨a,b,e,he,hab,hE⟩:=hxJ
  have hT: Tendsto (fun r:ℝ=>(G.mass (ball x r)).toReal/r^n) (𝓝[>] 0) (𝓝 ((b-a)*(unitVolume n).toReal)):=
    (hD a b e he hab hE).2
  have hHeight:=BVJumpHeight_eq_of_density G.mass x (sub_nonneg.mpr hab.le) hT
  have hT':=open_density_to_closed G.mass x n (mul_nonneg (sub_nonneg.mpr hab.le) ENNReal.toReal_nonneg) hT
  have hRatio':Tendsto (fun r:ℝ=>(G.mass (A∩closedBall x r)/G.mass (closedBall x r)).toReal) (𝓝[>] 0) (𝓝 1):=by
    have H:(A.indicator (fun _=>1:BVSpace (n+1)→ℝ≥0∞) x)=1:=indicator_of_mem hxA _
    change Tendsto _ _ (𝓝 (A.indicator (fun _=>1:BVSpace (n+1)→ℝ≥0∞) x)) at hRatio
    rw [H] at hRatio
    simpa only [Function.comp_def,ENNReal.toReal_one] using (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp hRatio
  have H:=hRatio'.mul hT'
  have HE(r:ℝ):((G.mass (A∩closedBall x r)/G.mass (closedBall x r)).toReal)*((G.mass (closedBall x r)).toReal/r^n)=
    ((G.mass.restrict A) (closedBall x r)).toReal/r^n:=by
    rw [Measure.restrict_apply measurableSet_closedBall,inter_comm (closedBall x r),ENNReal.toReal_div]
    by_cases h:G.mass (closedBall x r)=0
    · have hh:G.mass (A∩closedBall x r)=0:=measure_mono_null inter_subset_right h
      rw [h,hh,ENNReal.toReal_zero];simp
    · have H0: (G.mass (closedBall x r)).toReal≠0:=ENNReal.toReal_ne_zero.mpr ⟨h,measure_ne_top _ _⟩
      field_simp [H0]
  refine ⟨by rw [hHeight];exact ENNReal.ofReal_ne_top,?_⟩
  rw [hHeight,ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
  simpa only [one_mul] using H.congr HE

/-- For surface measure restricted to a measurable graph patch, its
normalized ball mass lies between the corresponding full transverse
density times L^(-n), and the full upper density L^n. -/
theorem graph_surface_asymptotic_bounds_ae {n:ℕ} [Nonempty (Fin n)]
    (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    {f:BVSpace n→ℝ} {K:ℝ≥0} (hf:LipschitzWith K f)
    {A:Set (BVSpace (n+1))} (hA:A⊆range (graphChart B i f)) (hAm:MeasurableSet A)
    {R:ℝ} (hR:A⊆closedBall 0 R):
    ∀ᵐ x ∂(surfaceMeasure n).restrict A,
      ∃ g:ℝ→ℝ,Tendsto g (𝓝[>] 0) (𝓝 ((unitVolume n).toReal/(1+(K:ℝ))^n)) ∧
        ∀ r:ℝ,0 < r → g r≤((surfaceMeasure n).restrict A (closedBall x r)).toReal/r^n ∧
        ((surfaceMeasure n).restrict A (closedBall x r)).toReal/r^n≤(1+(K:ℝ))^n*(unitVolume n).toReal:=by
  let P:=planeProjection B i
  let Z:=P '' A
  let ν:=(surfaceMeasure n).restrict A
  let L:ℝ:=1+(K:ℝ)
  have hL:0<L:=by unfold L;positivity
  have hZm:MeasurableSet Z:=graphProjection_image_measurable B i hf hA hAm
  letI:IsFiniteMeasure ν:=⟨by rw [Measure.restrict_apply_univ];exact graph_surface_bounded_finite B i hf hA hR⟩
  have hZ:=Besicovitch.ae_tendsto_measure_inter_div (volume:Measure (BVSpace n)) Z
  have hBad:(volume.restrict Z) {x|¬Tendsto (fun r=>volume (Z∩closedBall x r)/volume (closedBall x r)) (𝓝[>] 0) (𝓝 1)}=0:=ae_iff.mp hZ
  have hAE:∀ᵐ x ∂ν,Tendsto (fun r=>volume (Z∩closedBall (P x) r)/volume (closedBall (P x) r)) (𝓝[>] 0) (𝓝 1):=
    ae_iff.mpr (graph_surface_density_transfer B i hf hA hAm hBad)
  filter_upwards [hAE,ae_restrict_mem (μ:=surfaceMeasure n) hAm] with x hx hxA
  let g:=fun r:ℝ=>(volume (Z∩closedBall (P x) (r/L))).toReal/r^n
  have hS:Tendsto (fun r:ℝ=>r/L) (𝓝[>] (0:ℝ)) (𝓝[>] 0):=tendsto_nhdsWithin_iff.mpr ⟨
    by simpa using (show ContinuousAt (fun r:ℝ=>r/L) 0 from continuousAt_id.div_const L).continuousWithinAt.tendsto,
    (show ∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),0<r from self_mem_nhdsWithin).mono fun r hr=>div_pos hr hL⟩
  have hT:Tendsto (fun r:ℝ=>(volume (Z∩closedBall (P x) (r/L))/volume (closedBall (P x) (r/L))).toReal)
      (𝓝[>] 0) (𝓝 1):=by
    simpa only [Function.comp_def,ENNReal.toReal_one] using (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp (hx.comp hS)
  have hTG:Tendsto g (𝓝[>] 0) (𝓝 ((unitVolume n).toReal/L^n)):=by
    have H:=hT.mul_const ((unitVolume n).toReal/L^n)
    rw [one_mul] at H
    apply H.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hR':0<r/L:=div_pos hr hL
    rw [ENNReal.toReal_div,volume_closedBall_scale_actual _ hR',ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hR'.le _),div_pow]
    change _=(volume (Z∩closedBall (P x) (r/L))).toReal/r^n
    field_simp [hL.ne',(show 0<r from hr).ne',(ENNReal.toReal_pos (unitVolume_pos n).ne' (unitVolume_ne_top n)).ne'];ring
  refine ⟨g,hTG,?_⟩
  intro r hr
  have ⟨hLow,hHi⟩:=graph_surface_density_bounds B i hf hA hAm x hxA hr
  have hFin:ν (closedBall x r)≠⊤:=measure_ne_top _ _
  have HLow:=ENNReal.toReal_mono hFin hLow
  refine ⟨div_le_div_of_nonneg_right HLow (pow_nonneg hr.le _),?_⟩
  have HHi:=hHi.trans (mul_le_mul_left' (measure_mono inter_subset_right) _)
  have HHi':((↑(1+K):ℝ≥0∞)^n*volume (closedBall (P x) r))≠⊤:=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) measure_closedBall_lt_top.ne
  have HH:=ENNReal.toReal_mono HHi' HHi
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.coe_toReal,NNReal.coe_add,NNReal.coe_one,volume_closedBall_scale_actual _ hr,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hr.le _)] at HH
  refine (div_le_div_of_nonneg_right HH (pow_nonneg hr.le _)).trans_eq ?_
  field_simp [hr.ne'];ring

end
end R136
