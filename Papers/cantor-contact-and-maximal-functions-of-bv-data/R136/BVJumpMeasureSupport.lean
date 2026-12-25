import R136.BVSurfaceNormalization
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

/-- Actual nontrivial step traces force nonvanishing actual mean oscillation,
so the genuine codimension-one jump set cannot be variation-null on a
positive Hausdorff-measure portion. -/
theorem actual_jump_oscillation {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ}
    (hm:Measurable u) (hu:LocallyIntegrable u volume) (x e:BVSpace d) (he:‖e‖=1)
    {a b:ℝ} (hab:a<b)
    (hE:Tendsto (fun r:ℝ=>posBallAvg (stepError u a b x e) x r) (𝓝[>] 0) (𝓝 0)):
    ¬Tendsto (ballMeanOscillation u x) (𝓝[>] 0) (𝓝 0):=by
  intro hOsc
  let δ:ℝ:=(b-a)/8
  have hδ:0<δ:=by unfold δ;linarith
  let C:=ENNReal.ofReal ((1/4:ℝ)^d)
  have hC:0<C:=ENNReal.ofReal_pos.mpr (by positivity)
  let A:=fun r=>stepTail u x e a b δ r
  let D:=fun r:ℝ=>{y|y∈ball x r ∧ δ≤|u y-realBallMean u x r|}
  have hT:=stepTail_tends_zero hm x e a b hδ hE
  have hT':Tendsto (fun r:ℝ=>volume (D r)/volume (ball x r)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have H:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp hOsc
    have HT:Tendsto (fun r:ℝ=>ENNReal.ofReal (ballMeanOscillation u x r)/ENNReal.ofReal δ) (𝓝[>] 0) (𝓝 0):=by
      simpa using ENNReal.Tendsto.div_const H (Or.inr (ENNReal.ofReal_pos.mpr hδ).ne')
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds HT (Eventually.of_forall fun _=>zero_le _)
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact oscillation_tail_bound hm hu x hr hδ
  have HT:Tendsto (fun r:ℝ=>volume (A r)/volume (ball x r)+volume (D r)/volume (ball x r)) (𝓝[>] 0) (𝓝 0):=by
    simpa only [A,add_zero] using hT.add hT'
  have H:∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),C≤volume (A r)/volume (ball x r)+volume (D r)/volume (ball x r):=by
    filter_upwards [self_mem_nhdsWithin] with r hr
    let m:=realBallMean u x r
    by_cases h:m≤(a+b)/2
    · let Q:=ball (x+(r/2)•e) (r/4)
      have hQ:volume Q/volume (ball x r)=C:=subball_volume_ratio x _ hr
      have H:Q⊆A r∪D r:=by
        intro y hy
        have hyB:=high_subball x e he hr hy
        by_cases hA:y∈A r
        · exact Or.inl hA
        · refine Or.inr ⟨hyB.1,?_⟩
          have H:|u y-b|<δ:=by
            by_contra! hn
            exact hA ⟨hyB.1,by rw [if_pos hyB.2];exact hn⟩
          change δ≤|u y-m|
          unfold δ at *
          exact (show (b-a)/8≤u y-m by linarith [neg_abs_le (u y-b)]).trans (le_abs_self _)
      rw [←hQ,←ENNReal.add_div]
      exact ENNReal.div_le_div_right ((measure_mono H).trans (measure_union_le _ _)) _
    · let Q:=ball (x-(r/2)•e) (r/4)
      have hQ:volume Q/volume (ball x r)=C:=subball_volume_ratio x _ hr
      have H:Q⊆A r∪D r:=by
        intro y hy
        have hyB:=low_subball x e he hr hy
        by_cases hA:y∈A r
        · exact Or.inl hA
        · refine Or.inr ⟨hyB.1,?_⟩
          have H:|u y-a|<δ:=by
            by_contra! hn
            exact hA ⟨hyB.1,by rw [if_neg hyB.2];exact hn⟩
          change δ≤|u y-m|
          unfold δ at *
          rw [abs_sub_comm]
          exact (show (b-a)/8 ≤ m-u y by linarith [le_abs_self (u y-a)]).trans (le_abs_self _)
      rw [←hQ,←ENNReal.add_div]
      exact ENNReal.div_le_div_right ((measure_mono H).trans (measure_union_le _ _)) _
  exact (not_le_of_gt hC) (ge_of_tendsto HT H)

def actualJumpSet {d:ℕ} (u:BVSpace d→ℝ):Set (BVSpace d):=
  {x|∃ a b:ℝ,∃ e:BVSpace d,‖e‖=1 ∧ a<b ∧
    Tendsto (fun r:ℝ=>posBallAvg (stepError u a b x e) x r) (𝓝[>] 0) (𝓝 0)}

theorem actualJumpSet_hausdorff_null_of_mass_null {n:ℕ} {u:BVSpace (n+1)→ℝ}
    (hm:Measurable u) (hu:LocallyIntegrable u volume) (G:PolarGradient univ u)
    {S:Set (BVSpace (n+1))} (hS:S⊆actualJumpSet u) (hμ:G.mass S=0):μH[(n:ℝ)] S=0:=by
  apply bad_oscillation_null_on_measure_null hu G hμ
  intro x hx
  obtain ⟨a,b,e,he,hab,hE⟩:=hS hx
  exact actual_jump_oscillation hm hu x e he hab hE

/-- The complete nontrivial step set agrees with the complement of the
strong continuity set up to H^n-null defects. -/
theorem actualJumpSet_eq_continuity_complement_ae {n:ℕ} (hn:1≤n) {u:BVSpace (n+1)→ℝ}
    (hm:Measurable u) (hu:LocallyIntegrable u volume) (hN:∀ y,0≤u y) (G:PolarGradient univ u):
    actualJumpSet u=ᵐ[μH[(n:ℝ)]](strongContinuityLocus u)ᶜ:=by
  filter_upwards [actualBV_nonnegative_local_step_ae hn hm hu hN G] with x hx
  refine propext ⟨?_,?_⟩
  · rintro ⟨a,b,e,he,hab,hE⟩ ⟨p,hP⟩
    have hEq:stepError u p p x e=(fun y=>ENNReal.ofReal |u y-p|):=by funext y;simp [stepError]
    have hE':Tendsto (fun r:ℝ=>posBallAvg (stepError u p p x e) x r) (𝓝[>] 0) (𝓝 0):=by rw [hEq];exact hP
    have hD(δ:ℝ)(hδ:0<δ):Tendsto (fun r:ℝ=>volume {y:BVSpace (n+1)|y∈ball x r ∧ δ≤|u y-p|}/volume (ball x r)) (𝓝[>] 0) (𝓝 0):=by
      have H:=stepTail_tends_zero hm x e p p hδ hE'
      have HH:(fun r:ℝ=>stepTail u x e p p δ r)=(fun r=>{y:BVSpace (n+1)|y∈ball x r ∧ δ≤|u y-p|}):=by funext r;ext y; simp [stepTail]
      simpa only [HH] using H
    have H:=constant_density_identifies_strong_trace hm x e he a b p hE hD
    exact hab.ne (H.1.trans H.2.symm)
  · intro h
    obtain ⟨a,b,e,he,hab,hE⟩:=hx
    refine ⟨a,b,e,he,lt_of_le_of_ne hab ?_,hE⟩
    intro hEq
    subst b
    apply h
    refine ⟨a,?_⟩
    have H:stepError u a a x e=(fun y=>ENNReal.ofReal |u y-a|):=by funext y;simp [stepError]
    rw [H] at hE
    exact hE

end
end R136
