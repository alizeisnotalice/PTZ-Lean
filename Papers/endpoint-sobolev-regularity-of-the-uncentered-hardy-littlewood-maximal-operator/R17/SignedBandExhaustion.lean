import R17.ActualBandLimitGeometry
namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {d:ℕ} [Nonempty (Fin d)]

/-- Every genuine signed ball average is dominated in absolute value
by the actual nonnegative maximal function of the absolute datum. -/
theorem signed_bandValue_abs_le_posMax {g:X d→ℝ}(hg:Integrable g volume)
    {I:Set ℝ}(hI:∀r∈I,0<r){α:ℝ}(x:X d)
    {z:ℝ×X d}(hz:z∈bandParam I α)
    (hM:R136.posMax α (fun y=>ENNReal.ofReal |g y|) x≠⊤):
    |bandValue g x z| ≤ maxReal α (fun y=>|g y|) x:=by
  have hr:=hI z.1 hz.1
  have hn:‖z.2‖≤α:=by simpa [mem_closedBall,dist_zero_right] using hz.2
  have hxy:dist (x-z.1 • z.2) x≤α*z.1:=by
    rw [dist_eq_norm,show x-z.1 • z.2-x=-(z.1 • z.2) by abel,norm_neg,norm_smul,
      Real.norm_of_nonneg hr.le,mul_comm]
    exact mul_le_mul_of_nonneg_right hn hr.le
  have H:=R136.posAvg_le_max (g:=fun y=>ENNReal.ofReal |g y|) hr hxy
  have H':ENNReal.ofReal (R136.ballAvg (fun y=>|g y|) (x-z.1 • z.2) z.1)≤
      R136.posMax α (fun y=>ENNReal.ofReal |g y|) x:=by
    rw [actual_ballAvg_ofReal hg.abs (fun _=>abs_nonneg _) _ hr]
    exact H
  have h1:R136.ballAvg (fun y=>|g y|) (x-z.1 • z.2) z.1≤ maxReal α (fun y=>|g y|) x:=by
    have HH:=ENNReal.toReal_mono hM H'
    unfold R136.ballAvg at HH
    rw [ENNReal.toReal_ofReal (div_nonneg (integral_nonneg (fun _=>abs_nonneg _)) ENNReal.toReal_nonneg)] at HH
    exact HH
  refine (le_trans ?_ h1)
  unfold bandValue
  rw [unitAvg_eq_ballAvg _ _ hr]
  unfold R136.ballAvg
  rw [abs_div,abs_of_nonneg ENNReal.toReal_nonneg]
  apply div_le_div_of_nonneg_right _ ENNReal.toReal_nonneg
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=volume.restrict (ball (x-z.1 • z.2) z.1)) g

/-- True signed all-radius restricted supremum is bounded on every
point where the absolute maximal value is finite; no sign assumption. -/
theorem signedBand_abs_le_max {g:X d→ℝ}(hg:Integrable g volume)
    {I:Set ℝ}(hI:∀r∈I,0<r)(hIn:I.Nonempty){α:ℝ}(hα:0≤α)(x:X d)
    (hM:R136.posMax α (fun y=>ENNReal.ofReal |g y|) x≠⊤):
    |signedBand I α g x| ≤ maxReal α (fun y=>|g y|) x:=by
  let U:=maxReal α (fun y=>|g y|) x
  let S:=bandValue g x '' bandParam I α
  have hS:S.Nonempty:=(bandParam_nonempty (d:=d) hIn hα).image _
  have hA:∀y∈S,|y|≤U:=by
    rintro _ ⟨z,hz,rfl⟩
    exact signed_bandValue_abs_le_posMax hg hI x hz hM
  have hB:BddAbove S:=⟨U,fun y hy=>(abs_le.mp (hA y hy)).2⟩
  apply abs_le.mpr
  refine ⟨?_,csSup_le hS (fun y hy=>(abs_le.mp (hA y hy)).2)⟩
  obtain ⟨z,hz⟩:=hS
  exact (abs_le.mp (hA z hz)).1.trans (le_csSup hB hz)

/-- Signed finite band exhaustion on a genuine nested union of positive
radii. Real supremum is taken only where it is bounded, with the a.e.
finite absolute maximal function providing that bound. -/
theorem signedBand_exhaustion_tendsto {g:X d→ℝ}(hg:Integrable g volume)
    {I:Set ℝ}(hI:∀r∈I,0<r)(J:ℕ→Set ℝ)(hJn:∀n,(J n).Nonempty)
    (hJm:Monotone J)(hJI:∀n,J n⊆I)(hCover:I⊆⋃n,J n)
    {α:ℝ}(hα:0≤α)(x:X d)(hM:R136.posMax α (fun y=>ENNReal.ofReal |g y|) x≠⊤):
    Tendsto (fun n=>signedBand (J n) α g x) atTop (𝓝 (signedBand I α g x)):=by
  let U:=maxReal α (fun y=>|g y|) x
  let V:=fun n=>signedBand (J n) α g x
  have hB(T:Set ℝ)(hT:T⊆I):BddAbove (bandValue g x '' bandParam T α):=by
    refine ⟨U,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact (abs_le.mp (signed_bandValue_abs_le_posMax hg hI x (⟨hT hz.1,hz.2⟩:z∈bandParam I α) hM)).2
  have HMono:Monotone V:=by
    intro n m hnm
    unfold V signedBand
    apply csSup_le ((bandParam_nonempty (d:=d) (hJn n) hα).image _)
    rintro _ ⟨z,hz,rfl⟩
    exact le_csSup (hB (J m) (hJI m)) ⟨z,⟨hJm hnm hz.1,hz.2⟩,rfl⟩
  have hUpper(n:ℕ):V n≤signedBand I α g x:=by
    unfold V signedBand
    apply csSup_le ((bandParam_nonempty (d:=d) (hJn n) hα).image _)
    rintro _ ⟨z,hz,rfl⟩
    exact le_csSup (hB I (subset_refl _)) ⟨z,⟨hJI n hz.1,hz.2⟩,rfl⟩
  have hVB:BddAbove (range V):=⟨signedBand I α g x,by rintro _ ⟨n,rfl⟩;exact hUpper n⟩
  have hEq:(⨆n:ℕ,V n)=signedBand I α g x:=by
    apply le_antisymm (ciSup_le hUpper)
    unfold signedBand
    have hIN:I.Nonempty:=(hJn 0).mono (hJI 0)
    apply csSup_le ((bandParam_nonempty (d:=d) hIN hα).image _)
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨n,hn⟩:=mem_iUnion.mp (hCover hz.1)
    exact (le_csSup (hB (J n) (hJI n)) ⟨z,⟨hn,hz.2⟩,rfl⟩).trans (le_ciSup hVB n)
  rw [←hEq]
  exact tendsto_atTop_ciSup HMono hVB

end
end R17
