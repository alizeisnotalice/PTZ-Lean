import R17.AverageDerivative

namespace R17
open MeasureTheory Metric Set Real Filter
open scoped ENNReal NNReal Topology Classical Interval
noncomputable section
set_option maxHeartbeats 1500000
variable {d:ℕ} [Nonempty (Fin d)]

/-- A literal center in the admissible closed ball gives an available
average, using the rescaled center parameter. -/
theorem band_ge_center {g:X d→ℝ} (hg:Continuous g) {J:Set ℝ}
    (hJ:IsCompact J) (α:ℝ) (x c:X d) {r:ℝ} (hr:0<r) (hrJ:r∈J)
    (h:‖x-c‖≤r*α) :
    unitAvg g c r≤signedBand J α g x := by
  let b:=r⁻¹ • (x-c)
  have hb:‖b‖≤α:=by
    dsimp [b]
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact (inv_mul_le_iff₀ hr).mpr h
  have Hp : (r,b)∈bandParam J α := ⟨hrJ,by simpa [mem_closedBall,dist_zero_right] using hb⟩
  have he : x-r • b=c := by simp [b,smul_smul,hr.ne']
  have H:=band_ge_value g hg hJ α x Hp
  simpa [bandValue,he] using H

/-- Genuine center trajectory for the source's smoothing velocities. -/
def velocity (w b : X d) (ε:ℝ) (z:X d) : X d:=w+ε • (b-z)

/-- Pointwise difference of ACTUAL band values controls the moving-center
difference, then the literal derivative integral. This proves the
path geometry/FTC part of §3 for every admissible averaging velocity. -/
theorem band_move_one_velocity {g:X d→ℝ} (hg:ContDiff ℝ 1 g)
    (hS:HasCompactSupport g) {J:Set ℝ} (hJ:IsCompact J) {α r t ε:ℝ}
    (hr:0<r) (hrJ:r∈J) (ht:0≤t) (he:0≤ε) (hle:t*ε≤r)
    {x b w z:X d} (hb:‖b‖≤α) (hz:‖z‖≤α)
    (hm:signedBand J α g x=unitAvg g (x-r • b) r) :
    (intervalIntegral (fun l : ℝ=>unitAvgDerivative g
        ((x-r • b)+l • velocity w b ε z) r (velocity w b ε z)) 0 t volume) ≤
      signedBand J α g (x+t • w)-signedBand J α g x := by
  rw [←unitAvg_move_FTC hg hS]
  apply sub_le_sub _ (le_of_eq hm)
  apply band_ge_center hg.continuous hJ α _ _ hr hrJ
  have H:=translated_center_admissible hr he ht hle hb hz (w:=w)
  have hh : x+t • w-(x-r • b+t • velocity w b ε z)=
      r • b+t • w-t • (w+ε • (b-z)) := by unfold velocity; abel
  rw [hh]
  exact H

/-- Probability average over a true nonempty compact interior center ball.
This law is a genuine restricted normalized Lebesgue measure. -/
def centerLaw (d:ℕ) (ρ:ℝ):Measure (X d) :=
  (volume (closedBall (0:X d) ρ))⁻¹ • volume.restrict (closedBall 0 ρ)

theorem centerLaw_probability (d:ℕ) {ρ:ℝ} (hρ:0<ρ) :
    IsProbabilityMeasure (centerLaw d ρ) := by
  constructor
  unfold centerLaw
  rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
  have hp : volume (closedBall (0:X d) ρ)≠0 :=
    ((measure_ball_pos (volume:Measure (X d)) 0 hρ).trans_le
      (measure_mono ball_subset_closedBall)).ne'
  exact ENNReal.inv_mul_cancel hp measure_closedBall_lt_top.ne

theorem centerLaw_ae_mem (d:ℕ) (ρ:ℝ) :
    ∀ᵐ z ∂centerLaw d ρ, z∈closedBall (0:X d) ρ := by
  unfold centerLaw
  have h : ∀ᵐ z ∂(volume : Measure (X d)).restrict (closedBall 0 ρ), z∈closedBall 0 ρ :=
    ae_restrict_mem measurableSet_closedBall
  exact Measure.ae_smul_measure h _

/-- Actual shifted average inequality integrated over a probability law
of admissible interior points. This is a theorem for the continuum
center band itself, no assumed maximal gradient inequality. -/
theorem band_move_probability {g:X d→ℝ} (hg:ContDiff ℝ 1 g)
    (hS:HasCompactSupport g) {J:Set ℝ} (hJ:IsCompact J) {α r t ε:ℝ}
    (hr:0<r) (hrJ:r∈J) (ht:0≤t) (he:0≤ε) (hle:t*ε≤r)
    {x b w:X d} (hb:‖b‖≤α)
    (hm:signedBand J α g x=unitAvg g (x-r • b) r)
    (ν:Measure (X d)) [IsProbabilityMeasure ν]
    (hz:∀ᵐ z ∂ν,‖z‖≤α) :
    (∫ z, intervalIntegral (fun l : ℝ=>unitAvgDerivative g
        ((x-r • b)+l • velocity w b ε z) r (velocity w b ε z)) 0 t volume ∂ν) ≤
      signedBand J α g (x+t • w)-signedBand J α g x := by
  have H : (fun z:X d=>intervalIntegral (fun l : ℝ=>unitAvgDerivative g
      ((x-r • b)+l • velocity w b ε z) r (velocity w b ε z)) 0 t volume) =
    fun z=>unitAvg g ((x-r • b)+t • velocity w b ε z) r-unitAvg g (x-r • b) r := by
    funext z
    exact (unitAvg_move_FTC hg hS (x-r • b) (velocity w b ε z) r t).symm
  rw [H]
  -- actual boundedness of g supplies integrability for any probability law
  obtain ⟨B,hB⟩:=hS.exists_bound_of_continuous hg.continuous
  have hB0 : 0≤B := (norm_nonneg (g 0)).trans (hB 0)
  have hAvg : ∀ c:X d, |unitAvg g c r|≤B := by
    intro c
    unfold unitAvg R136.ballAvg
    rw [abs_div,abs_of_nonneg ENNReal.toReal_nonneg]
    apply (div_le_iff₀ (unitVolume_real_pos d)).mpr
    rw [←Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hM : (∫ u in ball (0:X d) 1,‖g (c+r • u)‖ ∂volume)≤
        ∫ _u in ball (0:X d) 1,B ∂volume := by
      apply setIntegral_mono_on
      · exact (((hg.continuous.comp (continuous_const.add
          (continuous_const.smul continuous_id))).norm).continuousOn.integrableOn_compact
            (isCompact_closedBall (0:X d) 1)).mono_set ball_subset_closedBall
      · exact integrableOn_const measure_ball_lt_top.ne
      · exact measurableSet_ball
      · exact fun u _=>hB _
    simpa [setIntegral_const,smul_eq_mul,Measure.real_def,mul_comm] using hM
  have hC : Continuous (fun z:X d=>unitAvg g ((x-r • b)+t • velocity w b ε z) r-
      unitAvg g (x-r • b) r) := by
    apply Continuous.sub _ continuous_const
    exact (continuous_unitAvg g hg.continuous).comp
      (show Continuous (fun z:X d=>((x-r • b)+t • velocity w b ε z,r)) by unfold velocity;fun_prop)
  have hI : Integrable (fun z:X d=>unitAvg g ((x-r • b)+t • velocity w b ε z) r-
      unitAvg g (x-r • b) r) ν := by
    apply (integrable_const (2*B)).mono' hC.aestronglyMeasurable
    apply Eventually.of_forall
    intro z
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (by linarith [hAvg ((x-r • b)+t • velocity w b ε z),hAvg (x-r • b)])
  have hmon : ∀ᵐ z ∂ν,unitAvg g ((x-r • b)+t • velocity w b ε z) r-
        unitAvg g (x-r • b) r ≤ signedBand J α g (x+t • w)-signedBand J α g x := by
    filter_upwards [hz] with z hz'
    rw [unitAvg_move_FTC hg hS]
    exact band_move_one_velocity hg hS hJ hr hrJ ht he hle hb hz' hm
  simpa [integral_const, measureReal_univ_eq_one] using integral_mono_ae hI (integrable_const _) hmon

end
end R17
