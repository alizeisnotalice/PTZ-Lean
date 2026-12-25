import R17.MovingTerm
import R17.KernelExplicit
import R17.WeightedBump

namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {d:ℕ} [Nonempty (Fin d)]

lemma ballDensity_bound_radius_one {r:ℝ} (hr:1≤r)(y:X d):
    ‖ballDensity d r y‖≤(volume (ball (0:X d) 1)).toReal⁻¹ := by
  have H := (ballDensity_bound d r y).2
  refine H.trans ?_
  have hv : volume (ball (0:X d) 1)≤volume (ball (0:X d) r) :=
    measure_mono (ball_subset_ball hr)
  exact inv_anti₀ (unitVolume_real_pos d) (ENNReal.toReal_mono measure_ball_lt_top.ne hv)

theorem actualMovingTerm_nonneg {f:X d→ℝ} (hf:∀z,0≤f z)
    (c w b y:X d) (r ε t:ℝ):
    0≤actualMovingTerm f c w b r ε t y := by
  unfold actualMovingTerm sweptKernel
  apply integral_nonneg
  intro l
  unfold centerKernel
  exact integral_nonneg (fun z=>mul_nonneg (hf z) (ballDensity_bound d r _).1)

/-- A single genuine spatial term has bounded size and a square-root
Hölder modulus with explicit, uniformly controllable constants. -/
theorem actualMovingTerm_uniform {f:X d→ℝ} {K:ℝ≥0}
    (hf:LipschitzWith K f) (hS:HasCompactSupport f)
    (R:ℝ) (hR:tsupport f⊆closedBall 0 R)
    (c w b:X d) {r ε t:ℝ} (hr:1≤r) (he:0<ε) (ht:0≤t) (ht1:t≤1)
    (hfn:∀z,0≤f z) {M:ℝ} (hM:0≤M) (hMass:(∫z,f z ∂volume)≤M) :
    let B:ℝ:=(volume (ball (0:X d) 1)).toReal⁻¹
    (∀y:X d,0≤actualMovingTerm f c w b r ε t y ∧
      actualMovingTerm f c w b r ε t y≤B*M) ∧
    (∀y y':X d,|actualMovingTerm f c w b r ε t y-actualMovingTerm f c w b r ε t y'|≤
      B*translationConstant f K R*(1+ε⁻¹)*Real.sqrt (dist y y')) := by
  let B:ℝ:=(volume (ball (0:X d) 1)).toReal⁻¹
  let κ:X d→ℝ:=fun s=>ballDensity d r (s-c)
  have hB:0≤B:=inv_nonneg.mpr ENNReal.toReal_nonneg
  have hκ:Measurable κ:=(ballDensity_measurable d r).comp (by fun_prop : Measurable (fun s:X d=>s-c))
  have hk:∀s,‖κ s‖≤B:=fun s=>ballDensity_bound_radius_one hr (s-c)
  have hi:Integrable f volume:=hf.continuous.integrable_of_hasCompactSupport hS
  have hnorm : (∫z,‖f z‖ ∂volume)≤M:=by
    simpa only [Real.norm_of_nonneg,hfn] using hMass
  change (∀y:X d,0≤actualMovingTerm f c w b r ε t y ∧
      actualMovingTerm f c w b r ε t y≤B*M) ∧ _
  constructor
  · intro y
    refine ⟨actualMovingTerm_nonneg hfn c w b y r ε t,?_⟩
    unfold actualMovingTerm sweptKernel
    have hI:=sweptKernel_integrable hi hf.continuous.measurable hκ hB hk ε (-w-ε • b) y t
    have hm := setIntegral_mono_on hI (integrableOn_const (C:=B*M) measure_Ioc_lt_top.ne)
      measurableSet_Ioc (fun l _ => (le_abs_self _).trans (
        (centerKernel_abs_le hi hκ hB hk (ε*l) _).trans (mul_le_mul_of_nonneg_left hnorm hB)))
    rw [setIntegral_const,Measure.real_def,Real.volume_Ioc,ENNReal.toReal_ofReal (by linarith:0≤t-0),
      sub_zero,smul_eq_mul] at hm
    exact hm.trans (mul_le_of_le_one_left (mul_nonneg hB hM) ht1)
  · intro y y'
    have H:=sweptKernel_half_holder_explicit hf hS hκ hB hk he R hR
      (-w-ε • b) y' (y-y') ht ht1
    rw [show y'+(y-y')=y by abel,←dist_eq_norm] at H
    exact H

/-- The literal swept term lives in the bounded neighborhood of the
initial center. This is the support gate needed to use the local density
decompositions rather than a global signed input. -/
theorem actualMovingTerm_support {f:X d→ℝ}
    (c w b:X d) {ρ r t ε:ℝ} (hρ:0≤ρ) (hr:0≤r) (ht:0≤t) (he:0≤ε)
    (hS:Function.support f⊆closedBall (0:X d) ρ):
    Function.support (actualMovingTerm f c w b r ε t) ⊆
      closedBall c (r+t*(‖w‖+ε*(‖b‖+ρ))) := by
  intro y hy
  by_contra hy'
  have hfar : r+t*(‖w‖+ε*(‖b‖+ρ))<‖y-c‖ := by
    apply lt_of_not_ge
    intro H
    exact hy' (by simpa [mem_closedBall,dist_eq_norm] using H)
  have hz : (actualMovingTerm f c w b r ε t y)=0 := by
    unfold actualMovingTerm sweptKernel
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro l hl
    unfold centerKernel
    apply integral_eq_zero_of_ae
    apply Eventually.of_forall
    intro z
    by_cases h:f z=0
    · simp [h]
    · have hnorm:‖z‖≤ρ:=by simpa using hS h
      have hl0:0≤l:=hl.1.le
      have hv:‖velocity w b ε z‖≤‖w‖+ε*(‖b‖+ρ) := by
        unfold velocity
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul,Real.norm_of_nonneg he]
        have H:‖b-z‖≤‖b‖+ρ:=(norm_sub_le _ _).trans (add_le_add_left hnorm _)
        linarith [mul_le_mul_of_nonneg_left H he]
      have hEq:y+l • (-w-ε • b)+(ε*l) • z-c=y-(c+l • velocity w b ε z):=by
        unfold velocity
        simp only [smul_sub,smul_neg,smul_add,smul_smul]
        rw [mul_comm ε l]
        abel
      have hnot : (y+l • (-w-ε • b)+(ε*l) • z-c)∉ball (0:X d) r:=by
        rw [hEq,mem_ball,dist_zero_right]
        intro hh
        have htri : ‖y-c‖≤‖y-(c+l • velocity w b ε z)‖+‖l • velocity w b ε z‖ := by
          have H:=norm_add_le (y-(c+l • velocity w b ε z)) (l • velocity w b ε z)
          rw [show y-(c+l • velocity w b ε z)+l • velocity w b ε z=y-c by abel] at H
          exact H
        rw [norm_smul,Real.norm_of_nonneg hl0] at htri
        have hb1 := mul_le_mul_of_nonneg_left hv hl0
        have hb2 := mul_le_mul_of_nonneg_right hl.2
          (add_nonneg (norm_nonneg w) (mul_nonneg he (add_nonneg (norm_nonneg b) hρ)))
        linarith
      change f z*ballDensity d r (y+l • (-w-ε • b)+(ε*l) • z-c)=0
      rw [ballDensity,indicator_of_notMem hnot,mul_zero]
  exact hy hz

end
end R17
