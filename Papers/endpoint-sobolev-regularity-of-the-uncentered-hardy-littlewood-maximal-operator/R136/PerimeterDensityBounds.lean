import R136.PerimeterDiniGrowth
import R136.PerimeterSupport
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2000000

def perimeterGrowthC (d:ℕ):ℝ:=5*perimeterIsoperimetricC d*annularCutoffC
lemma perimeterGrowthC_pos {d:ℕ} (hd:2≤d):0<perimeterGrowthC d:=
  mul_pos (mul_pos (by norm_num) (perimeterIsoperimetricC_pos hd)) annularCutoffC_pos

def perimeterLowerPhaseC (d:ℕ):ℝ:=(1/(4*(d:ℝ)*perimeterGrowthC d))^d
lemma perimeterLowerPhaseC_pos {d:ℕ} (hd:2≤d):0<perimeterLowerPhaseC d:=by
  unfold perimeterLowerPhaseC
  exact pow_pos (div_pos zero_lt_one (mul_pos (mul_pos (by norm_num) (by exact_mod_cast (show 0<d by omega))) (perimeterGrowthC_pos hd))) _

def perimeterUpperMassC (d:ℕ):ℝ:=
  2*annularCutoffC*(d:ℝ)*(2:ℝ)^(d-1)*(unitVolume d).toReal
lemma perimeterUpperMassC_pos {d:ℕ} (hd:2≤d):0<perimeterUpperMassC d:=by
  have hV:0<(unitVolume d).toReal:=ENNReal.toReal_pos (unitVolume_pos d).ne' (unitVolume_ne_top d)
  have hD:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  unfold perimeterUpperMassC
  exact mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) annularCutoffC_pos) hD) (pow_pos (by norm_num) _)) hV

lemma perimeterVolume_increment_bound {d:ℕ} [Nonempty (Fin d)]
    {E:Set (BVSpace d)} (hE:MeasurableSet E) (x:BVSpace d) {r h:ℝ}
    (hr:0<r) (hh:0<h) (hhr:h≤r):
    perimeterVolume E x (r+h)-perimeterVolume E x r≤
      (unitVolume d).toReal*h*(d:ℝ)*(2*r)^(d-1):=by
  have hA:perimeterVolume E x (r+h)-perimeterVolume E x r≤
      perimeterVolume univ x (r+h)-perimeterVolume univ x r:=by
    rw [←perimeterVolume_shell_measure hE x hr hh,←perimeterVolume_shell_measure MeasurableSet.univ x hr hh]
    exact ENNReal.toReal_mono ((measure_mono (fun _ h=>h.2.1)).trans_lt measure_closedBall_lt_top).ne
      (measure_mono (inter_subset_inter_left _ (subset_univ _)))
  refine hA.trans ?_
  unfold perimeterVolume
  simp only [univ_inter]
  rw [volume_ball_scale x (by positivity:r+h>0),volume_ball_scale x hr,ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity)]
  have hPow: (r+h)^d-r^d≤h*(d:ℝ)*(2*r)^(d-1):=by
    have H:=abs_pow_sub_pow_le (a:=r+h) (b:=r) (n:=d)
    rw [add_sub_cancel_left,abs_of_pos hh,abs_of_pos hr,abs_of_pos (add_pos hr hh),
      max_eq_left (by linarith:r≤r+h)] at H
    refine (le_abs_self _).trans (H.trans ?_)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity:r+h≥0) (by linarith) _) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right hPow (ENNReal.toReal_nonneg (a:=unitVolume d))]

/-- True finite-perimeter density estimates at a point with all-small-ball
polar orientation. All radius quantifiers are retained, not subsequential
or conditional on density estimates. -/
theorem perimeter_density_of_reduced_orientation {d:ℕ} (hd:2≤d)
    {E:Set (BVSpace d)} (hE:MeasurableSet E) (G:PolarGradient univ (setIndicator E))
    (x e:BVSpace d) (he:‖e‖=1) {ρ:ℝ} (hρ:0<ρ)
    (hMass:∀ r : ℝ, 0 < r → 0 < G.mass (closedBall x r))
    (hOri:∀ r : ℝ, 0 < r → r < ρ →(∫ y in closedBall x r,‖G.polar y-e‖ ∂G.mass)≤
      (G.mass (closedBall x r)).toReal/4):
    ∀ r : ℝ, 0 < r → r < ρ →
      perimeterLowerPhaseC d*r^d ≤ perimeterVolume E x r ∧
      perimeterLowerPhaseC d*r^d ≤ perimeterVolume Eᶜ x r ∧
      (G.mass (closedBall x r)).toReal ≤ perimeterUpperMassC d*r^(d-1):=by
  letI:Nonempty (Fin d):=⟨⟨0,by omega⟩⟩
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have hOpen (r:ℝ) (hr:0<r):0<G.mass (ball x r):=
    (hMass (r/2) (by positivity)).trans_le (measure_mono (closedBall_subset_ball (by linarith)))
  have hGrowth (t:ℝ) (ht:0<t) (htR:t<ρ):
      ∃ ε:ℝ,0<ε ∧ ∀ h : ℝ, 0 < h → h < ε →
        (perimeterVolume E x t)^(((d:ℝ)-1)/d) ≤ perimeterGrowthC d*
          (perimeterVolume E x (t+h)-perimeterVolume E x t)/h:=by
    obtain ⟨δ,hδ,hδD⟩:=closedBall_mass_right_double G.mass x (hMass t ht)
    refine ⟨min δ (ρ-t),lt_min hδ (sub_pos.mpr htR),?_⟩
    intro h hh hε
    have hDouble:=hδD h hh (hε.trans_le (min_le_left _ _))
    have hO:=hOri (t+h) (by positivity) (by linarith [hε.trans_le (min_le_right δ (ρ-t))])
    have hFlux:=annular_polar_flux_lower hE G x e he ht hh hO hDouble
    have hDR:=ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)) hDouble
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofNat] at hDR
    have hIso:=perimeter_isoperimetric_with_shell hd hE G x ht hh
    rw [bvSobolevExponent_inv hd] at hIso
    unfold perimeterGrowthC
    have H: (G.mass (closedBall x (t+h))).toReal+
      annularCutoffC/h*(perimeterVolume E x (t+h)-perimeterVolume E x t)≤
        5*(annularCutoffC/h*(perimeterVolume E x (t+h)-perimeterVolume E x t)):=by linarith
    refine hIso.trans ((mul_le_mul_of_nonneg_left H (perimeterIsoperimetricC_pos hd).le).trans_eq ?_)
    ring
  have hOne (r:ℝ) (hr:0<r) (hrR:r<ρ):perimeterLowerPhaseC d*r^d ≤ perimeterVolume E x r:=by
    have hA: (r/2:ℝ)≤r:=by linarith
    have hCont:ContinuousOn (perimeterVolume E x) (Icc (r/2) r):=
      (perimeterVolume_radius_continuousOn hE x).mono (fun t ht=>by exact (show 0<r/2 by positivity).trans_le ht.1)
    have H:=perimeter_dini_barrier hd (perimeterGrowthC_pos hd) (perimeterVolume E x) hA hCont
      (fun t ht=>perimeter_support_both_phases hE G x (show 0<t from (show 0<r/2 by positivity).trans_le ht.1)
        (hOpen t ((show 0<r/2 by positivity).trans_le ht.1)))
      (fun t ht=>hGrowth t ((show 0<r/2 by positivity).trans_le ht.1) (ht.2.trans hrR))
    convert H using 1
    unfold perimeterLowerPhaseC
    rw [←mul_pow]
    congr 1
    ring
  intro r hr hrR
  refine ⟨hOne r hr hrR,?_,?_⟩
  · let Gc:=complementPerimeterPolar hE G
    have hGrowthC (t:ℝ) (ht:0<t) (htR:t<ρ):
        ∃ ε:ℝ,0<ε ∧ ∀ h : ℝ, 0 < h → h < ε →
          (perimeterVolume Eᶜ x t)^(((d:ℝ)-1)/d) ≤ perimeterGrowthC d*
            (perimeterVolume Eᶜ x (t+h)-perimeterVolume Eᶜ x t)/h:=by
      obtain ⟨δ,hδ,hδD⟩:=closedBall_mass_right_double G.mass x (hMass t ht)
      refine ⟨min δ (ρ-t),lt_min hδ (sub_pos.mpr htR),?_⟩
      intro h hh hε
      have hDouble:=hδD h hh (hε.trans_le (min_le_left _ _))
      have hO:=hOri (t+h) (by positivity) (by linarith [hε.trans_le (min_le_right δ (ρ-t))])
      have hO':(∫ y in closedBall x (t+h),‖Gc.polar y-(-e)‖ ∂Gc.mass)≤
          (Gc.mass (closedBall x (t+h))).toReal/4:=by
        change (∫ y in closedBall x (t+h),‖-G.polar y-(-e)‖ ∂G.mass)≤_
        have heq:(fun y:BVSpace d=>‖-G.polar y-(-e)‖)=(fun y=>‖G.polar y-e‖):=by
          funext y
          rw [show -G.polar y-(-e)=-(G.polar y-e) by abel,norm_neg]
        rw [heq]
        exact hO
      have hFlux:=annular_polar_flux_lower hE.compl Gc x (-e) (by simpa using he) ht hh hO' hDouble
      have hDR:=ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)) hDouble
      rw [ENNReal.toReal_mul,ENNReal.toReal_ofNat] at hDR
      have hIso:=perimeter_isoperimetric_with_shell hd hE.compl Gc x ht hh
      rw [bvSobolevExponent_inv hd] at hIso
      unfold perimeterGrowthC
      have H: (Gc.mass (closedBall x (t+h))).toReal+
        annularCutoffC/h*(perimeterVolume Eᶜ x (t+h)-perimeterVolume Eᶜ x t)≤
          5*(annularCutoffC/h*(perimeterVolume Eᶜ x (t+h)-perimeterVolume Eᶜ x t)):=by
        change (G.mass (closedBall x (t+h))).toReal+_≤_
        change (G.mass (closedBall x t)).toReal/2≤_ at hFlux
        linarith
      refine hIso.trans ((mul_le_mul_of_nonneg_left H (perimeterIsoperimetricC_pos hd).le).trans_eq ?_)
      ring
    have hA: (r/2:ℝ)≤r:=by linarith
    have hCont:ContinuousOn (perimeterVolume Eᶜ x) (Icc (r/2) r):=
      (perimeterVolume_radius_continuousOn hE.compl x).mono (fun t ht=>by exact (show 0<r/2 by positivity).trans_le ht.1)
    have H:=perimeter_dini_barrier hd (perimeterGrowthC_pos hd) (perimeterVolume Eᶜ x) hA hCont
      (fun t ht=>perimeter_support_complement_positive hE G x (show 0<t from (show 0<r/2 by positivity).trans_le ht.1)
        (hOpen t ((show 0<r/2 by positivity).trans_le ht.1)))
      (fun t ht=>hGrowthC t ((show 0<r/2 by positivity).trans_le ht.1) (ht.2.trans hrR))
    convert H using 1
    unfold perimeterLowerPhaseC
    rw [←mul_pow]
    congr 1
    ring
  · obtain ⟨δ,hδ,hδD⟩:=closedBall_mass_right_double G.mass x (hMass r hr)
    let h:=min δ (min (ρ-r) r)/2
    have hh:0<h:=div_pos (lt_min hδ (lt_min (sub_pos.mpr hrR) hr)) (by norm_num)
    have hδh:h<δ:=by unfold h;linarith [min_le_left δ (min (ρ-r) r)]
    have hρh:r+h<ρ:=by unfold h;linarith [min_le_right δ (min (ρ-r) r),min_le_left (ρ-r) r]
    have hhr:h≤r:=by unfold h;linarith [min_le_right δ (min (ρ-r) r),min_le_right (ρ-r) r]
    have H:=annular_polar_flux_lower hE G x e he hr hh (hOri (r+h) (by positivity) hρh) (hδD h hh hδh)
    have HV:=perimeterVolume_increment_bound hE x hr hh hhr
    have HH:=H.trans (mul_le_mul_of_nonneg_left HV (div_nonneg annularCutoffC_pos.le hh.le))
    have heq:annularCutoffC/h*((unitVolume d).toReal*h*(d:ℝ)*(2*r)^(d-1))=
      perimeterUpperMassC d*r^(d-1)/2:=by
      unfold perimeterUpperMassC
      rw [mul_pow]
      field_simp [hh.ne']
      ring
    rw [heq] at HH
    linarith

/-- Uniform positive volume fractions on both phases and finite upper
perimeter density at actual perimeter-almost every point, at all
sufficiently small radii. This is the substantive density component of
the finite-perimeter structure theorem. -/
theorem perimeter_density_ae {d:ℕ} (hd:2≤d) {E:Set (BVSpace d)}
    (hE:MeasurableSet E) (G:PolarGradient univ (setIndicator E)):
    ∀ᵐ x ∂G.mass,∃ ρ:ℝ,0<ρ ∧ ∀ r : ℝ, 0 < r → r < ρ →
      perimeterLowerPhaseC d*r^d ≤ perimeterVolume E x r ∧
      perimeterLowerPhaseC d*r^d ≤ perimeterVolume Eᶜ x r ∧
      (G.mass (closedBall x r)).toReal ≤ perimeterUpperMassC d*r^(d-1):=by
  letI:Nonempty (Fin d):=⟨⟨0,by omega⟩⟩
  filter_upwards [polar_reduced_orientation_ae G] with x hx
  obtain ⟨he,hMass,ρ,hρ,hOri⟩:=hx
  exact ⟨ρ,hρ,perimeter_density_of_reduced_orientation hd hE G x (G.polar x) he hρ hMass hOri⟩

end
end R136
