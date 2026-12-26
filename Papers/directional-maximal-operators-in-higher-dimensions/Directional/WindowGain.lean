import Directional.PhysicalWindows
namespace Directional
open MeasureTheory Set Filter Bornology
open scoped ENNReal BigOperators Topology
noncomputable section
set_option maxHeartbeats 1600000

def lateWindow {d n:ℕ} (a:NodeIndex n→ℝ) (ξ:NodeIndex n→Fin d→ℝ) (R C:ℝ):Set (ℝ×(Fin d→ℝ)):=
  physicalWindow a ξ 0 (R+C) (Ioo (1/4) (3/8))

def earlyWindow {d n:ℕ} (a:NodeIndex n→ℝ) (ξ:NodeIndex n→Fin d→ℝ) (R:ℝ):Set (ℝ×(Fin d→ℝ)):=
  physicalWindow a ξ (arcMargin n) R (Ioo 0 (1/16))

lemma actualBox_real_volume {d:ℕ} {R:ℝ} (hR:0<R):
    volume.real (actualBox d R)=(2*R)^d:=by
  rw [measureReal_def,actualBox_volume hR,ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity)]

lemma box_real_pos {d:ℕ} {R:ℝ} (hR:0<R):0<volume.real (actualBox d R):=by
  rw [actualBox_real_volume hR]
  positivity

lemma box_ratio_eventually (d:ℕ) {C:ℝ} (hC:0≤C):
    ∀ᶠ R:ℝ in atTop,volume.real (actualBox d (R+C))≤2*volume.real (actualBox d R):=by
  have hInv:Tendsto (fun R:ℝ=>R⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
  have hCR:Tendsto (fun R:ℝ=>C/R) atTop (𝓝 0):=by
    simpa only [div_eq_mul_inv,mul_zero] using hInv.const_mul C
  have hpow:Tendsto (fun R:ℝ=>(1+C/R)^d) atTop (𝓝 1):=by
    have H:Tendsto (fun R:ℝ=>1+C/R) atTop (𝓝 1):=by simpa using tendsto_const_nhds.add hCR
    simpa using H.pow d
  filter_upwards [hpow.eventually_le_const (by norm_num : (1:ℝ)<2),eventually_gt_atTop (0:ℝ)] with R hRpow hR
  rw [actualBox_real_volume (add_pos_of_pos_of_nonneg hR hC),actualBox_real_volume hR]
  apply (div_le_iff₀ (by positivity :0<(2*R)^d)).mp
  rwa [←div_pow,show (2*(R+C))/(2*R)=1+C/R by field_simp [hR.ne'];ring]

lemma physicalWindow_bounded {d n:ℕ} (a:NodeIndex n→ℝ) (ξ:NodeIndex n→Fin d→ℝ)
    (e R:ℝ) {J:Set ℝ} (hJ:IsBounded J):IsBounded (physicalWindow a ξ e R J):=by
  have hQ:IsBounded (actualBox d R):=isBounded_pi.mpr (Or.inr fun _=>(isCompact_Icc.isBounded.subset Ioo_subset_Icc_self))
  exact (hJ.prod hQ).subset inter_subset_left

/-- Genuine physical open windows with the public logarithmic volume
gain, from actual normalized cube probabilities and dominated
convergence. Direction transport is still a subsequent geometric step. -/
theorem actual_physical_window_gain {d n:ℕ} (hn:2≤n)
    (a:NodeIndex n→ℝ) (ξ:NodeIndex n→Fin d→ℝ) (hξ:Nonresonant ξ)
    {C:ℝ} (hC:0≤C):
    ∃ R:ℝ,0<R ∧ 0<volume.real (lateWindow a ξ R C) ∧
      (Real.log (n+1:ℝ))/128≤volume.real (earlyWindow a ξ R)/volume.real (lateWindow a ξ R C) ∧
      IsOpen (lateWindow a ξ R C) ∧ IsOpen (earlyWindow a ξ R) ∧
      IsBounded (lateWindow a ξ R C) ∧ IsBounded (earlyWindow a ξ R) := by
  have hL:=actual_late_mass n
  have hF:=actual_early_mass hn
  have hn':0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have hFp:0<earlyMass n:=lt_of_lt_of_le (div_pos (Real.log_pos (by linarith)) (by positivity)) hF
  have hEt:Tendsto (fun R=>normalizedWindowMass a ξ 0 R (Ioo (1/4) (3/8))) atTop (𝓝 (lateMass n)):=
    actual_window_mass_tendsto a ξ hξ 0 _ (by rw [Real.volume_Ioo];exact ENNReal.ofReal_ne_top)
  have hshift:Tendsto (fun R:ℝ=>R+C) atTop atTop:=by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b-C)] with R hR using (by linarith : b≤R+C)
  have hEt':Tendsto (fun R=>normalizedWindowMass a ξ 0 (R+C) (Ioo (1/4) (3/8))) atTop (𝓝 (lateMass n)):=
    hEt.comp hshift
  have hFt:Tendsto (fun R=>normalizedWindowMass a ξ (arcMargin n) R (Ioo 0 (1/16)))
      atTop (𝓝 (earlyMass n)):=
    actual_window_mass_tendsto a ξ hξ _ _ (by rw [Real.volume_Ioo];exact ENNReal.ofReal_ne_top)
  have hEl:=hEt'.eventually_const_lt (show lateMass n/2<lateMass n by linarith [hL.1])
  have hEu:=hEt'.eventually_le_const (show lateMass n<2*lateMass n by linarith [hL.1])
  have hFl:=hFt.eventually_const_lt (show earlyMass n/2<earlyMass n by linarith [hFp])
  obtain ⟨R,⟨⟨⟨⟨hR,hREl⟩,hREu⟩,hRFl⟩,hQ⟩⟩:=
    (((((eventually_gt_atTop (0:ℝ)).and hEl).and hEu).and hFl).and (box_ratio_eventually d hC)).exists
  let E:=volume.real (lateWindow a ξ R C)
  let F:=volume.real (earlyWindow a ξ R)
  let Q:=volume.real (actualBox d R)
  let Q':=volume.real (actualBox d (R+C))
  have hQp:0<Q:=box_real_pos hR
  have hQ'p:0<Q':=box_real_pos (add_pos_of_pos_of_nonneg hR hC)
  rw [normalizedWindowMass_volume a ξ 0 (add_pos_of_pos_of_nonneg hR hC)] at hREl hREu
  rw [normalizedWindowMass_volume a ξ (arcMargin n) hR] at hRFl
  change lateMass n/2 < E/Q' at hREl
  change E/Q'≤2*lateMass n at hREu
  change earlyMass n/2<F/Q at hRFl
  have hEp:0<E:=by
    have H:0<E/Q':=lt_trans (div_pos hL.1 (by norm_num : (0:ℝ)<2)) hREl
    exact (div_pos_iff.mp H).elim (fun h=>h.1) (fun h=>False.elim ((not_lt_of_ge hQ'p.le) h.2))
  have hE:E≤4*lateMass n*Q:=by
    have H: E≤2*lateMass n*Q':=(div_le_iff₀ hQ'p).mp hREu
    exact H.trans (by nlinarith [mul_le_mul_of_nonneg_left hQ (show 0≤2*lateMass n by linarith [hL.1])])
  have hFQ:earlyMass n/2*Q≤F:=((lt_div_iff₀ hQp).mp hRFl).le
  have hratio:earlyMass n/(8*lateMass n)≤F/E:=by
    apply (div_le_div_iff₀ (mul_pos (by norm_num) hL.1:0<8*lateMass n) hEp).mpr
    calc earlyMass n*E≤earlyMass n*(4*lateMass n*Q):=mul_le_mul_of_nonneg_left hE hFp.le
         _=(8*lateMass n)*(earlyMass n/2*Q):=by ring
         _≤F*(8*lateMass n):=by rw [mul_comm F];exact mul_le_mul_of_nonneg_left hFQ ((mul_pos (by norm_num) hL.1:0<8*lateMass n).le)
  refine ⟨R,hR,hEp,(actual_survival_mass_gain hn).2.trans hratio,?_,?_,?_,?_⟩
  · exact physicalWindow_open _ _ _ _ isOpen_Ioo
  · exact physicalWindow_open _ _ _ _ isOpen_Ioo
  · exact physicalWindow_bounded _ _ _ _ (isCompact_Icc.isBounded.subset Ioo_subset_Icc_self)
  · exact physicalWindow_bounded _ _ _ _ (isCompact_Icc.isBounded.subset Ioo_subset_Icc_self)
end
end Directional
