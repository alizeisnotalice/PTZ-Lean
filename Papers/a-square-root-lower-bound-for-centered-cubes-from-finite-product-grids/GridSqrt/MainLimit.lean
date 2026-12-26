import GridSqrt.StirlingActual
import GridSqrt.LastLevelLower
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! A true nonnegative step-integral/Fatou replacement for the final
uniform Riemann sum in the public proof. Each finite interval has its
actual Lebesgue measure 1/n; the pointwise limits use actual joint
sampling probabilities. Draft, not yet compiled. -/
noncomputable section
open scoped Classical
namespace GridSqrt
open MeasureTheory Real Set Filter Finset
open scoped ENNReal BigOperators Topology

def scaleCell (n j : ℕ) : Set ℝ :=
  Ico ((j:ℝ)/(n:ℝ)) (((j:ℝ)+1)/(n:ℝ))

def stepSum (m n : ℕ) (p : ℝ) : ℝ≥0∞ :=
  ∑ j∈range (lastScale n m+1),(scaleCell n j).indicator
    (fun _=>ENNReal.ofReal (√(n:ℝ))*jointLaw n m j (actualLateEvent (m:=m) j)) p

theorem stepSum_measurable (m n : ℕ) : Measurable (stepSum m n) := by
  unfold stepSum
  apply Finset.measurable_sum
  intro j _
  exact measurable_const.indicator measurableSet_Ico

theorem stepSum_integral_le {m n : ℕ} (hm : 4≤m) (hn : 0<n) :
    ∫⁻ p,stepSum m n p ∂volume ≤ scaledGrid m n := by
  let F (j : ℕ) : ℝ→ℝ≥0∞ := (scaleCell n j).indicator
    (fun _=>ENNReal.ofReal (√(n:ℝ))*jointLaw n m j (actualLateEvent (m:=m) j))
  have hF (j : ℕ) : Measurable (F j) :=
    measurable_const.indicator measurableSet_Ico
  change (∫⁻ p,∑ j∈range (lastScale n m+1),F j p ∂volume)≤_
  rw [lintegral_finsetSum' _ (fun j _=>(hF j).aemeasurable)]
  unfold F scaledGrid
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  have hsq : 0<√(n:ℝ) := Real.sqrt_pos.mpr hnr
  have hvol (j : ℕ) : volume (scaleCell n j)=ENNReal.ofReal (1/(n:ℝ)) := by
    unfold scaleCell
    rw [Real.volume_Ico]
    congr 1
    ring
  have hi (j : ℕ) : (∫⁻ p,(scaleCell n j).indicator
      (fun _=>ENNReal.ofReal (√(n:ℝ))*jointLaw n m j (actualLateEvent (m:=m) j)) p ∂volume)=
      jointLaw n m j (actualLateEvent (m:=m) j)/ENNReal.ofReal (√(n:ℝ)) := by
    rw [lintegral_indicator (show MeasurableSet (scaleCell n j) from measurableSet_Ico),lintegral_const,
      Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,hvol]
    have he : √(n:ℝ)*(1/(n:ℝ))=(√(n:ℝ))⁻¹ := by
      field_simp [hnr.ne',hsq.ne']
      nlinarith [Real.sq_sqrt hnr.le]
    rw [mul_assoc,show jointLaw n m j (actualLateEvent (m:=m) j)*ENNReal.ofReal (1/(n:ℝ))=
      ENNReal.ofReal (1/(n:ℝ))*jointLaw n m j (actualLateEvent (m:=m) j) by ac_rfl,
      ←mul_assoc,←ENNReal.ofReal_mul hsq.le,he,ENNReal.ofReal_inv_of_pos hsq,div_eq_mul_inv]
    ring
  simp_rw [hi,div_eq_mul_inv]
  rw [←Finset.sum_mul]
  exact mul_le_mul_left (gridBest_ge_jointLate_sum hn hm) _

/-- floor(n p) labels the exact scale cell containing the fixed point p. -/
theorem scaleIndex_mem_cell {n : ℕ} (hn : 0<n) {p : ℝ} (hp : 0≤p) :
    p∈scaleCell n (scaleIndex p n) := by
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  unfold scaleCell
  refine ⟨(div_le_iff₀ hnr).mpr ?_,(lt_div_iff₀ hnr).mpr ?_⟩
  · exact Nat.floor_le (mul_nonneg hp hnr.le)
  · exact Nat.lt_floor_add_one (p*(n:ℝ))

def lowerDensity (p : ℝ) : ℝ :=
  ((1-ell*p)/2)*(√(2*π*p*(1-p)))⁻¹

theorem lowerDensity_eq {p : ℝ} (hp : 0<p) (hp1 : p<1) :
    lowerDensity p=(1/(2*√(2*π)))*integrand p := by
  unfold lowerDensity integrand
  have ht : 0<p*(1-p) := mul_pos hp (sub_pos.mpr hp1)
  have hc : 0<2*π := by positivity [Real.pi_pos]
  rw [show 2*π*p*(1-p)=(2*π)*(p*(1-p)) by ring,Real.sqrt_mul hc.le]
  field_simp [(Real.sqrt_pos.mpr hc).ne',(Real.sqrt_pos.mpr ht).ne']

theorem enn_liminf_mono {u v : ℕ→ℝ≥0∞} (h : ∀ᶠ n in atTop,u n≤v n) :
    Filter.liminf u atTop≤Filter.liminf v atTop := by
  exact liminf_le_liminf h

/-- Actual pointwise liminf dominated from below by the published
density. Localized compact endpoints are chosen for each p, avoiding
any assertion of uniform Riemann integration. -/
theorem stepSum_pointwise_lower {m : ℕ} (hm : 4≤m)
    {p : ℝ} (hp : p∈Ioo 0 (P m)) :
    ENNReal.ofReal (lowerDensity p)≤Filter.liminf (fun n=>stepSum m n p) atTop := by
  have hp1 := hp.2.trans (P_lt_one hm)
  let α := p/2
  let β := (p+P m)/2
  have hα : 0<α := by unfold α; linarith [hp.1]
  have hβ : β<P m := by unfold β; linarith [hp.2]
  have hαp : α<p := by unfold α; linarith [hp.1]
  have hpβ : p<β := by unfold β; linarith [hp.2]
  let j (n : ℕ) := scaleIndex p n
  have hpT : Tendsto (fun n=>pAt n (j n)) atTop (𝓝 p) :=
    scaleIndex_ratio_tendsto hp.1.le
  have hI : ∀ᶠ n in atTop,pAt n (j n)∈Icc α β := by
    filter_upwards [(tendsto_order.1 hpT).1 _ hαp,
      (tendsto_order.1 hpT).2 _ hpβ] with n hl hu
    exact ⟨hl.le,hu.le⟩
  have hγ : Tendsto (fun n=>shortGamma n (j n) (halfWindow n)) atTop (𝓝 (gamma0 p)) := by
    unfold shortGamma gamma0
    have h₁ := ((tendsto_const_nhds (x:=(1:ℝ))).add (hpT.const_mul ell)).div_const (2:ℝ)
    simpa using h₁.add (halfWindow_ratio_tendsto.const_mul (2:ℝ))
  have hsafety : Tendsto (fun n=>1-shortGamma n (j n) (halfWindow n)-tailBound m n)
      atTop (𝓝 ((1-ell*p)/2)) := by
    have h := ((tendsto_const_nhds (x:=(1:ℝ))).sub hγ).sub (tailBound_tendsto hm)
    convert h using 1
    unfold gamma0
    ring
  have hbin := binWeight_local_limit hp.1 hp1
  let lower (n : ℕ) := ENNReal.ofReal
    ((1-shortGamma n (j n) (halfWindow n)-tailBound m n)*
      (√(n:ℝ)*binWeight n (pAt n (j n)) (j n)))
  have hlim : Tendsto lower atTop (𝓝 (ENNReal.ofReal (lowerDensity p))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hsafety.mul hbin)
  rw [←hlim.liminf_eq]
  apply enn_liminf_mono
  filter_upwards [hI,uniform_ballot_parameters hm hβ] with n hi hpar
  obtain ⟨hn,hH,hjH,hG,haux⟩ := hpar (j n) hi.2
  have hj : j n∈range (lastScale n m+1) := Finset.mem_range.mpr (by omega)
  have hlow := jointLate_lower hn hm hjH (hα.trans_le hi.1) hH hG haux
  letI : IsProbabilityMeasure (jointLaw n m (j n)) := jointLaw_probability hm
  have hmultiply := mul_le_mul_of_nonneg_left hlow (Real.sqrt_nonneg (n:ℝ))
  have he : lower n≤ENNReal.ofReal (√(n:ℝ))*jointLaw n m (j n) (actualLateEvent (m:=m) (j n)) := by
    unfold lower
    rw [←ENNReal.ofReal_toReal (measure_ne_top (jointLaw n m (j n)) _),
      ←ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = √(n:ℝ)*((1-shortGamma n (j n) (halfWindow n)-tailBound m n)*
          binWeight n (pAt n (j n)) (j n)) := by ring
      _ ≤ _ := hmultiply
  refine he.trans ?_
  unfold stepSum
  have hc := scaleIndex_mem_cell hn hp.1.le
  exact (show _≤∑ k∈range (lastScale n m+1),
      (scaleCell n k).indicator (fun _=>ENNReal.ofReal (√(n:ℝ))*
        jointLaw n m k (actualLateEvent (m:=m) k)) p from
    by
      let F (k : ℕ) : ℝ≥0∞ := (scaleCell n k).indicator
        (fun _=>ENNReal.ofReal (√(n:ℝ))*jointLaw n m k (actualLateEvent (m:=m) k)) p
      have h : F (j n)≤∑ k∈range (lastScale n m+1),F k :=
        Finset.single_le_sum (fun k _=> (show 0≤F k from zero_le)) hj
      have hc' : p∈scaleCell n (j n) := hc
      have hFj : F (j n)=ENNReal.ofReal (√(n:ℝ))*jointLaw n m (j n)
          (actualLateEvent (m:=m) (j n)) := by
        unfold F
        exact Set.indicator_of_mem hc' _
      rw [hFj] at h
      exact h)

/-- Exact target integral is the original L(P_m), not a new
normalization. -/
theorem lowerDensity_integral {q : ℝ} (hq : 0<q) (hq1 : q<1) :
    (∫⁻ p in Ioo 0 q,ENNReal.ofReal (lowerDensity p) ∂volume)=ENNReal.ofReal (L q) := by
  let μ := volume.restrict (Ioo 0 q)
  have hI : ∀ᵐ p ∂μ,p∈Ioo 0 q := ae_restrict_mem measurableSet_Ioo
  have he : lowerDensity =ᵐ[μ] fun p=>(1/(2*√(2*π)))*integrand p :=
    hI.mono (fun p hp=>lowerDensity_eq hp.1 (hp.2.trans hq1))
  have hint : Integrable integrand μ := by
    have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hq.le).mp (integrand_integrable hq.le hq1)
    exact hi.mono_set Ioo_subset_Ioc_self
  have hpos : 0≤ᵐ[μ] (fun p=>(1/(2*√(2*π)))*integrand p) := by
    filter_upwards [hI] with p hp
    have hp1 := hp.2.trans hq1
    have hnum : 0≤1-ell*p := by
      have h := mul_le_of_le_one_left hp.1.le ell_lt_one.le
      linarith
    unfold integrand
    positivity [hnum]
  have he' : (fun p=>ENNReal.ofReal (lowerDensity p)) =ᵐ[μ]
      (fun p=>ENNReal.ofReal ((1/(2*√(2*π)))*integrand p)) :=
    he.mono (fun p hp=>congrArg ENNReal.ofReal hp)
  rw [lintegral_congr_ae he',
    ←ofReal_integral_eq_lintegral_ofReal (hint.const_mul _) hpos,
    integral_const_mul,←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hq.le]
  rfl

/-- Public Theorem 1.2, actual finite grids for every fixed m≥4. -/
theorem actual_grid_liminf {m : ℕ} (hm : 4≤m) :
    ENNReal.ofReal (L (P m))≤Filter.liminf (scaledGrid m) atTop := by
  rw [←lowerDensity_integral (P_pos hm) (P_lt_one hm)]
  let μ := volume.restrict (Ioo 0 (P m))
  refine (lintegral_mono_ae ?_).trans ((lintegral_liminf_le
    (μ:=μ) (u:=atTop) (f:=stepSum m) (fun n=>stepSum_measurable m n)).trans ?_)
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with p hp
    exact stepSum_pointwise_lower hm hp
  · apply enn_liminf_mono
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans (stepSum_integral_le hm hn)

theorem paper_theorem_1_2 : GridClaim :=
  ⟨fun m hm=>actual_grid_liminf hm,L_P4_gt⟩


theorem P_tendsto : Tendsto P atTop (𝓝 limitP) := by
  have hi : Tendsto (fun m : ℕ=>(m:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have ha : Tendsto a atTop (𝓝 1) := by
    change Tendsto (fun m : ℕ=>1-1/(m:ℝ)) atTop (𝓝 1)
    simpa [one_div] using (tendsto_const_nhds (x:=(1:ℝ))).sub hi
  change Tendsto (fun m=>2*a m-1/ell) atTop (𝓝 (2-1/ell))
  simpa using (ha.const_mul (2:ℝ)).sub (tendsto_const_nhds (x:=1/ell))

def LFormula (q : ℝ) : ℝ :=
  ((1-ell/2)*arcsin (√q)+(ell/2)*√(q*(1-q)))/√(2*π)

theorem LFormula_continuous : Continuous LFormula := by
  unfold LFormula
  fun_prop

theorem L_P_tendsto : Tendsto (fun m=>L (P m)) atTop (𝓝 (L limitP)) := by
  have hT := LFormula_continuous.continuousAt.tendsto.comp P_tendsto
  have hEq : LFormula limitP=L limitP :=
    (L_closed limitP_pos.le limitP_lt_one).symm
  rw [hEq] at hT
  apply hT.congr'
  filter_upwards [eventually_ge_atTop (4:ℕ)] with m hm
  exact (L_closed (P_pos hm).le (P_lt_one hm)).symm

/-- Public Theorem 1.1, true weak (1,1) optimal constant for all
integrable functions and arbitrary positive side lengths. -/
theorem paper_theorem_1_1 : MainClaim := by
  unfold MainClaim
  refine ⟨?_,L_limitP_gt⟩
  have hlim : Tendsto (fun m=>ENNReal.ofReal (L (P m))) atTop
      (𝓝 (ENNReal.ofReal (L limitP))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp L_P_tendsto
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop (4:ℕ)] with m hm
  refine (actual_grid_liminf hm).trans ?_
  apply enn_liminf_mono
  exact Eventually.of_forall fun n=>
    (ENNReal.div_le_div_right (best_ge_grid (by omega : 0<m)) _)

end GridSqrt
