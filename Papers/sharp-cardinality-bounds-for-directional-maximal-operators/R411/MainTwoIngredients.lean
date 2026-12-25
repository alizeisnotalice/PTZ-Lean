import R411.ScalarCZWeak
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2900000

lemma scalarTail_diff_bound {f g : ℝ→ℂ} (hf : Integrable f) (hg : Integrable g)
    (hfm : Measurable f) (hgm : Measurable g) {r : ℝ} (hr : 0<r) (x : ℝ) :
    ‖scalarTail r f x-scalarTail r g x‖≤r⁻¹*(∫ y,‖f y-g y‖) := by
  rw [← scalarTail_sub hf hg hfm hgm hr,scalarTail,← integral_const_mul]
  apply norm_integral_le_of_norm_le ((hf.sub hg).norm.const_mul _)
  filter_upwards with y
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (sharpTail_norm_le_inv r hr _) (norm_nonneg _)

/-- Genuine scalar weak-(1,1) sharp Hilbert maximal theorem, with all
positive real truncation radii and all measurable integrable complex
inputs. Compact continuous inputs are treated by the explicit finite
dyadic first-hit decomposition, true signed cancellation, and the
at-most-four cut intervals. Passage to arbitrary L¹ uses fixed-radius
uniform approximation and actual level-set liminf. -/
theorem scalarHilbertWeakOne_proved : ScalarHilbertWeakOne := by
  refine ⟨20000,by norm_num,?_⟩
  intro f hf hfi lam hlam
  let M := ∫ x,‖f x‖
  have hM : 0≤M := integral_nonneg (fun x=>norm_nonneg (f x))
  have HE (j : ℕ) : ∃ g : ℝ→ℂ, HasCompactSupport g ∧ (∫ x,‖f x-g x‖)≤abelDelta j ∧ Continuous g ∧ Integrable g :=
    hfi.exists_hasCompactSupport_integral_sub_le (abelDelta_pos j)
  choose G hcs hdiff hcont hint using HE
  have hGmass (j : ℕ) : (∫ x,‖G j x‖)≤M+abelDelta j := by
    have H : (∫ x,‖G j x‖)≤∫ x,‖f x‖+‖f x-G j x‖ := by
      apply integral_mono (hint j).norm (hfi.norm.add (hfi.sub (hint j)).norm)
      intro x
      have H' := norm_sub_le (f x) (f x-G j x)
      simpa only [sub_sub_cancel] using H'
    rw [integral_add hfi.norm (show Integrable (fun x=>‖f x-G j x‖) volume from (hfi.sub (hint j)).norm)] at H
    exact H.trans (add_le_add_left (hdiff j) M)
  have hconv (r : {r : ℝ//0<r}) (x : ℝ) :
    Tendsto (fun j=>scalarTail r.val (G j) x) atTop (nhds (scalarTail r.val f x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have H (j : ℕ) : ‖scalarTail r.val (G j) x-scalarTail r.val f x‖≤r.val⁻¹*abelDelta j := by
      rw [norm_sub_rev]
      exact (scalarTail_diff_bound hfi (hint j) hf (hcont j).measurable r.property x).trans
        (mul_le_mul_of_nonneg_left (hdiff j) (inv_nonneg.mpr r.property.le))
    exact squeeze_zero (fun _=>norm_nonneg _) H (by simpa using abelDelta_tendsto.const_mul r.val⁻¹)
  let E (j : ℕ) := {x : ℝ | ENNReal.ofReal (lam/2)<scalarHilbertStar (G j) x}
  have hsub : {x | ENNReal.ofReal lam<scalarHilbertStar f x}⊆⋃ k : ℕ,⋂ j : {j : ℕ//k≤j},E j.val := by
    intro x hx
    change ENNReal.ofReal lam<scalarHilbertStar f x at hx
    rw [scalarTail_star_eq] at hx
    obtain ⟨r,hr⟩ := lt_iSup_iff.mp hx
    have ht : ENNReal.ofReal (lam/2)<‖scalarTail r.val f x‖ₑ :=
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0<lam)).mpr (by linarith)).trans hr
    have H := (continuous_enorm.continuousAt.tendsto.comp (hconv r x)).eventually (Ioi_mem_nhds ht)
    obtain ⟨k,hk⟩ := eventually_atTop.mp H
    refine mem_iUnion.mpr ⟨k,mem_iInter.mpr (fun j=>?_ )⟩
    exact lt_of_lt_of_le (hk j.val j.property) (by rw [scalarTail_star_eq]; exact le_iSup (fun t : {r : ℝ//0<r}=>‖scalarTail t.val (G j.val) x‖ₑ) r)
  have hbound (j : ℕ) : volume (E j)≤ENNReal.ofReal (20000*(M+abelDelta j)/lam) := by
    have H := scalarHilbertStar_weak_compact (hcont j) (hcs j) (lam/2) (by positivity)
    apply (ENNReal.mul_le_mul_left (ENNReal.ofReal_pos.mpr (show 0<lam/2 by positivity)).ne' ENNReal.ofReal_ne_top).mp
    refine H.trans ((mul_le_mul_left' (ENNReal.ofReal_le_ofReal (hGmass j)) _).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤10000),← ENNReal.ofReal_mul (by positivity : 0≤lam/2)]
    congr 1
    field_simp [hlam.ne']
    ring
  let F (k : ℕ) := ⋂ j : {j : ℕ//k≤j},E j.val
  have hF (k : ℕ) : volume (F k)≤ENNReal.ofReal (20000*M/lam) := by
    have H : ∀ᶠ j : ℕ in atTop,volume (F k)≤ENNReal.ofReal (20000*(M+abelDelta j)/lam) := by
      filter_upwards [eventually_ge_atTop k] with j hj
      exact (measure_mono (iInter_subset (fun j : {j : ℕ//k≤j}=>E j.val) ⟨j,hj⟩)).trans (hbound j)
    have Hlim : Tendsto (fun j=>20000*(M+abelDelta j)/lam) atTop (nhds (20000*M/lam)) := by
      convert ((tendsto_const_nhds.add abelDelta_tendsto).const_mul (20000:ℝ)).div_const lam using 1
      simp
    exact le_of_tendsto_of_tendsto tendsto_const_nhds (ENNReal.continuous_ofReal.continuousAt.tendsto.comp Hlim) H
  have hmono : Monotone F := by
    intro k l hkl x hx
    exact mem_iInter.mpr (fun j=>mem_iInter.mp hx ⟨j.val,hkl.trans j.property⟩)
  have H := (measure_mono hsub).trans (show volume (⋃ k,F k)≤ENNReal.ofReal (20000*M/lam) by rw [hmono.measure_iUnion]; exact iSup_le hF)
  refine (mul_le_mul_left' H _).trans_eq ?_
  rw [← ENNReal.ofReal_mul hlam.le]
  rw [← ofReal_integral_norm_eq_lintegral_enorm hfi,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤20000)]
  congr 1
  field_simp [hlam.ne'] <;> rfl

/-- Exact whole three main conclusions now reduced to ONLY the genuine
Chan geometry and Honzik maximal multiplier theorem, both named external
inputs rather than model assumptions. -/
theorem paper_R411_main_from_two_ingredients
    (hGeom : ∀ d : ℕ,2≤d→ActualSmoothGeometricDensity d)
    (hHonzik : ∀ d : ℕ,2≤d→ActualHonzikLocalBound (d+1)) :
    PaperR411MainTheorems :=
  paper_R411_main_from_three_ingredients hGeom scalarHilbertWeakOne_proved hHonzik

end
end R411
