import R245.ActualNestedEndpoint
namespace R245
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

/-- Eq. (3) for every bounded continuous integrable input, including Schwartz data, at zero and positive apertures. -/
theorem heatComparison_bounded {d:ℕ} (p lam:ℝ) (hp:1<p) (hla:0≤lam)
    (hcrit:lam/(1+lam)≤p-1) {f:HeatSpace d→ℂ} (hf:Continuous f) (hI:Integrable f volume)
    (M0:ℝ) (hM0:∀ y,‖f y‖≤M0):
    heatComparison p lam f:=by
  intro t ht x
  let g:=fun y=>‖f y‖
  have hg:Continuous g:=hf.norm
  let M:=max 0 M0
  have hM:0≤M:=le_max_left _ _
  have hgb (y:HeatSpace d):0≤g y∧g y≤M:=⟨norm_nonneg _,(hM0 y).trans (le_max_right _ _)⟩
  have hF:heatFEn lam t f x=heatPos (lam*t) (heatGEn t f) x:=
    (heatPos_GEn_real _ t (mul_nonneg hla ht.le) ht hI hf.measurable x).symm
  rw [hF]
  by_cases h0:lam=0
  · subst lam
    simp only [zero_mul,heatPos_zero,add_zero,one_mul]
    rw [heatGEn_eq]
    have hj:=heatPos_jensen t p ht.le hp hf.measurable.enorm x
    have h:=ENNReal.rpow_le_rpow ((ENNReal.rpow_le_rpow (heatP_enorm_le t (f:=f) x) (by linarith:0≤p)).trans hj)
      (by positivity:0≤2/p)
    rw [←ENNReal.rpow_mul,show p*(2/p)=2 by field_simp] at h
    exact h
  have hlap:=lt_of_le_of_ne hla (Ne.symm h0)
  have hgB (y:HeatSpace d):|g y|≤M:=by rw [abs_of_nonneg (hgb y).1];exact (hgb y).2
  have hgr (y:HeatSpace d):0≤heatR t g y∧heatR t g y≤M:=
    heatR_preserves_bounds _ ht.le hg.measurable le_rfl hM hgb y
  have hmono (y:HeatSpace d):heatGEn t f y≤ENNReal.ofReal ((heatR t g y)^2):=by
    rw [heatGEn_eq,ENNReal.ofReal_pow (hgr y).1,←ENNReal.rpow_two,heatR_to_heatPos t ht.le hg.measurable
      (fun y=>(hgb y).1) M hM hgB y]
    simp_rw [show ∀ z,ENNReal.ofReal (g z)=‖f z‖ₑ from fun z=>ofReal_norm_eq_enorm (f z)]
    exact ENNReal.rpow_le_rpow (heatP_enorm_le t (f:=f) y) (by norm_num)
  calc
    _≤heatPos (lam*t) (fun y=>ENNReal.ofReal ((heatR t g y)^2)) x:=heatPos_mono _ hmono _
    _=ENNReal.ofReal (heatR (lam*t) (fun y=>(heatR t g y)^2) x):=by
      symm
      exact heatR_to_heatPos _ (mul_nonneg hla ht.le) ((heatR_point_measurable t hg.measurable).pow_const 2)
        (fun _=>sq_nonneg _) (M^2) (sq_nonneg _) (fun y=>by rw [abs_of_nonneg (sq_nonneg _)];exact pow_le_pow_left₀ (hgr y).1 (hgr y).2 _) x
    _≤ENNReal.ofReal ((heatR ((1+lam)*t) (fun y=>(g y)^p) x)^(2/p)):=
      ENNReal.ofReal_le_ofReal (heatR_hypercontractive p lam t hp hlap ht hcrit hg M hM hgb x)
    _=_:=by
      have hN:0≤heatR ((1+lam)*t) (fun y=>(g y)^p) x:=heatR_nonneg _ _ (fun y=>Real.rpow_nonneg (hgb y).1 p) x
      rw [←ENNReal.ofReal_rpow_of_nonneg hN (by positivity:0≤2/p)]
      rw [heatR_to_heatPos ((1+lam)*t) (by positivity) (g:=fun y=>(g y)^p) (hg.measurable.pow_const p) (fun y=>Real.rpow_nonneg (hgb y).1 p)
        (M^p) (Real.rpow_nonneg hM _) (fun y=>by rw [abs_of_nonneg (Real.rpow_nonneg (hgb y).1 _)];exact Real.rpow_le_rpow (hgb y).1 (hgb y).2 (by linarith)) x]
      have he (y:HeatSpace d):ENNReal.ofReal ((g y)^p)=‖f y‖ₑ^p:=by
        rw [←ENNReal.ofReal_rpow_of_nonneg (hgb y).1 (by linarith:0≤p)]
        rw [show ENNReal.ofReal (g y)=‖f y‖ₑ from ofReal_norm_eq_enorm (f y)]
      simp_rw [he]

theorem heatComparison_compact {d:ℕ} (p lam:ℝ) (hp:1<p) (hla:0≤lam)
    (hcrit:lam/(1+lam)≤p-1) {f:HeatSpace d→ℂ} (hf:Continuous f) (hfc:HasCompactSupport f):
    heatComparison p lam f:=by
  obtain ⟨M,hM⟩:=hfc.exists_bound_of_continuous hf
  exact heatComparison_bounded p lam hp hla hcrit hf (hf.integrable_of_hasCompactSupport hfc) M hM

#print axioms heatComparison_bounded
#print axioms heatComparison_compact
end
end R245
