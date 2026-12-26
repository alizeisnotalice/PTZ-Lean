import R256.ActualGaussianLower

namespace R256.Actual
open Set MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal BigOperators ProbabilityTheory

theorem g_terminal_law (N : ℕ) (v : ℝ≥0) :
    (gMeasure N v).map (gPartial N N) = gaussianReal 0 ((N:ℝ≥0)*v) := by
  have h := g_sum_law N v Finset.univ
  have heq : gPartial N N = fun x : GSpace N => ∑ i : Fin N, x i := by
    funext x
    simp [gPartial,Fin.is_lt]
  rw [heq]
  simpa using h

theorem gaussian_terminal_eLpNorm (N : ℕ) (p : ℝ≥0∞) :
    eLpNorm (gPartial N N) p (gMeasure N 1) =
      ENNReal.ofReal (Real.sqrt (N:ℝ)) * eLpNorm id p (gaussianReal 0 1) := by
  have hm : Measurable (gPartial N N) := by
    unfold gPartial
    apply Finset.measurable_sum
    intro i hi
    simpa [Fin.is_lt] using measurable_pi_apply (X:=fun _ : Fin N => ℝ) i
  have h := eLpNorm_map_measure (g:=id) (p:=p) (μ:=gMeasure N 1)
    stronglyMeasurable_id.aestronglyMeasurable hm.aemeasurable
  rw [g_terminal_law,mul_one] at h
  have hx : (gaussianReal 0 1).map (fun x => Real.sqrt (N:ℝ) * x) = gaussianReal 0 (N:ℝ≥0) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · apply NNReal.eq
      push_cast
      rw [Real.sq_sqrt (by positivity),mul_one]
  have ht := eLpNorm_map_measure (g:=id) (p:=p) (μ:=gaussianReal 0 1)
    stronglyMeasurable_id.aestronglyMeasurable
    (show Measurable (fun x : ℝ => Real.sqrt (N:ℝ)*x) by fun_prop).aemeasurable
  rw [hx] at ht
  have hf : id ∘ (fun x : ℝ => Real.sqrt (N:ℝ)*x) = Real.sqrt (N:ℝ) • id := rfl
  rw [hf,eLpNorm_const_smul] at ht
  rw [show id ∘ gPartial N N = gPartial N N from rfl] at h
  rw [← h,ht]
  simp [Real.enorm_eq_ofReal_abs,abs_of_nonneg (Real.sqrt_nonneg _)]

theorem actual_gaussian_lower_growth (r : ℝ) (hr : 2 < r)
    (hnear : Real.exp 16+201 ≤ 1/(r-2)) :
    let J := Nat.floor (1/(r-2))
    let N := 2^J
    (1/2:ℝ≥0∞) ≤ gMeasure N 1 {x |
      ENNReal.ofReal (Real.sqrt (N:ℝ) * growthA r /16) ≤ variationR r
        (fun t => ((gMeasure N 1)[gPartial N N | gFiltration N t]) x)} := by
  dsimp only
  let J := Nat.floor (1/(r-2))
  let N : ℕ := 2^J
  let μ := gMeasure N 1
  have heps : 0 < r-2 := by linarith
  have h200 : (200:ℝ)≤1/(r-2) := by linarith [Real.exp_pos 16]
  have hJ : 200 ≤ J := Nat.le_floor (by exact_mod_cast h200)
  have hJle : (J:ℝ) ≤ 1/(r-2) := Nat.floor_le (by positivity)
  have hJhigh : 1/(r-2) < (J:ℝ)+1 := Nat.lt_floor_add_one _
  have hlog : 16 ≤ Real.log ((J:ℝ)+1) := by
    rw [← Real.log_exp (16:ℝ)]
    exact Real.log_le_log (Real.exp_pos _) (by linarith)
  have hbudget : (J:ℝ)*(r-2) ≤ 1 := (le_div_iff₀ heps).mp hJle
  have hprob := gaussian_mesh_growth_prob J r hr.le hJ hlog hbudget
  have hA : growthA r ≤ 2 * Real.sqrt (Real.log ((J:ℝ)+1)) := by
    have hJr : (200:ℝ) ≤ J := by exact_mod_cast hJ
    have harg : 2+1/(r-2) ≤ ((J:ℝ)+1)^2 := by nlinarith
    have hlog' := Real.log_le_log (show (0:ℝ)<2+1/(r-2) by positivity) harg
    rw [Real.log_pow] at hlog'
    unfold growthA
    have hs := Real.sq_sqrt (show 0 ≤ Real.log ((J:ℝ)+1) by linarith)
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    nlinarith
  have hthresh : ENNReal.ofReal (Real.sqrt (N:ℝ)*growthA r/16) ≤
       ENNReal.ofReal (meshThreshold J * Real.sqrt ((2:ℝ)^J)/2) := by
    apply ENNReal.ofReal_le_ofReal
    unfold meshThreshold N
    push_cast
    nlinarith [Real.sqrt_nonneg ((2:ℝ)^J)]
  have hh : (1/2:ℝ≥0∞) ≤ μ {x | ENNReal.ofReal (Real.sqrt (N:ℝ)*growthA r/16) ≤
         variationR r (fun t=>gPartial N t x)} :=
    hprob.trans (measure_mono (fun x hx => hthresh.trans hx))
  have hae := ae_variation_congr (μ := μ) r
    (fun t => μ[gPartial N N|gFiltration N t]) (gPartial N) (g_partial_condExp N 1)
  have heq : {x | ENNReal.ofReal (Real.sqrt (N:ℝ)*growthA r/16) ≤
      variationR r (fun t=> μ[gPartial N N|gFiltration N t] x)} =ᵐ[μ]
      {x | ENNReal.ofReal (Real.sqrt (N:ℝ)*growthA r/16) ≤ variationR r (fun t=>gPartial N t x)} := by
    filter_upwards [hae] with x hx
    change (ENNReal.ofReal (Real.sqrt (N:ℝ)*growthA r/16) ≤ variationR r (fun t=> μ[gPartial N N|gFiltration N t] x)) = _
    rw [hx]
    rfl
  rw [← measure_congr heq] at hh
  exact hh

end R256.Actual
