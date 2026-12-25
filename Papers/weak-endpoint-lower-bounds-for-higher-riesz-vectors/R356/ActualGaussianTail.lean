import R356.ActualRandomHarmonic
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Finset Metric ProbabilityTheory
open scoped Topology ENNReal InnerProductSpace RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2100000

lemma gaussian_projection_positive_tail {n:ℕ} (hn:0<n) {v:Space n} (hv:‖v‖=1)
    {s:ℝ} (hs:0<s):
    (gaussCoeff n).real {g:Space n|s<⟪v,g⟫_ℝ}≤Real.exp (-(s^2)/2):=by
  letI:=gaussCoeff_probability n
  let f:=fun g:Space n=>Real.exp (-s^2)*Real.exp (s*⟪v,g⟫_ℝ)
  have hMap:=gaussCoeff_unit_projection hn v hv
  have hC : Continuous (fun x:ℝ=>Real.exp (s*x)):=Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hI0:Integrable (fun g:Space n=>Real.exp (s*⟪v,g⟫_ℝ)) (gaussCoeff n):=
    (hMap.integrable_comp (hC.aestronglyMeasurable)).mpr
      (by unfold sphereNormal;exact integrable_exp_mul_gaussianReal s)
  have hI:Integrable f (gaussCoeff n):=hI0.const_mul _
  have hN:∀ g,0≤f g:=fun _=>by unfold f;positivity
  have hB:∀ g∈{g:Space n|s<⟪v,g⟫_ℝ},1≤f g:=by
    intro g hg
    unfold f
    rw [←Real.exp_add,←Real.exp_zero,Real.exp_le_exp]
    have h:s<⟪v,g⟫_ℝ:=hg
    nlinarith [mul_pos hs (sub_pos.mpr h)]
  have H:=hI.measure_le_integral (Eventually.of_forall hN) hB
  have hE:(∫ g,f g ∂gaussCoeff n)=Real.exp (-(s^2)/2):=by
    unfold f
    rw [integral_const_mul,gaussian_projection_mgf hn hv,←Real.exp_add]
    congr 1;ring
  rw [hE] at H
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top H).trans_eq (ENNReal.toReal_ofReal (Real.exp_pos _).le)

theorem gaussian_projection_abs_tail {n:ℕ} (hn:0<n) {v:Space n} (hv:‖v‖=1)
    {s:ℝ} (hs:0<s):
    (gaussCoeff n).real {g:Space n|s < |⟪v,g⟫_ℝ|}≤2*Real.exp (-(s^2)/2):=by
  letI:=gaussCoeff_probability n
  have hE:{g:Space n|s < |⟪v,g⟫_ℝ|}={g|s<⟪v,g⟫_ℝ} ∪ {g|s<⟪-v,g⟫_ℝ}:=by
    ext g
    simp only [mem_setOf_eq,mem_union,inner_neg_left]
    by_cases h0:0≤⟪v,g⟫_ℝ
    · rw [abs_of_nonneg h0]
      constructor
      · exact Or.inl
      · intro h;rcases h with h|h <;> linarith
    · rw [abs_of_neg (lt_of_not_ge h0)]
      constructor
      · exact Or.inr
      · intro h;rcases h with h|h <;> linarith
  rw [hE]
  have hP:=gaussian_projection_positive_tail hn hv hs
  have hN:=gaussian_projection_positive_tail hn (v:=-v) (by simp [hv]) hs
  exact (measureReal_union_le _ _).trans (by linarith)

end
end R356.Actual
