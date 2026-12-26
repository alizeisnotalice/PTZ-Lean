import R324.ActualL2SourceNorm
namespace R324
open MeasureTheory Set Filter Finset Complex Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2500000
variable {n:ℕ}
lemma power_bound_of_all_positive_budgets {p:ℝ}(hp:0<p){B E C:ℝ≥0∞}(hE:E≠⊤)(hC:C≠⊤)
    (h:∀L:ℝ,0<L→E≤ENNReal.ofReal (L^p)→B≤C*ENNReal.ofReal (L^p)):B≤C*E:=by
  let J:ℕ→ℝ:=fun m=>(E.toReal+1/((m:ℝ)+1))^(1/p)
  have hJ:∀m,0<J m:=fun m=>Real.rpow_pos_of_pos (by positivity) _
  have hEq:∀m,J m^p=E.toReal+1/((m:ℝ)+1):=by
    intro m
    unfold J
    rw [←Real.rpow_mul (by positivity),show 1/p*p=1 by field_simp [hp.ne'],Real.rpow_one]
  have hI:∀m,E≤ENNReal.ofReal (J m^p):=by
    intro m
    rw [hEq,←ENNReal.ofReal_toReal hE,ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (show 0≤1/((m:ℝ)+1) by positivity))
  have hT:Tendsto (fun m=>C*ENNReal.ofReal (J m^p)) atTop (𝓝 (C*E)):=by
    simp_rw [hEq]
    have ht:Tendsto (fun m:ℕ=>E.toReal+1/((m:ℝ)+1)) atTop (𝓝 E.toReal):=by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add E.toReal
    have hh:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
    rw [ENNReal.ofReal_toReal hE] at hh
    exact ENNReal.Tendsto.const_mul hh (Or.inr hC)
  exact ge_of_tendsto hT (Eventually.of_forall fun m=>h (J m) (hJ m) (hI m))
lemma power_bound_of_all_angular_scales {p:ℝ}(hp:0<p){Ω:Vec (n+2)→ℂ}(hΩ:(angularAdmissibleScale Ω).Nonempty)
    {B C:ℝ≥0∞}(hC:C≠⊤)(h:∀A∈angularAdmissibleScale Ω,B≤C*ENNReal.ofReal (A^p)):
    B≤C*ENNReal.ofReal ((angularLuxemburgNorm Ω)^p):=by
  let t:=angularLuxemburgNorm Ω
  have ht:0≤t:=angularLuxemburgNorm_nonneg hΩ
  have hAll:∀m:ℕ,B≤C*ENNReal.ofReal ((t+1/((m:ℝ)+1))^p):=by
    intro m
    obtain ⟨A,hA,hL⟩:=exists_lt_of_csInf_lt hΩ (show sInf (angularAdmissibleScale Ω)<t+1/((m:ℝ)+1) by
      change t<t+1/((m:ℝ)+1)
      exact lt_add_of_pos_right _ (by positivity))
    exact (h A hA).trans (mul_le_mul_left' (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hA.1.le hL.le hp.le)) _)
  have hT:Tendsto (fun m:ℕ=>t+1/((m:ℝ)+1)) atTop (𝓝 t):=by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add t
  exact ge_of_tendsto (ENNReal.Tendsto.const_mul
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((Real.continuous_rpow_const hp.le).continuousAt.tendsto.comp hT)) (Or.inr hC))
    (Eventually.of_forall hAll)
end
end R324
