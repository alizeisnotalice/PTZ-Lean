import Gilbert.LevelFrames
noncomputable section
open Filter
open scoped Topology BigOperators RealInnerProductSpace
namespace GS.Signs
/-- Polynomially many columns give all signed subset inequalities with an
arbitrary fixed positive coherence. No hidden independence assumption. -/
theorem polynomial_frames (k : ℕ→ℕ) {C h μ : ℝ} (Cp:0<C) (μ0:0<μ) (μ1:μ≤1)
    (size : ∀ᶠ q:ℕ in atTop,(k q:ℝ)≤C*(q:ℝ)^h) :
    ∀ᶠ q:ℕ in atTop, ∃ E : Fin (k q)→Space q, (∀ i,‖E i‖=1) ∧
    (∀ i j,i≠j → |⟪E i,E j⟫|≤μ) ∧
    ∀ w:Word (k q),w.1.Nonempty → ‖∑ i,wordCoeff w i • E i‖≤
      4*(Real.sqrt w.1.card+(w.1.card:ℝ)*Real.sqrt (1+Real.log ((k q:ℝ)/w.1.card))/Real.sqrt q) := by
  let c := μ^2/18
  have cp:0<c := by positivity
  have zero1:= (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (h*2) c cp).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have zero2:= (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero h 2 (by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have tend : Tendsto (fun q:ℕ => 4*C^2*((q:ℝ)^(h*2)*Real.exp (-c*(q:ℝ)))+
                              C*((q:ℝ)^h*Real.exp (-2*(q:ℝ)))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (zero1.const_mul (4*C^2)).add (zero2.const_mul C)
  filter_upwards [eventually_ge_atTop (1:ℕ),size,tend.eventually_lt_const (by norm_num : (0:ℝ)<1)] with q qp ks small
  let blocks : Fin 1→Finset (Fin (k q)) := fun _ => Finset.univ
  have bound : (4*(k q:ℝ)^2)*Real.exp (-(q:ℝ)*μ^2/18)+(k q:ℝ)*Real.exp (-2*(q:ℝ))<1 := by
    apply lt_of_le_of_lt _ small
    have ks2:= pow_le_pow_left₀ (Nat.cast_nonneg _) ks 2
    have Q: ((q:ℝ)^h)^2=(q:ℝ)^(h*2) := by rw [←Real.rpow_mul_natCast (Nat.cast_nonneg q)]; norm_num
    rw [mul_pow,Q] at ks2
    have one:= mul_le_mul_of_nonneg_right ks2 (by positivity : 0≤4*Real.exp (-c*(q:ℝ)))
    have two:= mul_le_mul_of_nonneg_right ks (Real.exp_pos (-2*(q:ℝ))).le
    rw [show -(q:ℝ)*μ^2/18= -c*(q:ℝ) by dsimp only [c];ring];linarith only [one,two]
  obtain ⟨E,unit,coh,all⟩:=multi_scope_frame (k:=k q) (q:=q) qp blocks μ μ0 μ1 (by simpa [blocks] using bound)
  refine ⟨E,unit,fun i j ij => (coh i j ij).le,fun w ne => ?_⟩
  have f:=all 0 w (Finset.subset_univ _) ne
  simp only [blocks,Finset.card_univ,Fintype.card_fin] at f
  exact norm_threshold qp (Finset.card_pos.mpr ne) (by simpa using Finset.card_le_univ w.1) _ f.le
end GS.Signs
