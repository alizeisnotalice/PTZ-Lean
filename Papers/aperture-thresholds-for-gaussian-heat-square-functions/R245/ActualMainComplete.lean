import R245.ActualCompactExtension
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
namespace R245
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1000000

/-- Dimension-free actual operator norm, with finite real bound. -/
def actualUniform (p lam:ℝ):Prop:=
  ∃ C:ℝ≥0∞,C<⊤∧∀ d:ℕ,0<d→actualOpNorm d p lam≤C

theorem theorem_2_1_subcritical_actual (p p0 lam:ℝ) (hp:1<p) (hp2:p<2) (hla:0≤lam)
    (hp0lo:1+lam/(1+lam)<p0) (hp0p:p0<p) (d:ℕ):
    actualOpNorm d p lam≤subcriticalConstant p p0 lam:=
  sInf_le (actual_subcritical p p0 lam hp hp2 hla hp0lo hp0p)

theorem theorem_2_1_dimension_free_iff (p lam:ℝ) (hp:1<p) (hp2:p<2) (hla:0≤lam):
    actualUniform p lam↔lam<lambdaStar p:=by
  constructor
  · rintro ⟨C,hC,hUC⟩
    by_contra hn
    have hge:=le_of_not_gt hn
    rcases eq_or_lt_of_le hge with he|hlt
    · subst lam
      obtain ⟨c,hc,h⟩:=actual_critical_lower hp hp2
      have hT:Tendsto (fun d:ℕ=>c*(d:ℝ)^(1/4:ℝ)) atTop atTop:=
        ((tendsto_rpow_atTop (by norm_num:0<(1/4:ℝ))).comp tendsto_natCast_atTop_atTop).const_mul_atTop hc
      obtain ⟨d,hd,hbig⟩:=((eventually_ge_atTop (64:ℕ)).and (hT.eventually (eventually_gt_atTop C.toReal))).exists
      have hcontra:ENNReal.ofReal (c*(d:ℝ)^(1/4:ℝ))≤C:=(h d hd).trans (hUC d (by omega))
      rw [←ENNReal.ofReal_toReal hC.ne,ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hcontra
      exact not_lt_of_ge hcontra hbig
    · obtain ⟨c,c',hc,hc',D,h⟩:=actual_supercritical_lower hp hp2 hlt
      have he:Tendsto (fun d:ℕ=>c'*(d:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop.const_mul_atTop hc'
      have hT:Tendsto (fun d:ℕ=>c*Real.exp (c'*(d:ℝ))) atTop atTop:=(Real.tendsto_exp_atTop.comp he).const_mul_atTop hc
      obtain ⟨d,hd,hbig⟩:=((eventually_ge_atTop (max 1 D)).and (hT.eventually (eventually_gt_atTop C.toReal))).exists
      have hcontra:ENNReal.ofReal (c*Real.exp (c'*(d:ℝ)))≤C:=(h d (le_trans (le_max_right _ _) hd)).trans (hUC d (by omega))
      rw [←ENNReal.ofReal_toReal hC.ne,ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hcontra
      exact not_lt_of_ge hcontra hbig
  · intro hlt
    have hthresh:1+lam/(1+lam)<p:=(hypercontractivity_threshold_iff hp hp2 hla).2 hlt
    let p0:ℝ:=(1+lam/(1+lam)+p)/2
    have hlo:1+lam/(1+lam)<p0:=by dsimp[p0];linarith
    have hhi:p0<p:=by dsimp[p0];linarith
    exact ⟨subcriticalConstant p p0 lam,ENNReal.ofReal_lt_top,fun d _=>theorem_2_1_subcritical_actual p p0 lam hp hp2 hla hlo hhi d⟩

theorem theorem_2_1_pge2_actual (p:ℝ) (hp:2≤p):
    ∃ C:ℝ≥0∞,C<⊤∧∀ (d:ℕ) (lam:ℝ),0<d→0≤lam→actualOpNorm d p lam≤C:=by
  rcases eq_or_lt_of_le hp with h|h
  · subst p
    exact ⟨ENNReal.ofReal (1/Real.sqrt 2),ENNReal.ofReal_lt_top,
      fun d lam hd hl=>le_of_eq (actual_p2_norm hd lam hl)⟩
  · exact ⟨ENNReal.ofReal (p/2),ENNReal.ofReal_lt_top,fun d lam _ hl=>sInf_le (actual_pgt2 p lam h hl)⟩

/-- Full actual Theorem 2.1, not an abstract shell or operator assumption. -/
theorem theorem_2_1_actual :
    (∀ p lam:ℝ,1<p→p<2→0≤lam→
      (actualUniform p lam↔lam<lambdaStar p)) ∧
    (∀ p:ℝ,1<p→p<2→∃ c:ℝ,0<c∧∀ d:ℕ,64≤d→
      ENNReal.ofReal (c*(d:ℝ)^(1/4:ℝ))≤actualOpNorm d p (lambdaStar p)) ∧
    (∀ p lam:ℝ,1<p→p<2→lambdaStar p<lam→∃ c c':ℝ,0<c∧0<c'∧∃ D:ℕ,∀ d≥D,
      ENNReal.ofReal (c*Real.exp (c'*(d:ℝ)))≤actualOpNorm d p lam) ∧
    (∀ p:ℝ,2≤p→∃ C:ℝ≥0∞,C<⊤∧∀ (d:ℕ) (lam:ℝ),0<d→0≤lam→actualOpNorm d p lam≤C) ∧
    (∀ (d:ℕ) (lam:ℝ),0<d→0≤lam→actualOpNorm d 2 lam=ENNReal.ofReal (1/Real.sqrt 2)) :=
  ⟨theorem_2_1_dimension_free_iff,
    fun _ hp hp2=>actual_critical_lower hp hp2,
    fun _ _ hp hp2 hl=>actual_supercritical_lower hp hp2 hl,
    theorem_2_1_pge2_actual,
    fun _ _ hd hl=>actual_p2_norm hd _ hl⟩

#print axioms theorem_2_1_subcritical_actual
#print axioms theorem_2_1_dimension_free_iff
#print axioms theorem_2_1_pge2_actual
#print axioms theorem_2_1_actual
end
end R245
