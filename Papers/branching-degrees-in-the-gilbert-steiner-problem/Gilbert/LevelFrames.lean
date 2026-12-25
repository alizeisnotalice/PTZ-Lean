import Gilbert.SignBounds
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS.Signs
/-- All levels may be prescribed on arbitrary overlapping subsets of an index set.
Pairwise coherence is global while the entropy in the signed sum uses the size
of the individual level, never the size of the whole collection. -/
theorem level_frames {k q M:ℕ} (hq:0<q) (hk:0<k) (blocks:Fin M→Finset (Fin k))
    (dim : 18*Real.log (16*(k:ℝ)^2)≤q)
    (size : (∑ j,(blocks j).card*Real.exp (-2*(q:ℝ))) ≤ 1/2) :
    ∃ E : Fin k→Space q, (∀ i,‖E i‖=1) ∧
    (∀ i j,i≠j → |⟪E i,E j⟫| < Real.sqrt (18*Real.log (16*(k:ℝ)^2)/q)) ∧
    ∀ j,∀ w : Word k,w.1⊆blocks j → w.1.Nonempty →
      ‖∑ i,wordCoeff w i • E i‖ ≤ 4*(Real.sqrt w.1.card+
      (w.1.card:ℝ)*Real.sqrt (1+Real.log (((blocks j).card:ℝ)/w.1.card))/Real.sqrt q) := by
  classical
  let X := 16*(k:ℝ)^2
  have k1:(1:ℝ)≤k := by exact_mod_cast hk
  have x1:1<X := by dsimp only [X]; nlinarith [sq_nonneg ((k:ℝ)-1)]
  have lx := Real.log_pos x1
  have qp:(0:ℝ)<q := by exact_mod_cast hq
  let μ := Real.sqrt (18*Real.log X/q)
  have μ0:0<μ := Real.sqrt_pos.mpr (by positivity)
  have μ2:μ^2=18*Real.log X/q := Real.sq_sqrt (by positivity)
  have μ1:μ≤1 := by
    have h : 18*Real.log X/q ≤ 1 := (div_le_one qp).mpr dim
    nlinarith only [μ2,h,μ0]
  have rate : -(q:ℝ)*μ^2/18= -Real.log X := by rw [μ2]; field_simp; ring
  have mass : (4*(k:ℝ)^2)*Real.exp (-(q:ℝ)*μ^2/18)=1/4 := by
    rw [rate,Real.exp_neg,Real.exp_log (by linarith)]; dsimp only [X]; field_simp; ring
  obtain ⟨E,unit,coh,norm⟩ := multi_scope_frame hq blocks μ μ0 μ1 (by rw [mass];linarith)
  refine ⟨E,unit,coh,fun j w hw ne => ?_⟩
  exact norm_threshold hq (Finset.card_pos.mpr ne) (Finset.card_le_card hw) _ (norm j w hw ne).le
end GS.Signs
