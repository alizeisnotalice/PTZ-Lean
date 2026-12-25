import R17.LipschitzIBP
import R17.AverageDerivative

namespace R17
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000

private def lowerRamp (f:ℝ→ℝ) (K:ℝ≥0) (y x:ℝ):ℝ := f y-(K:ℝ)*max (x-y) 0

/-- Actual nonincreasing extension by the lower Lipschitz envelopes.
The constant clipping keeps the oscillation of the original ordered set. -/
def orderedLineExtension (f:ℝ→ℝ) (K:ℝ≥0) (E:Set ℝ) (L:ℝ) (x:ℝ):ℝ :=
  max L (sSup ((fun y=>lowerRamp f K y x) '' E))

lemma lowerRamp_antitone (f:ℝ→ℝ) (K:ℝ≥0) (y:ℝ):Antitone (lowerRamp f K y) := by
  intro x z hx
  unfold lowerRamp
  have h : max (x-y) 0 ≤ max (z-y) 0 := max_le_max (by linarith) le_rfl
  linarith [mul_le_mul_of_nonneg_left h K.coe_nonneg]

lemma lowerRamp_lipschitz (f:ℝ→ℝ) (K:ℝ≥0) (y:ℝ):
    LipschitzWith K (lowerRamp f K y) := by
  apply LipschitzWith.of_dist_le_mul
  intro x z
  rw [Real.dist_eq,Real.dist_eq]
  unfold lowerRamp
  have he : f y-(K:ℝ)*max (x-y) 0-(f y-(K:ℝ)*max (z-y) 0)=
       (K:ℝ)*(max (z-y) 0-max (x-y) 0) := by ring
  rw [he,abs_mul,abs_of_nonneg K.coe_nonneg]
  apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
  by_cases hx:0≤x-y <;> by_cases hz:0≤z-y
  · rw [max_eq_left hz,max_eq_left hx]
    rw [show z-y-(x-y)=-(x-z) by ring,abs_neg]
  · rw [max_eq_right (le_of_not_ge hz),max_eq_left hx,zero_sub,abs_neg,abs_of_nonneg hx]
    exact (show x-y≤x-z by linarith).trans (le_abs_self _)
  · rw [max_eq_left hz,max_eq_right (le_of_not_ge hx),sub_zero,abs_of_nonneg hz]
    exact (show z-y≤z-x by linarith).trans (by simpa [abs_sub_comm] using le_abs_self (z-x))
  · rw [max_eq_right (le_of_not_ge hz),max_eq_right (le_of_not_ge hx),sub_self,abs_zero]
    exact abs_nonneg _

lemma ramps_upper_bound {f:ℝ→ℝ} {K:ℝ≥0} {E:Set ℝ} {U:ℝ}
    (hU:∀ y∈E,f y≤U) (x:ℝ):
    ∀ t∈((fun y=>lowerRamp f K y x) '' E),t≤U := by
  rintro t ⟨y,hy,rfl⟩
  unfold lowerRamp
  exact (sub_le_self _ (mul_nonneg K.coe_nonneg (le_max_right _ _))).trans (hU y hy)

lemma ramps_bddAbove {f:ℝ→ℝ} {K:ℝ≥0} {E:Set ℝ} {U:ℝ}
    (hU:∀ y∈E,f y≤U) (x:ℝ):
    BddAbove ((fun y=>lowerRamp f K y x) '' E) := ⟨U,ramps_upper_bound hU x⟩

/-- Literal global order and Lipschitz properties of the receiver. -/
theorem orderedLineExtension_properties {f:ℝ→ℝ} {K:ℝ≥0} {E:Set ℝ} {L U:ℝ}
    (hE:E.Nonempty) (hLU:L≤U) (hU:∀ x∈E,f x≤U) :
    Antitone (orderedLineExtension f K E L) ∧
    LipschitzWith K (orderedLineExtension f K E L) ∧
    ∀ x,L≤orderedLineExtension f K E L x ∧ orderedLineExtension f K E L x≤U := by
  let H:=orderedLineExtension f K E L
  have hsup (x:ℝ) : sSup ((fun y=>lowerRamp f K y x) '' E)≤U :=
    csSup_le (hE.image _) (ramps_upper_bound hU x)
  refine ⟨?_,?_,?_⟩
  · intro x z hx
    apply max_le_max le_rfl
    apply csSup_le (hE.image _)
    rintro t ⟨y,hy,rfl⟩
    exact (lowerRamp_antitone f K y hx).trans
      (le_csSup (ramps_bddAbove hU x) ⟨y,hy,rfl⟩)
  · have haux (x z:ℝ) : H x-H z≤(K:ℝ)*|x-z| := by
      have hK:0≤(K:ℝ)*|x-z|:=mul_nonneg K.coe_nonneg (abs_nonneg _)
      apply sub_le_iff_le_add'.mpr
      apply max_le
      · exact (le_max_left _ _).trans (le_add_of_nonneg_right hK)
      · apply csSup_le (hE.image _)
        rintro t ⟨y,hy,rfl⟩
        have h1:= (lowerRamp_lipschitz f K y).dist_le_mul x z
        rw [Real.dist_eq,Real.dist_eq] at h1
        have h2 : lowerRamp f K y z≤H z :=
          (le_csSup (ramps_bddAbove hU z) ⟨y,hy,rfl⟩).trans (le_max_right _ _)
        linarith [(le_abs_self _).trans h1]
    apply LipschitzWith.of_dist_le_mul
    intro x z
    rw [Real.dist_eq,Real.dist_eq]
    change |H x-H z|≤_
    apply abs_le.mpr
    constructor
    · have hh:=haux z x; rw [abs_sub_comm] at hh; linarith only [hh]
    · exact haux x z
  · intro x
    exact ⟨le_max_left _ _,max_le hLU (hsup x)⟩

/-- The ordered Lipschitz extension agrees on every point of the original
set, without closure or density assumptions on that set. -/
theorem orderedLineExtension_eqOn {f:ℝ→ℝ} {K:ℝ≥0} {E:Set ℝ} {L U:ℝ}
    (hE:E.Nonempty) (hf:LipschitzWith K f)
    (hord:AntitoneOn f E) (hL:∀ x∈E,L≤f x) (hU:∀ x∈E,f x≤U):
    EqOn (orderedLineExtension f K E L) f E := by
  intro x hx
  have hself : lowerRamp f K x x=f x:=by simp [lowerRamp]
  apply le_antisymm
  · apply max_le (hL x hx)
    apply csSup_le (hE.image _)
    rintro t ⟨y,hy,rfl⟩
    change f y-(K:ℝ)*max (x-y) 0≤f x
    by_cases h:y≤x
    ·
      rw [max_eq_left (by linarith : 0≤x-y)]
      have h1:=hf.dist_le_mul y x
      rw [Real.dist_eq,Real.dist_eq,abs_of_nonpos (by linarith:y-x≤0)] at h1
      linarith [(le_abs_self _).trans h1]
    · rw [max_eq_right (by linarith: x-y≤0),mul_zero,sub_zero]
      exact hord hx hy (le_of_not_ge h)
  · rw [←hself]
    exact (le_csSup (ramps_bddAbove hU x) ⟨x,hx,rfl⟩).trans (le_max_right _ _)

end
end R17
