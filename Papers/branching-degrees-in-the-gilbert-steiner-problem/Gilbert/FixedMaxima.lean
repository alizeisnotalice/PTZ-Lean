import Gilbert.FixedTheorem
noncomputable section
open Filter Set
namespace GS
def maximumIn (S:Set ℕ)(l u:ℝ):Prop := ∃ b:ℕ,IsGreatest S b ∧ l≤(b:ℝ) ∧ (b:ℝ)≤u
theorem between_iff_maximum {S:Set ℕ} {l u:ℝ}: between S l u ↔ maximumIn S l u := by
  constructor
  · rintro ⟨upper,b,hb,bl⟩
    obtain ⟨m,hm⟩:=exists_nat_gt u
    have B:BddAbove S:=⟨m,fun j hj=>by exact_mod_cast (upper j hj).trans hm.le⟩
    have sm:=Nat.sSup_mem (show S.Nonempty from ⟨b,hb⟩) B
    exact ⟨_,⟨sm,fun j hj=>le_csSup B hj⟩,bl.trans (by exact_mod_cast le_csSup B hb),upper _ sm⟩
  · rintro ⟨b,g,lo,hi⟩
    exact ⟨fun j hj=>le_trans (by exact_mod_cast g.2 hj) hi,b,g.1,lo⟩

/-- V2, Theorem 1.1, with actual *attained* maxima for every one of
the five statements. -/
theorem theorem_1_1 : ∀ p:ℝ,1/2<p → p<1 → ∃ c C:ℝ,0<c ∧ 0<C ∧ ∀ᶠ d:ℕ in atTop,
    let D:=(d:ℝ)^(1/(2*(1-p)))
    let X:=D*Real.log d
    maximumIn (branchDegrees d p) (c*X) (C*X) ∧
    maximumIn ((fun j:ℕ=>j+1) '' starSinkCounts d p none none) (c*X) (C*X) ∧
    maximumIn (sourceDegrees d p none none) (c*X) (C*X) ∧
    ∀ H R,(∀ h∈H,1≤h) → (∀ r∈R,1≤r) →
      let Y:=D*massFactor d H R
      maximumIn (starSinkCounts d p H R) (c*Y) (C*Y) ∧ maximumIn (sourceDegrees d p H R) (c*Y) (C*Y) := by
  intro p hp p1
  obtain ⟨c,C,c0,C0,m⟩:=actual_fixed_exponent p hp p1
  refine ⟨c,C,c0,C0,?_⟩
  filter_upwards [m] with d hd
  obtain ⟨A,B,S,R⟩:=hd
  refine ⟨between_iff_maximum.mp A,between_iff_maximum.mp B,between_iff_maximum.mp S,?_⟩
  intro H r hH hr
  obtain ⟨X,Y⟩:=R H r hH hr
  exact ⟨between_iff_maximum.mp X,between_iff_maximum.mp Y⟩
end GS
