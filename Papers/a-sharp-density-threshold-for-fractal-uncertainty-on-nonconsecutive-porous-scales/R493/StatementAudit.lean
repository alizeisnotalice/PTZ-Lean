import R493.SharpAnalytic
namespace R493
open MeasureTheory Set Filter Metric
open scoped SchwartzMap FourierTransform Classical
noncomputable section

/-- Literal norm-ratio and compactness form of the sharp branch. -/
def PaperR493SharpRatio : Prop :=
  ∀ d : ℕ,1 ≤ d→∀ ν a b : ℝ,0 < ν→ν < 1/4→0 ≤ a→a ≤ 1→0 ≤ b→b ≤ 1→a+b ≤ 1→
    ∃ c : ℝ,0 < c ∧ ∀ N : ℕ,1 ≤ N→
      ∃ r s : ℝ,0 < r ∧ 0 < s ∧
      let X := Metric.closedBall (0:DVec d) r
      let Y := Metric.closedBall (0:DVec d) s
      IsCompact X ∧ IsCompact Y ∧ X ⊆ coordBox 1 ∧ Y ⊆ coordBox ((2:ℝ)^N) ∧
      ∃ A B : Finset ℕ,GoodScales ν N X Y A B ∧ a*N ≤ A.card ∧ b*N ≤ B.card ∧
      ∃ f : 𝓢(DVec d,ℂ), f≠0 ∧ 0 < ‖schwartzEmbed d f‖ ∧ FreqSupport (schwartzEmbed d f) Y ∧
        regionNorm X (schwartzEmbed d f)/‖schwartzEmbed d f‖=c

theorem paper_R493_sharp_literal_ratio : PaperR493SharpRatio := by
  intro d hd ν a b hν hν' ha ha' hb hb' hab
  obtain ⟨c,hc,hN⟩ := paper_R493_sharp d hd ν a b hν hν' ha ha' hb hb' hab
  refine ⟨c,hc,?_⟩
  intro N hN'
  obtain ⟨r,s,hr,hs,hX,hY,A,B,hGood,haN,hbN,f,hf,hfreq,hEq⟩ := hN N hN'
  have hne : schwartzEmbed d f≠0 := by
    intro hz
    apply hf
    apply (SchwartzMap.injective_toLp 2 (volume:Measure (DVec d)))
    change schwartzEmbed d f=schwartzEmbed d 0
    rw [hz,map_zero]
  have hn : 0 < ‖schwartzEmbed d f‖ := norm_pos_iff.mpr hne
  refine ⟨r,s,hr,hs,isCompact_closedBall _ _,isCompact_closedBall _ _,hX,hY,
    A,B,hGood,haN,hbN,f,hf,hn,hfreq,?_⟩
  exact (div_eq_iff hn.ne').mpr hEq

end
end R493
