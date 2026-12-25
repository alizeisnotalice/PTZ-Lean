import R136.BVIndicatorApprox
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1700000

abbrev RationalInterval:= {q:ℚ×ℚ // q.1<q.2}

lemma actualBV_goodLevel_in_interval {d:ℕ} {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) {a b:ℝ} (hab:a<b):
    ∃ t:ℝ,a<t ∧ t<b ∧ Nonempty (PolarGradient univ (superlevelIndicator u t)):=by
  let I:=Ioo a b
  have hI:0<volume I:=by unfold I;rw [Real.volume_Ioo];exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  letI:NeBot (ae (volume.restrict I)):=ae_restrict_neBot.mpr hI.ne'
  obtain ⟨t,ht,hG⟩:=((ae_restrict_mem (μ:=volume) (s:=I) measurableSet_Ioo).and
    (ae_restrict_of_ae (actualBV_superlevel_perimeter_ae hu G))).exists
  exact ⟨t,ht.1,ht.2,hG⟩

/-- For every measure annihilating sets of finite codimension-one Hausdorff
measure, a countable dense system of genuine superlevel indicators has strong
approximate density zero or one almost everywhere. -/
theorem actualBV_dense_good_levels_ae {n:ℕ} {u:BVSpace (n+1)→ℝ}
    (hm:Measurable u) (hu:LocallyIntegrable u volume) (G:PolarGradient univ u)
    (ν:Measure (BVSpace (n+1))) (hν:∀ A:Set (BVSpace (n+1)),μH[(n:ℝ)] A<⊤→ν A=0):
    ∃ t:RationalInterval→ℝ,
      (∀ a b:ℝ,a<b→∃ i:RationalInterval,a<t i ∧ t i<b) ∧
      ∀ᵐ x ∂ν,∀ i:RationalInterval,
        strongApproxValue (superlevelIndicator u (t i)) x 0 ∨
        strongApproxValue (superlevelIndicator u (t i)) x 1:=by
  have H(i:RationalInterval):∃ t:ℝ,(i.1.1:ℝ)<t ∧ t<(i.1.2:ℝ) ∧
      Nonempty (PolarGradient univ (superlevelIndicator u t)):=
    actualBV_goodLevel_in_interval hu G (by exact_mod_cast i.2)
  choose t ht1 ht2 hG using H
  refine ⟨t,?_,?_⟩
  · intro a b hab
    obtain ⟨q,hq1,hq2⟩:=exists_rat_btwn hab
    obtain ⟨r,hr1,hr2⟩:=exists_rat_btwn hq2
    let i:RationalInterval:=⟨(q,r),by exact_mod_cast hr1⟩
    exact ⟨i,hq1.trans (ht1 i),(ht2 i).trans hr2⟩
  have hi(i:RationalInterval):∀ᵐ x ∂ν,
      strongApproxValue (superlevelIndicator u (t i)) x 0∨strongApproxValue (superlevelIndicator u (t i)) x 1:=by
    let E:Set (BVSpace (n+1)):={x|t i<u x}
    have hE:MeasurableSet E:=measurableSet_lt measurable_const hm
    have he:superlevelIndicator u (t i)=setIndicator E:=by
      funext x
      unfold superlevelIndicator setIndicator E
      by_cases hx:t i<u x <;> simp [hx]
    obtain ⟨Gi⟩:=hG i
    rw [he] at Gi
    obtain ⟨A,hA,hc⟩:=actualPerimeter_indicator_bad_cover hE Gi
    have hNull:ν (⋃k,A k)=0:=measure_iUnion_null (fun k=>hν _ (hA k))
    have H:∀ᵐ x ∂ν,x∉⋃k,A k:=by
      rw [ae_iff]
      have ee:{x|¬x∉⋃k,A k}=⋃k,A k:=by ext x;simp only [mem_setOf_eq,not_not]
      rw [ee]
      exact hNull
    filter_upwards [H] with x hx
    rw [he]
    exact hc x hx
  exact ae_all_iff.mpr hi

end
end R136
