import PlanarFourier.Grid
namespace PlanarFourier
open MeasureTheory Set Filter Complex Metric
open scoped ENNReal Classical RealInnerProductSpace Topology
noncomputable section

/-- Two actual squared-distance bands whose centers are separated by d
along the first axis. The cross-product lower bound is retained in the
third inequality, exactly as supplied by separated sectors. -/
def transverseOverlap (d a b ε τ:ℝ):Set (ℝ×ℝ):=
  {z|a≤z.1^2+z.2^2∧z.1^2+z.2^2≤a+ε∧
     b≤ (z.1-d)^2+z.2^2∧ (z.1-d)^2+z.2^2≤b+ε∧
     τ≤|d*z.2|}

lemma transverseOverlap_measurable (d a b ε τ:ℝ):
    MeasurableSet (transverseOverlap d a b ε τ):=by
  have hF:Continuous (fun z:ℝ×ℝ=>z.1^2+z.2^2):=by fun_prop
  have hG:Continuous (fun z:ℝ×ℝ=>(z.1-d)^2+z.2^2):=by fun_prop
  have hH:Continuous (fun z:ℝ×ℝ=>|d*z.2|):=by fun_prop
  exact (isClosed_le continuous_const hF).measurableSet.inter
    ((isClosed_le hF continuous_const).measurableSet.inter
      ((isClosed_le continuous_const hG).measurableSet.inter
        ((isClosed_le hG continuous_const).measurableSet.inter
         (isClosed_le continuous_const hH).measurableSet)))

def transverseSlab (d a b ε:ℝ):Set ℝ:=
  Icc ((a-b-ε+d^2)/(2*d)) ((a-b+ε+d^2)/(2*d))

lemma transverseSlab_width {d ε:ℝ}(hd:0<d)(hε:0≤ε)(a b:ℝ):
    volume (transverseSlab d a b ε)=ENNReal.ofReal (ε/d):=by
  rw [transverseSlab,Real.volume_Icc]
  congr 1
  field_simp [hd.ne'] <;> ring

lemma transverse_first_inside {d a b ε τ:ℝ}(hd:0<d){z:ℝ×ℝ}
    (hz:z∈transverseOverlap d a b ε τ):z.1∈transverseSlab d a b ε:=by
  constructor
  · apply (div_le_iff₀ (by positivity)).2
    nlinarith [hz.1,hz.2.2.2.1]
  · apply (le_div_iff₀ (by positivity)).2
    nlinarith [hz.2.1,hz.2.2.1]

/-- Positive branch of a transverse slice: no singular derivative or
change of variable is needed. The difference of squares and |d*t|≥τ
force any two points of this branch within εd/(2τ). -/
lemma transverse_pos_separation {d a b ε τ s t u:ℝ}(hd:0<d)(hε:0≤ε)(hτ:0<τ)
    (ht:(s,t)∈transverseOverlap d a b ε τ)(hu:(s,u)∈transverseOverlap d a b ε τ)
    (ht0:0≤t)(hu0:0≤u):
    |t-u|≤ε*d/(2*τ):=by
  have ht1:τ/d≤t:=by
    apply (div_le_iff₀ hd).2
    have H:=ht.2.2.2.2
    rw [abs_of_nonneg (mul_nonneg hd.le ht0)] at H
    simpa [mul_comm] using H
  have hu1:τ/d≤u:=by
    apply (div_le_iff₀ hd).2
    have H:=hu.2.2.2.2
    rw [abs_of_nonneg (mul_nonneg hd.le hu0)] at H
    simpa [mul_comm] using H
  have Hsum:2*(τ/d)≤t+u:=by linarith
  have Hsq:|t^2-u^2|≤ε:=abs_le.mpr ⟨by linarith [ht.1,hu.2.1],by linarith [ht.2.1,hu.1]⟩
  have Hprod:|t-u| * (t+u)≤ε:=by
    rw [show t^2-u^2=(t-u)*(t+u) by ring,abs_mul,abs_of_nonneg (add_nonneg ht0 hu0)] at Hsq
    exact Hsq
  have H:=mul_le_mul_of_nonneg_left Hsum (abs_nonneg (t-u))
  have HD:=mul_le_mul_of_nonneg_right (H.trans Hprod) hd.le
  rw [show |t-u| * (2*(τ/d))*d=|t-u| * (2*τ) by field_simp [hd.ne'] <;> ring] at HD
  exact (le_div_iff₀ (by positivity)).2 HD

lemma transverse_neg_separation {d a b ε τ s t u:ℝ}(hd:0<d)(hε:0≤ε)(hτ:0<τ)
    (ht:(s,t)∈transverseOverlap d a b ε τ)(hu:(s,u)∈transverseOverlap d a b ε τ)
    (ht0:t≤0)(hu0:u≤0):
    |t-u|≤ε*d/(2*τ):=by
  have ht':(s,-t)∈transverseOverlap d a b ε τ:=by
    simpa [transverseOverlap,mul_neg,abs_neg] using ht
  have hu':(s,-u)∈transverseOverlap d a b ε τ:=by
    simpa [transverseOverlap,mul_neg,abs_neg] using hu
  have H:=transverse_pos_separation hd hε hτ ht' hu' (neg_nonneg.mpr ht0) (neg_nonneg.mpr hu0)
  rw [show -t-(-u)=-(t-u) by ring,abs_neg] at H
  exact H

/-- Actual measure bound for each transverse slice, obtained by selecting
one point in each nonempty sign branch and enclosing its interval. -/
lemma transverse_slice_measure {d a b ε τ:ℝ}(hd:0<d)(hε:0≤ε)(hτ:0<τ)(s:ℝ):
    volume {t:ℝ|(s,t)∈transverseOverlap d a b ε τ}
      ≤ENNReal.ofReal (2*ε*d/τ):=by
  let S:={t:ℝ|(s,t)∈transverseOverlap d a b ε τ}
  let Spos:=S∩Ici 0
  let Sneg:=S∩Iic 0
  let W:=ε*d/(2*τ)
  have hW:0≤W:=by unfold W;positivity
  have hBranch (A:Set ℝ)(hA:∀t∈A,∀u∈A,|t-u|≤W):
      volume A≤ENNReal.ofReal (2*W):=by
    by_cases h:A.Nonempty
    · obtain ⟨t,ht⟩:=h
      have hs:A⊆Icc (t-W) (t+W):=by
        intro u hu
        have H:=abs_le.mp (hA u hu t ht)
        exact ⟨by linarith [H.1],by linarith [H.2]⟩
      apply (measure_mono hs).trans_eq
      rw [Real.volume_Icc]
      congr 1
      ring
    · rw [Set.not_nonempty_iff_eq_empty.mp h,measure_empty]
      exact zero_le _
  have hP:=hBranch Spos (fun t ht u hu=>transverse_pos_separation hd hε hτ ht.1 hu.1 ht.2 hu.2)
  have hN:=hBranch Sneg (fun t ht u hu=>transverse_neg_separation hd hε hτ ht.1 hu.1 ht.2 hu.2)
  have hCover:S⊆Spos∪Sneg:=by
    intro t ht
    rcases le_total 0 t with h|h
    · exact Or.inl ⟨ht,h⟩
    · exact Or.inr ⟨ht,h⟩
  apply ((measure_mono hCover).trans (measure_union_le _ _)).trans
    ((add_le_add hP hN).trans_eq ?_)
  rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  dsimp [W]
  ring

/-- Measure of two actual annuli with a nonzero crossing angle. This
coordinate form is the reusable core of the manuscript's w²/τ overlap
estimate, with no abstract Jacobian assumption. -/
theorem transverse_overlap_measure {d a b ε τ:ℝ}(hd:0<d)(hε:0≤ε)(hτ:0<τ):
    volume (transverseOverlap d a b ε τ) ≤ ENNReal.ofReal (2*ε^2/τ):=by
  change ((volume:Measure ℝ).prod (volume:Measure ℝ)) (transverseOverlap d a b ε τ)≤_
  rw [Measure.prod_apply (transverseOverlap_measurable d a b ε τ)]
  have H:∀s:ℝ,volume {t:ℝ|(s,t)∈transverseOverlap d a b ε τ}≤
      (transverseSlab d a b ε).indicator (fun _=>ENNReal.ofReal (2*ε*d/τ)) s:=by
    intro s
    by_cases hs:s∈transverseSlab d a b ε
    · rw [indicator_of_mem hs]
      exact transverse_slice_measure hd hε hτ s
    · have hEmpty:{t:ℝ|(s,t)∈transverseOverlap d a b ε τ}=∅:=by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro t ht
        exact hs (transverse_first_inside hd ht)
      simp [hEmpty,hs]
  apply (lintegral_mono H).trans_eq
  rw [lintegral_indicator (show MeasurableSet (transverseSlab d a b ε) from measurableSet_Icc),lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,
    transverseSlab_width hd hε,←ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp [hd.ne',hτ.ne'] <;> ring

end
end PlanarFourier

#print axioms PlanarFourier.transverseOverlap_measurable
#print axioms PlanarFourier.transverseSlab_width
#print axioms PlanarFourier.transverse_first_inside
#print axioms PlanarFourier.transverse_pos_separation
#print axioms PlanarFourier.transverse_neg_separation
#print axioms PlanarFourier.transverse_slice_measure
#print axioms PlanarFourier.transverse_overlap_measure
