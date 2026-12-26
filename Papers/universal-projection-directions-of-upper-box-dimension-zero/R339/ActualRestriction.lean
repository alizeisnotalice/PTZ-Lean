import R339.ActualHighMassDim
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 3000000

def goodRestriction {D:ℕ}(σ:Measure (Param D))(t:ℝ)(J M:ℕ):Set (Param D):=
    ball 0 M \ (⋃j:ℕ,highMass σ t (J+j))

lemma goodRestriction_measurable {D:ℕ}(σ:Measure (Param D))[IsFiniteMeasure σ](t:ℝ)(J M:ℕ):
    MeasurableSet (goodRestriction σ t J M):=
    measurableSet_ball.diff (MeasurableSet.iUnion fun j=>highMass_measurable σ t (J+j))

lemma highMassLimsup_null {D:ℕ}(σ:Measure (Param D))[IsFiniteMeasure σ](t:NNReal)
    (ht:(t:ℝ≥0∞)<lowerMeasureDim σ):
    σ (highMassLimsup σ t)=0:=by
  by_contra h
  have H:=lowerMeasureDim_le σ (highMassLimsup_measurable σ t) (pos_iff_ne_zero.mpr h)
  exact ht.not_le (H.trans (actual_highMass_dim σ t))

lemma goodRestriction_cover {D:ℕ}(σ:Measure (Param D))(t:ℝ):
    (highMassLimsup σ t)ᶜ=⋃p:ℕ×ℕ,goodRestriction σ t p.1 p.2:=by
  ext x
  constructor
  · intro hx
    have hx':x∉highMassLimsup σ t:=hx
    simp only [highMassLimsup,mem_iInter,mem_iUnion,not_forall,not_exists] at hx'
    obtain ⟨J,hJ⟩:=hx'
    obtain ⟨M,hM⟩:=exists_nat_gt (dist x (0:Param D))
    refine mem_iUnion.mpr ⟨(J,M),hM,?_⟩
    exact fun h=>by obtain ⟨j,hj⟩:=mem_iUnion.mp h;exact hJ j hj
  · intro hx h
    obtain ⟨⟨J,M⟩,hJM⟩:=mem_iUnion.mp hx
    exact hJM.2 (mem_iInter.mp h J)

lemma goodRestriction_small_ball {D:ℕ}(σ:Measure (Param D))[IsFiniteMeasure σ](t:NNReal)
    (J M:ℕ)(y:Param D){r:ℝ}(hr:0<r)(hsmall:2*r<dyScale J):
    σ.restrict (goodRestriction σ t J M) (ball y r)≤ENNReal.ofReal ((4*r)^(t:ℝ)):=by
  rw [Measure.restrict_apply measurableSet_ball]
  by_cases hN:(ball y r∩goodRestriction σ t J M).Nonempty
  · obtain ⟨x,hx,hgood⟩:=hN
    have hr1:2*r<1:=hsmall.trans_le (pow_le_one₀ (by norm_num) (by norm_num))
    obtain ⟨j,hjlo,hjhi⟩:=exists_power_bracket (q:=((2:ℝ)⁻¹)) (r:=2*r) (by norm_num) (by norm_num)
      (mul_pos (by norm_num) hr) hr1
    change dyScale (j+1)<2*r at hjlo
    change 2*r≤dyScale j at hjhi
    have hJ:J≤j:=by
      apply le_of_not_gt
      intro h
      have hdy:=dyScale_le (j+1) J (by omega)
      exact (hsmall.trans_le hdy).not_le hjlo.le
    have hxhigh:x∉highMass σ t j:=by
      intro h
      apply hgood.2
      apply mem_iUnion.mpr
      refine ⟨j-J,?_⟩
      rwa [Nat.add_sub_of_le hJ]
    have hxbound:σ (ball x (dyScale j))≤ENNReal.ofReal ((dyScale j)^(t:ℝ)):=le_of_not_gt hxhigh
    have hSub:ball y r∩goodRestriction σ t J M⊆ball x (dyScale j):=by
      intro z hz
      have h1:dist y x<r:=by rw [dist_comm];exact hx
      have h2:dist z y<r:=hz.1
      exact (show dist z x<2*r by linarith [dist_triangle z y x]).trans_le hjhi
    have hdy:dyScale j<4*r:=by
      rw [dyScale_mul j 1] at hjlo
      have h1:dyScale 1=1/2:=by norm_num [dyScale]
      rw [h1] at hjlo
      linarith
    exact (measure_mono hSub).trans (hxbound.trans (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (dyScale_pos j).le hdy.le t.coe_nonneg)))
  · rw [Set.not_nonempty_iff_eq_empty.mp hN,measure_empty];exact zero_le _

def Frostman {D:ℕ}(σ:Measure (Param D))(t:NNReal):Prop:=
    ∃C:ℝ≥0∞,C≠⊤ ∧ ∀x:Param D,∀r:ℝ,0<r→σ (ball x r)≤C*ENNReal.ofReal (r^(t:ℝ))

theorem actual_restriction_frostman {D:ℕ}(σ:Measure (Param D))[IsFiniteMeasure σ](t:NNReal)(J M:ℕ):
    Frostman (σ.restrict (goodRestriction σ t J M)) t:=by
  let a:=dyScale J/2
  have ha:0<a:=div_pos (dyScale_pos J) (by norm_num)
  let C:ℝ≥0∞:=ENNReal.ofReal ((4:ℝ)^(t:ℝ))+σ univ*(ENNReal.ofReal (a^(t:ℝ)))⁻¹
  refine ⟨C,?_ ,?_⟩
  · refine ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.mul_ne_top (measure_ne_top σ _) ?_⟩
    exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos ha _)).ne'
  · intro x r hr
    by_cases h:2*r<dyScale J
    · refine (goodRestriction_small_ball σ t J M x hr h).trans ?_
      rw [Real.mul_rpow (by norm_num:0≤(4:ℝ)) hr.le,ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
      exact mul_le_mul_right' (le_self_add:ENNReal.ofReal ((4:ℝ)^(t:ℝ))≤C) _
    · have hra:a≤r:=by unfold a;linarith
      have H1:ENNReal.ofReal (a^(t:ℝ))≤ENNReal.ofReal (r^(t:ℝ)):=
        ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow ha.le hra t.coe_nonneg)
      have hInv:ENNReal.ofReal (a^(t:ℝ))≠0:=(ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos ha _)).ne'
      have H2:σ univ*(ENNReal.ofReal (a^(t:ℝ)))⁻¹*ENNReal.ofReal (a^(t:ℝ))=σ univ:=by
        rw [mul_assoc,ENNReal.inv_mul_cancel hInv ENNReal.ofReal_ne_top,mul_one]
      calc
        _≤σ univ:=(Measure.restrict_apply_le _ _).trans (measure_mono (subset_univ _))
        _=σ univ*(ENNReal.ofReal (a^(t:ℝ)))⁻¹*ENNReal.ofReal (a^(t:ℝ)):=H2.symm
        _≤σ univ*(ENNReal.ofReal (a^(t:ℝ)))⁻¹*ENNReal.ofReal (r^(t:ℝ)):=mul_le_mul_left' H1 _
        _≤C*ENNReal.ofReal (r^(t:ℝ)):=mul_le_mul_right' le_add_self _
end
end R339.Actual
