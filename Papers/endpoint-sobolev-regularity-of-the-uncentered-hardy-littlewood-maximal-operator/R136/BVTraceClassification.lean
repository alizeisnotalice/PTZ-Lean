import R136.BVLevelShapeOrder
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

def CompatibleLevels {d:ℕ} {ι:Type*} (t:ι→ℝ) (m:ι→LevelShape d) (w:BVSpace d→ℝ):Prop:=
  ∀ᵐ y ∂volume.restrict (ball (0:BVSpace d) 1),∀ i,
    (levelShapeFun (m i) y=0→w y≤t i) ∧ (levelShapeFun (m i) y=1→t i≤w y)

lemma compatible_points_eq {d:ℕ} {ι:Type*} {t:ι→ℝ} {m:ι→LevelShape d}
    (hDense:∀ a b:ℝ,a<b→∃ i:ι,a<t i ∧ t i<b)
    {y z:BVSpace d} {a b:ℝ}
    (ha:∀ i,(levelShapeFun (m i) y=0→a≤t i) ∧ (levelShapeFun (m i) y=1→t i≤a))
    (hb:∀ i,(levelShapeFun (m i) z=0→b≤t i) ∧ (levelShapeFun (m i) z=1→t i≤b))
    (hEq:∀ i,levelShapeFun (m i) y=levelShapeFun (m i) z):a=b:=by
  rcases lt_trichotomy a b with h|h|h
  · obtain ⟨i,hi1,hi2⟩:=hDense a b h
    rcases levelShapeFun_values (m i) y with h0|h1
    · exact (not_lt_of_ge ((hb i).1 ((hEq i).symm.trans h0)) hi2).elim
    · exact (not_lt_of_ge ((ha i).2 h1) hi1).elim
  · exact h
  · obtain ⟨i,hi1,hi2⟩:=hDense b a h
    rcases levelShapeFun_values (m i) y with h0|h1
    · exact (not_lt_of_ge ((ha i).1 h0) hi2).elim
    · exact (not_lt_of_ge ((hb i).2 ((hEq i).symm.trans h1)) hi1).elim

lemma compatible_levels_unique {d:ℕ} {ι:Type*} {t:ι→ℝ} {m:ι→LevelShape d}
    (hDense:∀ a b:ℝ,a<b→∃ i:ι,a<t i ∧ t i<b)
    {w w':BVSpace d→ℝ} (hW:CompatibleLevels t m w) (hW':CompatibleLevels t m w'):
    w=ᵐ[volume.restrict (ball (0:BVSpace d) 1)] w':=by
  unfold CompatibleLevels at hW hW'
  filter_upwards [hW,hW'] with y hy hy'
  exact compatible_points_eq hDense hy hy' (fun _=>rfl)

/-- Ordered limiting threshold models can only share one oriented
normal. Consequently any compatible function is either constant or a
two-valued centered halfspace step, almost everywhere on the unit ball. -/
theorem compatible_levels_step {d:ℕ} {ι:Type*} {t:ι→ℝ} {m:ι→LevelShape d}
    (hDense:∀ a b:ℝ,a<b→∃ i:ι,a<t i ∧ t i<b)
    (hOrder:∀ i j,t i≤t j→∀ᵐ y ∂volume.restrict (ball (0:BVSpace d) 1),
       levelShapeFun (m j) y≤levelShapeFun (m i) y)
    {w:BVSpace d→ℝ} (hW:CompatibleLevels t m w):
    (∃ a:ℝ,∀ᵐ y ∂volume.restrict (ball (0:BVSpace d) 1),w y=a)∨
      ∃ (a b:ℝ)(e:BVSpace d),‖e‖=1 ∧ a≤b ∧
       ∀ᵐ y ∂volume.restrict (ball (0:BVSpace d) 1),w y=(if y∈highHalf 0 e then b else a):=by
  let D:=ball (0:BVSpace d) 1
  let μ:=volume.restrict D
  have hPos:0<volume D:=measure_ball_pos volume _ (by norm_num)
  letI:NeBot (ae μ):=ae_restrict_neBot.mpr hPos.ne'
  unfold CompatibleLevels at hW
  by_cases h:∃ i e he,m i=LevelShape.half e he
  · obtain ⟨i0,e,he,h0⟩:=h
    have hNormals(i:ι)(f:BVSpace d)(hf:‖f‖=1)(hi:m i=LevelShape.half f hf):f=e:=by
      rcases le_total (t i) (t i0) with hh|hh
      · have H:=hOrder i i0 hh
        rw [hi,h0] at H
        exact (halfspace_model_order_normal he hf H).symm
      · have H:=hOrder i0 i hh
        rw [hi,h0] at H
        exact halfspace_model_order_normal hf he H
    have hSame(y z:BVSpace d) (hYZ:y∈highHalf (0:BVSpace d) e↔z∈highHalf (0:BVSpace d) e):
        ∀ i,levelShapeFun (m i) y=levelShapeFun (m i) z:=by
      intro i
      cases hi:m i with
      | zero=>rfl
      | one=>rfl
      | half f hf=>
        have hf':f=e:=hNormals i f hf hi
        subst f
        change setIndicator (highHalf 0 e) y=setIndicator (highHalf 0 e) z
        unfold setIndicator
        by_cases hy:y∈highHalf (0:BVSpace d) e
        · simp [hy,hYZ.mp hy]
        · have hz:z∉highHalf (0:BVSpace d) e:=fun hz=>hy (hYZ.mpr hz)
          simp [hy,hz]
    let A:=ball ((0:BVSpace d)-(1/2:ℝ)•e) (1/4)
    let B:=ball ((0:BVSpace d)+(1/2:ℝ)•e) (1/4)
    have hA:A⊆D∩(highHalf 0 e)ᶜ:=low_subball 0 e he (by norm_num:0<(1:ℝ))
    have hB:B⊆D∩highHalf 0 e:=high_subball 0 e he (by norm_num:0<(1:ℝ))
    haveI:NeBot (ae (volume.restrict A)):=ae_restrict_neBot.mpr (measure_ball_pos volume _ (by norm_num)).ne'
    haveI:NeBot (ae (volume.restrict B)):=ae_restrict_neBot.mpr (measure_ball_pos volume _ (by norm_num)).ne'
    have hWA:=ae_mono (Measure.restrict_mono (fun y hy=>(hA hy).1) (le_refl volume)) hW
    have hWB:=ae_mono (Measure.restrict_mono (fun y hy=>(hB hy).1) (le_refl volume)) hW
    obtain ⟨y,hyA,hy⟩:=((ae_restrict_mem (μ:=volume) (measurableSet_ball (x:=0-(1/2:ℝ)•e) (ε:=1/4))).and hWA).exists
    obtain ⟨z,hzB,hz⟩:=((ae_restrict_mem (μ:=volume) (measurableSet_ball (x:=0+(1/2:ℝ)•e) (ε:=1/4))).and hWB).exists
    have hyE:y∉highHalf (0:BVSpace d) e:=(hA hyA).2
    have hzE:z∈highHalf (0:BVSpace d) e:=(hB hzB).2
    have hy0:levelShapeFun (m i0) y=0:=by rw [h0];change setIndicator (highHalf 0 e) y=0;exact indicator_of_notMem hyE _
    have hz1:levelShapeFun (m i0) z=1:=by rw [h0];change setIndicator (highHalf 0 e) z=1;exact indicator_of_mem hzE _
    refine Or.inr ⟨w y,w z,e,he,((hy i0).1 hy0).trans ((hz i0).2 hz1),?_⟩
    filter_upwards [hW] with x hx
    by_cases hX:x∈highHalf (0:BVSpace d) e
    · rw [if_pos hX]
      exact compatible_points_eq hDense hx hz (hSame x z (iff_of_true hX hzE))
    · rw [if_neg hX]
      exact compatible_points_eq hDense hx hy (hSame x y (iff_of_false hX hyE))
  · have hConst(i:ι)(y z:BVSpace d):levelShapeFun (m i) y=levelShapeFun (m i) z:=by
      cases hi:m i with
      | zero=>rfl
      | one=>rfl
      | half e he=>exact (h ⟨i,e,he,hi⟩).elim
    obtain ⟨y,hy⟩:=hW.exists
    refine Or.inl ⟨w y,?_⟩
    filter_upwards [hW] with x hx
    exact compatible_points_eq hDense hx hy (fun i=>hConst i x y)

end
end R136
