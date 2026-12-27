import Caloric.ActualReleaseAttempt
import Caloric.ActualFreeReturnTail
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! Actual label-specific first-hit law is dominated by the free return
law to that endpoint: any path exiting the static pair at that endpoint
has exactly the same first time as its free return to the endpoint. This
is true for actual Borel times, not merely comparison of total masses. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real
set_option maxHeartbeats 600000

lemma staticPairTime_le_pointReturn {a b y:ℝ} (hy:y=a∨y=b) (z:SpaceTime 1) (p:SpatialPath 1) :
    staticPairTime a b z p≤pointReturnTime (lineSpaceTime y).1 z p := by
  apply actual_exitTime_domain_mono (staticPairDomain_open a b) (pointReturnDomain_open _) _ z p
  intro w hw he
  have hh := congrArg (fun v:Spatial 1=>v 0) he
  rw [lineSpaceTime_coord] at hh
  rcases hy with h|h
  · exact hw.1 (hh.trans h)
  · exact hw.2 (hh.trans h)

lemma staticPairTime_eq_pointReturn_of_label {a b y:ℝ} (hy:y=a∨y=b)
    {z:SpaceTime 1} {p:SpatialPath 1} (hT:staticPairTime a b z p≠⊤)
    (hEnd:staticPairEnd a b z p=y) :
    staticPairTime a b z p=pointReturnTime (lineSpaceTime y).1 z p := by
  apply le_antisymm (staticPairTime_le_pointReturn hy z p)
  have hHit : (staticPairTime a b z p).toNNReal∈hitTimes .forward (pointReturnDomain (lineSpaceTime y).1) z p := by
    unfold hitTimes pointReturnDomain
    simp only [mem_setOf_eq,not_not]
    ext i
    have hi:i=0:=Subsingleton.elim _ _
    subst i
    change staticPairEnd a b z p=(lineSpaceTime y).1 0
    rw [lineSpaceTime_coord,hEnd]
  have h := (exitTime_le_iff_hit (pointReturnDomain_open (lineSpaceTime y).1) z p
    (staticPairTime a b z p).toNNReal).2 ⟨_,le_rfl,hHit⟩
  rw [ENNReal.coe_toNNReal hT] at h
  exact h

theorem actual_static_label_measure_le_free {a b y:ℝ} (hy:y=a∨y=b) (z:SpaceTime 1) :
    staticPairLaw a b y z≤pointTimeLaw (lineSpaceTime y).1 z := by
  let P:=wienerMeasure 1
  let T:SpatialPath 1→ℝ≥0∞:=staticPairTime a b z
  let U:SpatialPath 1→ℝ≥0∞:=pointReturnTime (lineSpaceTime y).1 z
  let X:SpatialPath 1→ℝ:=staticPairEnd a b z
  let A:Set (SpatialPath 1):={p|T p≠⊤∧X p=y}
  let B:Set (SpatialPath 1):={p|U p≠⊤}
  let Tf:SpatialPath 1→ℝ:=fun p=>(T p).toReal
  let Uf:SpatialPath 1→ℝ:=fun p=>(U p).toReal
  have hT:Measurable T:=exitTime_measurable (staticPairDomain_open a b) z
  have hU:Measurable U:=exitTime_measurable (pointReturnDomain_open (lineSpaceTime y).1) z
  have hTf:Measurable Tf:=ENNReal.measurable_toReal.comp hT
  have hUf:Measurable Uf:=ENNReal.measurable_toReal.comp hU
  change Measure.map Tf (P.restrict A)≤Measure.map Uf (P.restrict B)
  apply Measure.le_iff.mpr
  intro S hS
  rw [Measure.map_apply hTf hS,Measure.map_apply hUf hS,
    Measure.restrict_apply (hTf hS),Measure.restrict_apply (hUf hS)]
  apply measure_mono
  intro p hp
  change (T p).toReal∈S∧T p≠⊤∧X p=y at hp
  change (U p).toReal∈S∧U p≠⊤
  have he:T p=U p:=staticPairTime_eq_pointReturn_of_label hy hp.2.1 hp.2.2
  exact ⟨he ▸ hp.1,he ▸ hp.2.1⟩

lemma actual_line_point_density {z y:ℝ} (h:z≠y) :
    pointTimeLaw (lineSpaceTime y).1 (lineSpaceTime z)=
      volume.withDensity (fun r=>ENNReal.ofReal (rayDensity |z-y| r)) := by
  rcases lt_or_gt_of_ne h with hz|hz
  · have h1 : (lineSpaceTime z).1 0<(lineSpaceTime y).1 0 := by simpa [lineSpaceTime_coord] using hz
    rw [pointTimeLaw_left h1,lineSpaceTime_coord,lineSpaceTime_coord,abs_of_neg (sub_neg.2 hz)]
    rw [show -(z-y)=y-z by ring,actual_ray_hitting_density (wienerLaw_actual 1) (0:Fin 1) (sub_pos.2 hz)]
  · have h1 : (lineSpaceTime y).1 0<(lineSpaceTime z).1 0 := by simpa [lineSpaceTime_coord] using hz
    rw [pointTimeLaw_right h1,lineSpaceTime_coord,lineSpaceTime_coord,abs_of_pos (sub_pos.2 hz),
      actual_ray_hitting_density (wienerLaw_actual 1) (0:Fin 1) (sub_pos.2 hz)]

theorem actual_staticRight_density_le_ray {a b:ℝ} (hab:a<b) (z:ℝ) :
    ∀ᵐ r ∂volume,staticPairRightDensity a b (lineSpaceTime z) r≤ENNReal.ofReal (rayDensity |z-b| r) := by
  by_cases hza:z=a
  · subst z
    exact ae_of_all _ fun r=>by simp [staticPairRightDensity,lineSpaceTime_coord,hab.not_gt]
  by_cases hzb:z=b
  · subst z
    exact ae_of_all _ fun r=>by simp [staticPairRightDensity,lineSpaceTime_coord]
  have hN:(lineSpaceTime z).1 0≠a∧(lineSpaceTime z).1 0≠b := by simpa [lineSpaceTime_coord] using And.intro hza hzb
  let Q:ℝ→SpaceTime 1×ℝ:=fun r=>(lineSpaceTime z,r)
  have hQ:Measurable Q:=measurable_const.prodMk measurable_id
  let F:ℝ→ℝ≥0∞:=(fun p:SpaceTime 1×ℝ=>staticPairRightDensity a b p.1 p.2)∘Q
  have hF:Measurable F:=(staticPairRightDensity_measurable a b).comp hQ
  change F≤ᵐ[volume](fun r=>ENNReal.ofReal (rayDensity |z-b| r))
  apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite hF
  intro S hS _
  change (∫⁻r in S,staticPairRightDensity a b (lineSpaceTime z) r)≤
    ∫⁻r in S,ENNReal.ofReal (rayDensity |z-b| r)
  rw [←withDensity_apply _ hS,←withDensity_apply _ hS,staticPairRightDensity_actual hab hN,
    ←actual_line_point_density hzb]
  exact actual_static_label_measure_le_free (Or.inr rfl) _ S

theorem actual_staticLeft_density_le_ray {a b:ℝ} (hab:a<b) (z:ℝ) :
    ∀ᵐ r ∂volume,staticPairLeftDensity a b (lineSpaceTime z) r≤ENNReal.ofReal (rayDensity |z-a| r) := by
  by_cases hza:z=a
  · subst z
    exact ae_of_all _ fun r=>by simp [staticPairLeftDensity,lineSpaceTime_coord]
  by_cases hzb:z=b
  · subst z
    exact ae_of_all _ fun r=>by simp [staticPairLeftDensity,lineSpaceTime_coord,hab.not_gt]
  have hN:(lineSpaceTime z).1 0≠a∧(lineSpaceTime z).1 0≠b := by simpa [lineSpaceTime_coord] using And.intro hza hzb
  let Q:ℝ→SpaceTime 1×ℝ:=fun r=>(lineSpaceTime z,r)
  have hQ:Measurable Q:=measurable_const.prodMk measurable_id
  let F:ℝ→ℝ≥0∞:=(fun p:SpaceTime 1×ℝ=>staticPairLeftDensity a b p.1 p.2)∘Q
  have hF:Measurable F:=(staticPairLeftDensity_measurable a b).comp hQ
  change F≤ᵐ[volume](fun r=>ENNReal.ofReal (rayDensity |z-a| r))
  apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite hF
  intro S hS _
  change (∫⁻r in S,staticPairLeftDensity a b (lineSpaceTime z) r)≤
    ∫⁻r in S,ENNReal.ofReal (rayDensity |z-a| r)
  rw [←withDensity_apply _ hS,←withDensity_apply _ hS,staticPairLeftDensity_actual hab hN,
    ←actual_line_point_density hza]
  exact actual_static_label_measure_le_free (Or.inl rfl) _ S

end Caloric.Actual
