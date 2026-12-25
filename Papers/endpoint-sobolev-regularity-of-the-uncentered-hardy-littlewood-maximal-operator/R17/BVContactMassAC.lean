import R17.BVOpenLocality
namespace R17
open MeasureTheory Set Metric Real Filter R136
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {d:ℕ}[Nonempty (Fin d)]

/-- Actual output mass which is Lebesgue absolutely continuous can
be paid by any other true BV mass on a measurable region of a.e.
pointwise contact. The comparator itself need not be absolutely
continuous. This is the measure form of the endpoint locality step. -/
theorem actualBV_ac_contact_mass_le {u w:X d→ℝ}
    (hu:LocallyIntegrable u volume)(hw:LocallyIntegrable w volume)
    (G:PolarGradient univ u)(H:PolarGradient univ w)(hG:G.mass≪volume)
    {A:Set (X d)}(hA:MeasurableSet A)
    (hContact:∀ᵐ x ∂(volume:Measure (X d)).restrict A,u x=w x):
    G.mass A≤H.mass A:=by
  let Bad:Set (X d):={x|x∈A ∧ ¬∃ L:ℝ,strongApproxValue u x L∧strongApproxValue w x L}
  have hb:volume Bad=0:=by
    have hNull:(volume:Measure (X d)).restrict A Bad=0:=by
      have hAll:∀ᵐ x ∂(volume:Measure (X d)).restrict A,x∉Bad:=by
        filter_upwards [ae_restrict_of_ae (actualStrongApprox_lebesgue_ae hu),
          ae_restrict_of_ae (actualStrongApprox_lebesgue_ae hw),hContact] with x hx hy he
        intro hb
        exact hb.2 ⟨u x,hx,he.symm ▸ hy⟩
      rw [ae_iff] at hAll
      simpa [Bad] using hAll
    have hE: (volume:Measure (X d)).restrict A Bad=volume Bad:=by
      rw [Measure.restrict_apply' hA,inter_eq_left.mpr (show Bad⊆A from fun _ h=>h.1)]
    rwa [hE] at hNull
  let Z:=toMeasurable volume Bad
  have hZ:MeasurableSet Z:=measurableSet_toMeasurable _ _
  have hZ0:volume Z=0:=by rw [measure_toMeasurable];exact hb
  let C:=A\Z
  have hC:MeasurableSet C:=hA.diff hZ
  have hCG: G.mass.restrict C=H.mass.restrict C:=actualBV_mass_eq_on_strongContact hu hw G H hC (fun x hx=>by
    by_cases h:∃L:ℝ,strongApproxValue u x L∧strongApproxValue w x L
    · exact h
    · exact (hx.2 (subset_toMeasurable volume Bad ⟨hx.1,h⟩)).elim)
  have hGC:G.mass A=G.mass C:=by
    have he:A=ᵐ[G.mass]C:=by
      have hz:∀ᵐ x ∂G.mass,x∉Z:=by
        rw [ae_iff]
        simpa only [not_not] using hG hZ0
      filter_upwards [hz] with x hx
      apply propext
      change x∈A ↔ x∈C
      simp [C,hx]
    exact measure_congr he
  have hH:G.mass C=H.mass C:=by
    simpa only [Measure.restrict_apply_univ] using congrArg (fun μ:Measure (X d)=>μ univ) hCG
  exact hGC.le.trans (hH.le.trans (measure_mono diff_subset))

end
end R17
