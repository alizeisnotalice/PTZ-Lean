import R411.MainActualAssembly
namespace R411
open Set
noncomputable section
set_option maxHeartbeats 1000000

/-- The original common geometry hypothesis supplies the Mikhlin
triangulation as well. There is no independent duplicate external
assumption: the stored simplex index for a nonempty configuration
forces S>0. -/
theorem actualMikhlinGeometricDensity_of_smooth {d : ℕ}
    (h : ActualSmoothGeometricDensity d) : ActualMikhlinGeometricDensity d := by
  obtain ⟨b,bcap,S,B,F,Ccross,hb,hcap,hC,hG⟩ := h
  have hS : 0<S := by
    have H := hG (Q:=PUnit) (1:ℝ) le_rfl (by simp) (fun _=>0) (by intro a j; simp)
    by_contra! h0
    have hE : {z : PUnit→DVec d | (∀ a j,|z a j|≤2) ∧ Nonempty (ActualSmoothTreeGeometry d b bcap S B F Ccross 1 PUnit z)}=∅ := by
      ext z
      constructor
      · rintro ⟨_,⟨T⟩⟩
        have hFin := (T.D.tri PUnit.unit 0).isLt
        omega
      · simp
    rw [hE,closure_empty] at H
    exact H
  refine ⟨b,bcap,S,B,Ccross,hb,hcap,hS,hC,?_⟩
  intro Q instQ q hq hc y hy
  apply closure_mono _ (hG q hq hc y hy)
  intro z hz
  exact ⟨(Classical.choice hz.2).D⟩

end
end R411
