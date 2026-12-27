import Caloric.ActualJWConformalComparison
import Caloric.ActualJWInfinitySupport

/-! Full PWB covariance under inversion when both charts are bounded
and their closures avoid the singularity. All boundary filters are
actual transported filters, with no removability assumption.
Source-only. -/
noncomputable section
open scoped Topology ENNReal NNReal MeasureTheory
namespace Caloric.Actual
open Set Filter Metric Complex MeasureTheory
set_option maxHeartbeats 1200000

theorem jw_inverse_eq_image {D:Set ℂ}(h0:0∉D):
    jwPuncturedInverse D=(Inv.inv:ℂ→ℂ) '' D:=by
  rw [jw_complex_inv_image_eq_preimage]
  ext z
  change (z≠0∧z⁻¹∈D)↔z⁻¹∈D
  exact ⟨And.right,fun hz=>⟨fun he=>h0 (by simpa [he] using hz),hz⟩⟩

theorem jw_inverse_closure {D:Set ℂ}
    (hB:Bornology.IsBounded D)(h0:0∉closure D):
    closure (jwPuncturedInverse D)=(Inv.inv:ℂ→ℂ) '' closure D:=by
  have hz:0∉D:=fun h=>h0 (subset_closure h)
  rw [jw_inverse_eq_image hz]
  apply Subset.antisymm
  · exact closure_minimal (image_mono subset_closure)
      (jw_inverse_compact hB.isCompact_closure h0).isClosed
  · rintro w ⟨z,hz,rfl⟩
    exact mem_closure_image (continuousAt_inv₀ (fun h=>h0 (h ▸ hz))) hz

theorem jw_inverse_closure_avoids_zero {D:Set ℂ}
    (hB:Bornology.IsBounded D)(h0:0∉closure D):
    0∉closure (jwPuncturedInverse D):=by
  rw [jw_inverse_closure hB h0]
  rintro ⟨z,hz,hEq⟩
  exact inv_ne_zero (fun h=>h0 (h ▸ hz)) hEq

theorem jw_inverse_open {D:Set ℂ}(hD:IsOpen D):
    IsOpen (jwPuncturedInverse D):=by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  exact inter_mem (isOpen_compl_singleton.mem_nhds hz.1)
    ((continuousAt_inv₀ hz.1).preimage_mem_nhds (hD.mem_nhds hz.2))

theorem jw_inverse_bounded {D:Set ℂ}
    (hB:Bornology.IsBounded D)(h0:0∉closure D):
    Bornology.IsBounded (jwPuncturedInverse D):=by
  have hClosed:=jw_inverse_compact hB.isCompact_closure h0
  rw [←jw_inverse_closure hB h0] at hClosed
  exact hClosed.isBounded.subset subset_closure

theorem jw_inverse_frontier {D:Set ℂ}(hD:IsOpen D)
    (hB:Bornology.IsBounded D)(h0:0∉closure D):
    frontier (jwPuncturedInverse D)=(Inv.inv:ℂ→ℂ) '' frontier D:=by
  have hz:0∉D:=fun h=>h0 (subset_closure h)
  rw [frontier,(jw_inverse_open hD).interior_eq,jw_inverse_closure hB h0,
    jw_inverse_eq_image hz,frontier,hD.interior_eq]
  exact (Set.image_sdiff (inv_injective : Function.Injective (Inv.inv:ℂ→ℂ)) _ _).symm

/-- Pull back the complete actual upper class, including all boundary
liminf tests, through the true nonsingular inversion of the closures. -/
theorem jw_inverse_upper_class {D:Set ℂ}(hD:IsOpen D)
    (hB:Bornology.IsBounded D)(h0:0∉closure D){f:ℂ→ℝ}{v:ℂ→EReal}
    (hV:complexUpperClass D f v):
    complexUpperClass (jwPuncturedInverse D) (f∘Inv.inv) (v∘Inv.inv):=by
  obtain ⟨hLS,hCmp,hLow⟩:=jw_inverse_upper_local hV
  refine ⟨hLS,hCmp,hLow,?_⟩
  intro e he ε hε
  have he0:e≠0:=fun h=>jw_inverse_closure_avoids_zero hB h0 (h ▸ frontier_subset_closure he)
  have heD:e⁻¹∈frontier D:=by
    rw [jw_inverse_frontier hD hB h0] at he
    rwa [jw_complex_inv_image_eq_preimage] at he
  have hLim:Tendsto (Inv.inv:ℂ→ℂ) (𝓝[jwPuncturedInverse D] e) (𝓝[D] e⁻¹):=
    (continuousAt_inv₀ he0).continuousWithinAt.tendsto_nhdsWithin (fun _ h=>h.2)
  exact hLim.eventually (hV.2.2.2 _ heD ε hε)

theorem jw_inverse_upper_class_iff {D:Set ℂ}(hD:IsOpen D)
    (hB:Bornology.IsBounded D)(h0:0∉closure D){f:ℂ→ℝ}{v:ℂ→EReal}:
    complexUpperClass D f v↔complexUpperClass (jwPuncturedInverse D) (f∘Inv.inv) (v∘Inv.inv):=by
  refine ⟨jw_inverse_upper_class hD hB h0,?_⟩
  intro hv
  have hV:=jw_inverse_upper_class (jw_inverse_open hD) (jw_inverse_bounded hB h0)
    (jw_inverse_closure_avoids_zero hB h0) hv
  have hSet:jwPuncturedInverse (jwPuncturedInverse D)=D:=by
    ext z
    change (z≠0∧z⁻¹≠0∧(z⁻¹)⁻¹∈D)↔z∈D
    rw [inv_inv]
    exact ⟨fun h=>h.2.2, fun hz=>by
      have hn:z≠0:=fun h=>h0 (h ▸ subset_closure hz)
      exact ⟨hn,inv_ne_zero hn,hz⟩⟩
  have hFun:(f∘Inv.inv)∘Inv.inv=f:=by funext z;simp
  have hVFun:(v∘Inv.inv)∘Inv.inv=v:=by funext z;simp
  rwa [hSet,hFun,hVFun] at hV

theorem jwPerronUpper_inversion {D:Set ℂ}(hD:IsOpen D)
    (hB:Bornology.IsBounded D)(h0:0∉closure D)(f:ℂ→ℝ)(z:ℂ):
    complexPerronUpper D f z=
      complexPerronUpper (jwPuncturedInverse D) (f∘Inv.inv) z⁻¹:=by
  unfold complexPerronUpper
  congr 1
  ext a
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨v∘Inv.inv,(jw_inverse_upper_class_iff hD hB h0).mp hv,by simp⟩
  · rintro ⟨w,hw,rfl⟩
    let v:=w∘Inv.inv
    have he:v∘Inv.inv=w:=by funext x; simp [v]
    exact ⟨v,(jw_inverse_upper_class_iff hD hB h0).mpr (he.symm ▸ hw),rfl⟩

end Caloric.Actual
