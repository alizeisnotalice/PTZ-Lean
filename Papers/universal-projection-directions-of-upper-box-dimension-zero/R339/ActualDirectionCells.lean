import R339.ExternalCSWZInput
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 3000000

lemma actual_digit_support_unit {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n)(hn0:0<n 0):
    digitSupport (D:=D) b n⊆unitCube D:=by
  rintro x ⟨ω,rfl⟩ i
  exact ⟨(digitPoint_unit hb n hn hn0 ω i).1.le,(digitPoint_unit hb n hn hn0 ω i).2.le⟩
lemma actual_digitLaw_unit_full {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n)(hn0:0<n 0):
    digitLaw (D:=D) b n (unitCube D)ᶜ=0:=by
  haveI:=digitLaw_probability (D:=D) hb n hn
  have hNull:digitLaw (D:=D) b n (digitSupport b n)ᶜ=0:=by
    rw [measure_compl (digitSupport_compact hb n hn).measurableSet (by simp),measure_univ,digitSupport_full hb n hn,tsub_self]
  exact measure_mono_null (compl_subset_compl.mpr (actual_digit_support_unit hb n hn hn0)) hNull

lemma baseCell_subset_unit {D b N:ℕ}(hb:4≤b){u:Fin D→ℕ}
    (hWitness:∃x∈baseCell b N u,∀i,x i<1):
    baseCell b N u⊆unitCube D:=by
  obtain ⟨x,hx,hxu⟩:=hWitness
  intro y hy i
  refine ⟨(mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (baseInv_pos hb).le _)).trans (hy i).1,?_⟩
  have h0:(u i:ℝ)*(baseInv b)^N<1:=(hx i).1.trans_lt (hxu i)
  have hbR:0<(b:ℝ):=by exact_mod_cast (show 0<b by omega)
  have hQ:(baseInv b)^N=((b:ℝ)^N)⁻¹:=by unfold baseInv;rw [inv_pow]
  have hNat:u i<b^N:=by
    rw [hQ,←div_eq_mul_inv,div_lt_one (pow_pos hbR _)] at h0
    exact_mod_cast h0
  have hCast:(u i:ℝ)+1≤(b:ℝ)^N:=by exact_mod_cast hNat
  have H:=mul_le_mul_of_nonneg_right hCast (pow_nonneg (baseInv_pos hb).le N)
  rw [hQ,mul_inv_cancel₀ (pow_pos hbR N).ne'] at H
  exact (hy i).2.le.trans (by rwa [hQ])

lemma baseFamily_unit {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n)(hn0:0<n 0)(N:ℕ):
    cellUnion b N (baseFamily (D:=D) b n hn N)⊆unitCube D:=by
  intro x hx
  obtain ⟨u,hu⟩:=mem_iUnion.mp hx
  obtain ⟨huF,hux⟩:=mem_iUnion.mp hu
  obtain ⟨w,hw,he⟩:=Finset.mem_image.mp huF
  have H:=digitPoint_mem_baseCell hb n hn N (pathExtend w)
  rw [he] at H
  exact baseCell_subset_unit hb ⟨digitPoint b n (pathExtend w),H,fun i=>(digitPoint_unit hb n hn hn0 _ _).2⟩ hux

lemma actual_positiveCell_nonempty {D b:ℕ}(hb:5≤b)(n:ℕ→ℕ)(hn:StrictMono n)(N:ℕ)(U:Set (Param D))
    (hU:0<digitLaw b n U):
    (positiveCells b n hn N U).Nonempty:=by
  have H:=actual_positive_cells_mass hb n hn N U
  by_contra h
  have he:positiveCells b n hn N U=∅:=Finset.not_nonempty_iff_eq_empty.mp h
  rw [he] at H
  simp [cellUnion] at H
  exact hU.not_le H.le
end
end R339.Actual
