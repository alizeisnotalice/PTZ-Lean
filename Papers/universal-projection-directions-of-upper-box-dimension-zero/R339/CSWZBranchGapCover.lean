import R339.CSWZBranchContact
namespace R339.CSWZ
open Set MeasureTheory Filter Metric Finset
open scoped Topology Classical BigOperators ENNReal NNReal
noncomputable section
set_option maxHeartbeats 4000000

def gapOpenUnion (L:Finset (ℝ×ℝ)):Set ℝ:=⋃p∈L,Ioo p.1 p.2
def gapClosedUnion (L:Finset (ℝ×ℝ)):Set ℝ:=⋃p∈L,Icc p.1 p.2

lemma gapOpenUnion_meas (L:Finset (ℝ×ℝ)):MeasurableSet (gapOpenUnion L):=by
  unfold gapOpenUnion
  exact Finset.measurableSet_biUnion L fun p _=>measurableSet_Ioo

lemma gapClosedUnion_closed (L:Finset (ℝ×ℝ)):IsClosed (gapClosedUnion L):=by
  unfold gapClosedUnion
  exact L.finite_toSet.isClosed_biUnion fun p _=>isClosed_Icc

lemma gapUnion_subset (L:Finset (ℝ×ℝ)):gapOpenUnion L⊆gapClosedUnion L:=by
  intro x hx
  obtain ⟨p,hp,hx⟩:=Set.mem_iUnion₂.mp hx
  exact Set.mem_iUnion₂.mpr ⟨p,hp,Ioo_subset_Icc_self hx⟩

lemma branchGap_finite_cover {F:ℝ→ℝ}(hF:Continuous F){a:ℝ}(ha:a∈branchContact F)
    (eps:ℝ≥0∞)(he:eps≠0):
    ∃L:Finset (ℝ×ℝ),(∀p∈L,branchGap F p.1 p.2)∧
      (L: Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2)∧
      volume ((Icc a 1\branchContact F)\gapOpenUnion L) < eps:=by
  let E:=Icc a 1\branchContact F
  have hE:MeasurableSet E:=measurableSet_Icc.diff (branchContact_closed hF).measurableSet
  have hEf:volume E≠∞:=ne_top_of_le_ne_top (isCompact_Icc.measure_lt_top (μ:=volume)).ne (measure_mono diff_subset)
  obtain ⟨K,hKE,hK,hLoss⟩:=hE.exists_isCompact_diff_lt hEf he
  let J:Type:={p:ℝ×ℝ//branchGap F p.1 p.2}
  have hCov:K⊆⋃p:J,Ioo p.1.1 p.1.2:=by
    intro x hx
    have h:=hKE hx
    have hx0:x∈Icc (0:ℝ) 1:=⟨ha.1.1.trans h.1.1,h.1.2⟩
    have hax:a < x:=lt_of_le_of_ne h.1.1 (fun H=>h.2 (H▸ha))
    obtain ⟨b,c,hb,hc,hbx,hxc,hGap,hEq⟩:=branchContact_gap hF ha hax hx0 h.2
    exact Set.mem_iUnion.mpr ⟨⟨(b,c),hb,hc,hbx.trans hxc,hGap,hEq⟩,hbx,hxc⟩
  obtain ⟨L0,hL0⟩:=hK.elim_finite_subcover (fun p:J=>Ioo p.1.1 p.1.2) (fun _=>isOpen_Ioo) hCov
  let L:=L0.image Subtype.val
  have hL:∀p∈L,branchGap F p.1 p.2:=by
    intro p hp
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hp
    exact z.property
  refine ⟨L,hL,?_,?_⟩
  · intro p hp q hq hne
    apply Set.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨H1,H2⟩:=branchGap_equal_of_overlap (hL p hp) (hL q hq) hx hx'
    exact hne (Prod.ext H1 H2)
  · have hKL:K⊆gapOpenUnion L:=by
      intro x hx
      obtain ⟨z,hz,hzx⟩:=Set.mem_iUnion₂.mp (hL0 hx)
      exact Set.mem_iUnion₂.mpr ⟨z.1,Finset.mem_image_of_mem _ hz,hzx⟩
    exact (measure_mono (diff_subset_diff_right hKL)).trans_lt hLoss

lemma branchGap_contact_inter_closed_null {F:ℝ→ℝ}(L:Finset (ℝ×ℝ))
    (hL:∀p∈L,branchGap F p.1 p.2):
    volume (branchContact F∩gapClosedUnion L)=0:=by
  let E:=L.biUnion fun p=>{p.1,p.2}
  have hsub:branchContact F∩gapClosedUnion L⊆(E:Set ℝ):=by
    intro x hx
    obtain ⟨p,hp,hpx⟩:=Set.mem_iUnion₂.mp hx.2
    have H:=hL p hp
    have hxE:x=p.1∨x=p.2:=by
      by_contra! H'
      exact H.2.2.2.1 x ⟨lt_of_le_of_ne hpx.1 H'.1.symm,lt_of_le_of_ne hpx.2 H'.2⟩ hx.1
    exact Finset.mem_biUnion.mpr ⟨p,hp,by simpa using hxE⟩
  exact measure_mono_null hsub (E.finite_toSet.measure_zero volume)

/-- The future-minimum contact forces the lower derivative bound
from the actual one-sided difference quotient. -/
lemma branchContact_deriv_ge {f:ℝ→ℝ}{s x v:ℝ}(hx: x∈branchContact (fun y=>f y-s*y))
    (hx1:x < 1)(hd:HasDerivAt f v x):s ≤ v:=by
  have H:Tendsto (slope f x) (𝓝[>]x) (𝓝 v):=
    (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsGT_le_nhdsNE x)
  apply ge_of_tendsto H
  have h1:∀ᶠ y in 𝓝[>]x,y∈Ioo x 1:=Ioo_mem_nhdsGT hx1
  filter_upwards [h1] with y hy
  have hF:=hx.2 y ⟨hy.1.le,hy.2.le⟩
  rw [slope_def_field]
  apply (le_div_iff₀ (sub_pos.mpr hy.1)).mpr
  change f x-s*x ≤ f y-s*y at hF
  nlinarith only [hF]

end
end R339.CSWZ
