import PlanarFourier.OSTLongDensity
namespace PlanarFourier.OST
open MeasureTheory Set Finset Filter
open scoped Classical ENNReal BigOperators SchwartzMap
open Function
noncomputable section
set_option maxHeartbeats 2300000

def ActiveLongGrid {ρ:TreeClass}(B:Finset (MultiTile ρ)):Type:=
  {J:{J:Dyadic//localGridCell B J}//(longTiles B J.1).Nonempty}
instance {ρ:TreeClass}(B:Finset (MultiTile ρ)):Countable (ActiveLongGrid B):=
  inferInstanceAs (Countable {J:{J:Dyadic//localGridCell B J}//(longTiles B J.1).Nonempty})

lemma activeLongGrid_small {ρ:TreeClass}{B:Finset (MultiTile ρ)}{T:TreeTop}
    (hT:∀P∈B,treeMember P T)(J:ActiveLongGrid B):J.1.1.len≤T.len:=by
  obtain ⟨P,hP⟩:=J.2
  have hL:J.1.1.scale≤P.time.scale:=by linarith [(mem_filter.mp hP).2]
  exact ((zpow_le_zpow_iff_right₀ (by norm_num:(1:ℝ)<2)).mpr hL).trans
    (Dyadic.len_le_of_subset (hT P (mem_filter.mp hP).1).1)
lemma activeLongGrid_inside {ρ:TreeClass}{B:Finset (MultiTile ρ)}{T:TreeTop}
    (hT:∀P∈B,treeMember P T)(J:ActiveLongGrid B):J.1.1.cell⊆T.time.dilate 11:=by
  refine (localGrid_near_top J.1.2 hT).trans (localGrid_dilate_mono _ ?_)
  have H: J.1.1.len/T.len≤1:=(div_le_one₀ T.len_pos).mpr (activeLongGrid_small hT J)
  rw [mul_div_assoc]
  linarith

lemma longGrid_sum_restrict {ρ:TreeClass}{B:Finset (MultiTile ρ)}
    (f:{J:Dyadic//localGridCell B J}→ℝ≥0∞)
    (hz:∀J,¬ (longTiles B J.1).Nonempty→f J=0):
    ∑'J,f J=∑'J:ActiveLongGrid B,f J.1:=by
  symm
  apply tsum_subtype_eq_of_support_subset
  intro J hJ
  change (longTiles B J.1).Nonempty
  by_contra h
  exact hJ (hz J h)

lemma activeLongGrid_lintegral {ρ:TreeClass}{B:Finset (MultiTile ρ)}{T:TreeTop}
    (hT:∀P∈B,treeMember P T)(f:ℝ→ℝ≥0∞):
    (∑'J:ActiveLongGrid B,∫⁻x in J.1.1.cell,f x)≤
      ∫⁻x in T.time.dilate 11,f x:=by
  let U:=fun J:ActiveLongGrid B=>J.1.1.cell
  have hm:∀J,MeasurableSet (U J):=fun J=>J.1.1.cell_measurable
  have hdis:Pairwise (Disjoint on U):=fun I J h=>localGrid_disjoint I.1.2 J.1.2 (fun he=>h (Subtype.ext (Subtype.ext he)))
  rw [←lintegral_iUnion hm hdis]
  exact lintegral_mono_set (iUnion_subset (activeLongGrid_inside hT))

lemma activeLongGrid_mass {ρ:TreeClass}{B:Finset (MultiTile ρ)}{T:TreeTop}
    (hT:∀P∈B,treeMember P T):
    ∑'J:ActiveLongGrid B,ENNReal.ofReal J.1.1.len≤ENNReal.ofReal (11*T.len):=by
  have H:=activeLongGrid_lintegral hT (fun _=>1)
  simp_rw [lintegral_one,Measure.restrict_apply MeasurableSet.univ,univ_inter,Dyadic.cell_volume] at H
  refine H.trans_eq ?_
  rw [Dyadic.dilate,Real.volume_Ico];congr 1;change _=11*T.time.len;ring

end
end PlanarFourier.OST
