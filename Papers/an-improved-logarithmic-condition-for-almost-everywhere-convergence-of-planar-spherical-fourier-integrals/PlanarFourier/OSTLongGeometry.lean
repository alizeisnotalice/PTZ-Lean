import PlanarFourier.OSTShortL1
namespace PlanarFourier.OST
open MeasureTheory Set Finset
open scoped Classical ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 2200000

inductive TreeMode where
  | lacunary | overlapLeft | overlapRight
deriving DecidableEq

def modeContains {ρ:TreeClass}(mode:TreeMode)(P:MultiTile ρ)(T:TreeTop):Prop:=
  match mode with
  | .lacunary => ¬lOverlaps P T
  | .overlapLeft => lOverlaps P T ∧ T.freq≤P.lowerCell.lo
  | .overlapRight => lOverlaps P T ∧ P.lowerCell.lo<T.freq

def modeTiles {ρ:TreeClass}(mode:TreeMode)(B:Finset (MultiTile ρ))(T:TreeTop):Finset (MultiTile ρ):=
  B.filter (fun P=>modeContains mode P T)

def longTiles {ρ:TreeClass}(B:Finset (MultiTile ρ))(J:Dyadic):Finset (MultiTile ρ):=
  B.filter (fun P=>J.scale+7<P.time.scale)

def longLowerUnion {ρ:TreeClass}(B:Finset (MultiTile ρ))(J:Dyadic):Set ℝ:=
  ⋃P∈longTiles B J,P.lowerBand

lemma lowerBand_bounds {ρ:TreeClass}(P:MultiTile ρ):
    P.lowerBand=Ico (P.lowerCenter-P.freq.len/2) (P.lowerCenter+P.freq.len/2):=
  (singletonTop_band P).symm.trans (by unfold TreeTop.band;rw [singletonTop_rad];rfl)

lemma lower_lo_eq {ρ:TreeClass}(P:MultiTile ρ):
    P.lowerCell.lo=P.lowerCenter-P.freq.len/2:=by
  unfold MultiTile.lowerCenter Dyadic.center
  rw [show P.lowerCell.len=P.freq.len from Dyadic.translate_len _ _];ring

lemma mode_lacunary_freq {ρ:TreeClass}{P:MultiTile ρ}{T:TreeTop}
    (hP:treeMember P T)(hm:modeContains .lacunary P T):P.lowerCenter+P.freq.len≤T.freq:=by
  have h:=hP.2 T.freq_mem_band
  change P.lowerCenter-P.freq.len≤T.freq∧T.freq<P.freq.center+P.freq.len at h
  change ¬T.freq∈P.lowerDouble at hm
  rw [P.lowerDouble_eq] at hm
  by_contra hn
  exact hm ⟨h.1,lt_of_not_ge hn⟩

lemma mode_overlap_freq {ρ:TreeClass}{P:MultiTile ρ}{T:TreeTop}
    (hm:lOverlaps P T):P.lowerCenter-P.freq.len≤T.freq∧T.freq<P.lowerCenter+P.freq.len:=by
  simpa [lOverlaps,P.lowerDouble_eq] using hm

lemma long_wave_width {ρ:TreeClass}{P:MultiTile ρ}{J:Dyadic}(hP:J.scale+7<P.time.scale):
    P.freq.len≤1/(256*J.len):=by
  have H:256*J.len≤P.time.len:=by
    have h:(2:ℝ)^(J.scale+8)≤ (2:ℝ)^P.time.scale:=
      (zpow_le_zpow_iff_right₀ (by norm_num:(1:ℝ)<2)).mpr (by omega)
    rw [zpow_add₀ (by norm_num:(2:ℝ)≠0),show (2:ℝ)^(8:ℤ)=256 by norm_num] at h
    simpa [Dyadic.len,mul_comm] using h
  rw [P.freq_len]
  apply one_div_le_one_div_of_le (by (have hpos0:=J.len_pos; positivity))
  linarith [P.time.len_pos]

lemma lowerBand_near_top {ρ:TreeClass}{P:MultiTile ρ}{T:TreeTop}
    (hP:treeMember P T){u:ℝ}(hu:u∈P.lowerBand):
    T.freq-6*P.freq.len≤u∧u<T.freq+6*P.freq.len:=by
  have hs:=hP.2 T.freq_mem_band
  change P.lowerCenter-P.freq.len≤T.freq∧T.freq<P.freq.center+P.freq.len at hs
  rw [lowerBand_bounds] at hu
  have hM:(classM ρ:ℝ)≤3:=by exact_mod_cast (classM_bounds ρ).2
  have hMo:(1:ℝ)≤classM ρ:=by exact_mod_cast (classM_bounds ρ).1
  have hEq:=P.lowerCenter_eq
  constructor
  · nlinarith [hu.1,hu.2,hs.1,hs.2,hEq,P.freq.len_pos,mul_nonneg (sub_nonneg.mpr hM) P.freq.len_pos.le]
  · linarith [hu.2,hs.1,P.freq.len_pos]

lemma longLower_local {ρ:TreeClass}{B:Finset (MultiTile ρ)}{J:Dyadic}{T:TreeTop}
    (mode:TreeMode)(hT:∀P∈B,treeMember P T)(hm:∀P∈B,modeContains mode P T):
    ∀u∈longLowerUnion B J,
      (match mode with
       | .lacunary => T.freq-6/(256*J.len)≤u∧u<T.freq
       | .overlapLeft => T.freq≤u∧u<T.freq+6/(256*J.len)
       | .overlapRight=> T.freq-6/(256*J.len)≤u∧u<T.freq+6/(256*J.len)):=by
  intro u hu
  simp only [longLowerUnion,Set.mem_iUnion] at hu
  obtain ⟨P,hP,hu⟩:=hu
  have hp:= (mem_filter.mp hP).1
  have hW:=long_wave_width (mem_filter.mp hP).2
  have H:=lowerBand_near_top (hT P hp) hu
  have hM:=hm P hp
  have hB:6*P.freq.len≤6/(256*J.len):= (mul_le_mul_of_nonneg_left hW (by norm_num:0≤(6:ℝ))).trans_eq (by ring)
  cases mode with
  | lacunary =>
      have hLac:=mode_lacunary_freq (hT P hp) hM
      rw [lowerBand_bounds] at hu
      exact ⟨by linarith [H.1,hB],by linarith [hu.2,hLac,P.freq.len_pos]⟩
  | overlapLeft =>
      change lOverlaps P T∧T.freq≤P.lowerCell.lo at hM
      have hh:=hu.1
      exact ⟨hM.2.trans hh,by linarith [H.2,hB]⟩
  | overlapRight=>exact ⟨by linarith [H.1,hB],by linarith [H.2,hB]⟩

lemma gridWitness_len {ρ:TreeClass}{J:Dyadic}
    {P:MultiTile ρ}(hP:P.time.cell⊆J.parent.dilate 3):P.time.len≤4*J.len:=by
  have hb:=ico_subset_bounds P.time.lo_lt_hi hP
  change J.parent.center-3*J.parent.len/2≤P.time.lo∧P.time.hi≤J.parent.center+3*J.parent.len/2 at hb
  rw [P.time.hi_eq_lo_add] at hb
  have h6:P.time.len≤6*J.len:=by
    have h:=J.len_parent
    linarith [hb.1,hb.2]
  by_contra hn
  have hpow:(2:ℝ)^(J.scale+2)<(2:ℝ)^P.time.scale:=by
    rw [zpow_add₀ (by norm_num:(2:ℝ)≠0),show (2:ℝ)^(2:ℤ)=4 by norm_num]
    simpa [Dyadic.len,mul_comm] using lt_of_not_ge hn
  have hs:J.scale+3≤P.time.scale:=by
    have H: J.scale+2<P.time.scale:=(zpow_lt_zpow_iff_right₀ (by norm_num:(1:ℝ)<2)).mp hpow
    omega
  have h8:8*J.len≤P.time.len:=by
    have H: (2:ℝ)^(J.scale+3)≤ (2:ℝ)^P.time.scale:=(zpow_le_zpow_iff_right₀ (by norm_num:(1:ℝ)<2)).mpr hs
    rw [zpow_add₀ (by norm_num:(2:ℝ)≠0),show (2:ℝ)^(3:ℤ)=8 by norm_num] at H
    simpa [Dyadic.len,mul_comm] using H
  linarith [J.len_pos]

/-- An actual witness interval is chosen among ancestors of the
maximality witness rather than assumed to exist. -/
lemma localLong_witness_time {ρ:TreeClass}{B:Finset (MultiTile ρ)}{J:Dyadic}{T:TreeTop}
    (hJ:localGridCell B J)(hT:∀P∈B,treeMember P T)(hl:(longTiles B J).Nonempty):
    ∃P∈B,∃U:Dyadic,
      P.time.cell⊆U.cell∧U.cell⊆T.time.cell∧J.len≤U.len∧U.len≤4*J.len∧
      ∀x∈J.cell,|x-U.center|≤8*U.len:=by
  obtain ⟨P,hP,hPnear⟩:=localGrid_witness hJ
  have hPL:=gridWitness_len hPnear
  have hsP:P.time.scale≤J.scale+2:=by
    apply (zpow_le_zpow_iff_right₀ (by norm_num:(1:ℝ)<2)).mp
    rw [zpow_add₀ (by norm_num:(2:ℝ)≠0),show (2:ℝ)^(2:ℤ)=4 by norm_num]
    simpa [Dyadic.len,mul_comm] using hPL
  obtain ⟨Q,hQ⟩:=hl
  have hQscale:Q.time.scale≤T.time.scale:=
    Dyadic.scale_le_of_subset (hT Q (mem_filter.mp hQ).1).1
  have hTJ:J.scale+2≤T.time.scale:=by linarith [(mem_filter.mp hQ).2,hQscale]
  let k:=max J.scale P.time.scale
  let n:ℕ:=(k-P.time.scale).toNat
  let U:=P.time.ancestor n
  have hn:(n:ℤ)=k-P.time.scale:=Int.toNat_of_nonneg (sub_nonneg.mpr (le_max_right ..))
  have hU:U.scale=k:=by rw [Dyadic.ancestor_scale,hn];ring
  have hsub:P.time.cell⊆U.cell:=P.time.subset_ancestor n
  have hUT:U.cell⊆T.time.cell:=by
    apply Dyadic.subset_of_nondisjoint_scale_le
    · rw [hU];exact max_le (by linarith) (Dyadic.scale_le_of_subset (hT P hP).1)
    · obtain ⟨y,hy⟩:=P.time.cell_nonempty
      exact ⟨y,hsub hy,(hT P hP).1 hy⟩
  have hUJ:J.len≤U.len:=(zpow_le_zpow_iff_right₀ (by norm_num:(1:ℝ)<2)).mpr (by rw [hU];exact le_max_left ..)
  have hU4:U.len≤4*J.len:=by
    have H:(2:ℝ)^U.scale≤ (2:ℝ)^(J.scale+2):=
      (zpow_le_zpow_iff_right₀ (by norm_num:(1:ℝ)<2)).mpr (by rw [hU];exact max_le (by linarith) hsP)
    rw [zpow_add₀ (by norm_num:(2:ℝ)≠0),show (2:ℝ)^(2:ℤ)=4 by norm_num] at H
    simpa [Dyadic.len,mul_comm] using H
  refine ⟨P,hP,U,hsub,hUT,hUJ,hU4,?_⟩
  intro x hx
  obtain ⟨z,hz⟩:=P.time.cell_nonempty
  have hzU:=hsub hz
  have hzJ:=hPnear hz
  have hxJ:=J.subset_parent hx
  have hz0:|z-U.center|≤U.len/2:=by
    change U.lo≤z∧z<U.hi at hzU
    rw [U.hi_eq_lo_add] at hzU
    unfold Dyadic.center
    exact abs_le.mpr ⟨by linarith [hzU.1],by linarith [hzU.2]⟩
  have hx0:|x-z|≤4*J.len:=by
    have h:=J.len_parent
    change J.parent.center-3*J.parent.len/2≤z∧z<J.parent.center+3*J.parent.len/2 at hzJ
    change J.parent.lo≤x∧x<J.parent.hi at hxJ
    rw [J.parent.hi_eq_lo_add] at hxJ
    unfold Dyadic.center at hzJ
    exact abs_le.mpr ⟨by linarith [hzJ.1,hzJ.2,hxJ.1,hxJ.2],by linarith [hzJ.1,hzJ.2,hxJ.1,hxJ.2]⟩
  have H:=abs_add (x-z) (z-U.center)
  rw [show x-z+(z-U.center)=x-U.center by ring] at H
  linarith [U.len_pos]

end
end PlanarFourier.OST
