import PlanarFourier.OSTDensityEnergyDefs
namespace PlanarFourier.OST
open Set Finset MeasureTheory
open scoped Classical BigOperators
noncomputable section

def packetBand {ρ:TreeClass}(P:MultiTile ρ):Set ℝ:=P.freq.dilate (11/10)

lemma packetBand_bounds {ρ:TreeClass}{P:MultiTile ρ}{ξ:ℝ}(h:ξ∈packetBand P):
    P.freq.center-11/20*P.freq.len≤ξ∧ξ<P.freq.center+11/20*P.freq.len:=by
  change P.freq.center-(11/10)*P.freq.len/2≤ξ ∧
    ξ<P.freq.center+(11/10)*P.freq.len/2 at h
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

lemma overlap_freq_centers {ρ:TreeClass}{P Q:MultiTile ρ}
    (h:(packetBand P∩packetBand Q).Nonempty):
    |P.freq.center-Q.freq.center|≤11/20*(P.freq.len+Q.freq.len):=by
  obtain ⟨ξ,hP,hQ⟩:=h
  have hp:=packetBand_bounds hP
  have hq:=packetBand_bounds hQ
  rw [abs_le]
  constructor <;> linarith [hp.1,hp.2,hq.1,hq.2]

lemma smallFreq_of_time_lt {ρ:TreeClass}{P Q:MultiTile ρ}(h:Q.time.len<P.time.len):
    P.freq.len<Q.freq.len:=by
  rw [P.freq_len,Q.freq_len]
  exact one_div_lt_one_div_of_lt (mul_pos (by norm_num) Q.time.len_pos) (by linarith)

lemma time_lt_of_freq_lt {ρ:TreeClass}{P Q:MultiTile ρ}(h:P.freq.len<Q.freq.len):
    Q.time.len<P.time.len:=by
  by_contra! hn
  have hh:Q.freq.len≤P.freq.len:=by
    rw [P.freq_len,Q.freq_len]
    exact one_div_le_one_div_of_le (mul_pos (by norm_num) P.time.len_pos) (by linarith)
  exact (not_le_of_gt h) hh

lemma overlap_same_scale_freq_eq {ρ:TreeClass}{S:Finset (MultiTile ρ)}
    (hS:separated S){P Q:MultiTile ρ}(hP:P∈S)(hQ:Q∈S)
    (hT:P.time.len=Q.time.len)(hf:(packetBand P∩packetBand Q).Nonempty):
    P.freq=Q.freq:=by
  have he:P.freq.len=Q.freq.len:=by rw [P.freq_len,Q.freq_len,hT]
  apply (hS P hP Q hQ).2 he.symm
  obtain ⟨ξ,hp,hq⟩:=hf
  have hp':=packetBand_bounds hp
  have hq':=packetBand_bounds hq
  exact ⟨ξ,⟨by unfold Dyadic.dilate;constructor <;> linarith [hp'.1,hp'.2,P.freq.len_pos],
    by unfold Dyadic.dilate;constructor <;> linarith [hq'.1,hq'.2,Q.freq.len_pos]⟩⟩

lemma MultiTile.ext {ρ:TreeClass}{P Q:MultiTile ρ}(ht:P.time=Q.time)(hf:P.freq=Q.freq):P=Q:=by
  cases P;cases Q;simp only [MultiTile.mk.injEq] at *
  exact ⟨ht,hf⟩

lemma same_freq_time_disjoint {ρ:TreeClass}{P Q:MultiTile ρ}(hne:P≠Q)(he:P.freq=Q.freq):
    Disjoint P.time.cell Q.time.cell:=by
  have hs:P.time.scale=Q.time.scale:=by
    have hP:=P.scale_eq
    rw [he] at hP
    linarith [Q.scale_eq]
  have htime:P.time≠Q.time:=by
    intro hh
    exact hne (MultiTile.ext hh he)
  exact Dyadic.same_scale_disjoint hs htime

lemma overlapping_top_center_bounds {ρ:TreeClass}{P:MultiTile ρ}{T:TreeTop}
    (h:lOverlaps P T):
    P.freq.center-((classM ρ:ℝ)+2)*P.freq.len≤T.freq∧
    T.freq<P.freq.center-(classM ρ:ℝ)*P.freq.len:=by
  unfold lOverlaps at h
  rw [P.lowerDouble_eq,P.lowerCenter_eq] at h
  constructor <;> linarith [h.1,h.2]

/-- Strict top ordering for actual wavepacket-support-intersecting
multitiles of different scales. This is the crucial direction in
OST §4.3: larger physical time implies *larger* selected frequency. -/
theorem energy_top_priority {ρ:TreeClass}{S:Finset (MultiTile ρ)}(hS:separated S)
    {P Q:MultiTile ρ}{T U:TreeTop}(hP:P∈S)(hQ:Q∈S)
    (hT:lOverlaps P T)(hU:lOverlaps Q U)(hLt:Q.time.len<P.time.len)
    (hInter:(packetBand P∩packetBand Q).Nonempty): U.freq<T.freq:=by
  have hsmall:=smallFreq_of_time_lt hLt
  have hgap: P.freq.len≤(3/80:ℝ)*Q.freq.len:=(hS Q hQ P hP).1 hsmall
  have hp:=overlapping_top_center_bounds hT
  have hq:=overlapping_top_center_bounds hU
  have hh:=abs_le.mp (overlap_freq_centers hInter)
  have hm1:(1:ℝ)≤classM ρ:=by exact_mod_cast (classM_bounds ρ).1
  have hm3:(classM ρ:ℝ)≤3:=by exact_mod_cast (classM_bounds ρ).2
  nlinarith [hp.1,hq.2,hh.1,mul_nonneg (sub_nonneg.mpr hm3) P.freq.len_pos.le,
    mul_nonneg (sub_nonneg.mpr hm1) Q.freq.len_pos.le,Q.freq.len_pos]

/-- A smaller-time tile whose packet overlaps the packet of an
l-overlapping member lies frequency-wise in the larger tile's
selected top, so the earlier full-tree deletion removes it whenever
its time interval meets the earlier top. -/
theorem energy_band_containment {ρ:TreeClass}{S:Finset (MultiTile ρ)}(hS:separated S)
    {P Q:MultiTile ρ}{T:TreeTop}(hP:P∈S)(hQ:Q∈S)
    (hT:treeMember P T)(hO:lOverlaps P T)(hLt:Q.time.len<P.time.len)
    (hInter:(packetBand P∩packetBand Q).Nonempty):T.band⊆Q.middle:=by
  have hsmall:=smallFreq_of_time_lt hLt
  have hgap: P.freq.len≤(3/80:ℝ)*Q.freq.len:=(hS Q hQ P hP).1 hsmall
  have hp:=overlapping_top_center_bounds hO
  have hh:=abs_le.mp (overlap_freq_centers hInter)
  have hr:=tree_member_width hT
  have hm1:(1:ℝ)≤classM ρ:=by exact_mod_cast (classM_bounds ρ).1
  have hm3:(classM ρ:ℝ)≤3:=by exact_mod_cast (classM_bounds ρ).2
  apply ico_subset_of_bounds
  · rw [Q.lowerCenter_eq]
    nlinarith [hp.1,hh.1,mul_nonneg (sub_nonneg.mpr hm3) P.freq.len_pos.le,
      mul_nonneg (sub_nonneg.mpr hm1) Q.freq.len_pos.le,Q.freq.len_pos]
  · nlinarith [hp.2,hh.2,mul_nonneg (sub_nonneg.mpr hm1) P.freq.len_pos.le,Q.freq.len_pos]

lemma overlapping_tree_diffscale_disjoint {ρ:TreeClass}{S:Finset (MultiTile ρ)}
    (hS:separated S){P Q:MultiTile ρ}{T:TreeTop}
    (hP:P∈S)(hQ:Q∈S)(hOP:lOverlaps P T)(hOQ:lOverlaps Q T)(hLT:Q.time.len<P.time.len):
    Disjoint (packetBand P) (packetBand Q):=by
  apply Set.disjoint_left.mpr
  intro ξ hp hq
  exact (lt_irrefl T.freq) (energy_top_priority hS hP hQ hOP hOQ hLT ⟨ξ,hp,hq⟩)

/-- Actual strong disjointness after maximal-frequency greedy
selection. Later surviving tiles cannot meet the earlier top when
the supports overlap and later time is smaller. -/
theorem energy_cross_disjoint {ρ:TreeClass}{S:Finset (MultiTile ρ)}
    (hS:separated S){P Q:MultiTile ρ}{T U:TreeTop}
    (hP:P∈S)(hQ:Q∈S)(hPT:treeMember P T)(hOP:lOverlaps P T)(hOQ:lOverlaps Q U)
    (hLt:Q.time.len<P.time.len)(hInter:(packetBand P∩packetBand Q).Nonempty)
    (hdel:¬treeMember Q T):
    Disjoint Q.time.cell T.time.cell:=by
  apply Set.disjoint_left.mpr
  intro x hxQ hxT
  have hQT : Q.time.len≤T.len:=hLt.le.trans (Dyadic.len_le_of_subset hPT.1)
  have hscale:Q.time.scale≤T.time.scale:=(zpow_le_zpow_iff_right₀ (by norm_num:(1:ℝ)<2)).mp hQT
  exact hdel ⟨Dyadic.subset_of_nondisjoint_scale_le hscale ⟨x,hxQ,hxT⟩,
    energy_band_containment hS hP hQ hPT hOP hLt hInter⟩

end
end PlanarFourier.OST
