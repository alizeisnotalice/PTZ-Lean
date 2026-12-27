import PlanarFourier.OSTLacunaryL1
namespace PlanarFourier.OST
open Set MeasureTheory Finset
open scoped Classical ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 2200000

def freqOffset {ρ:TreeClass}(P:MultiTile ρ)(T:TreeTop):ℤ:=
  (Dyadic.cellAt P.freq.scale T.freq).index-P.lowerCell.index

lemma freqOffset_small {ρ:TreeClass}{P:MultiTile ρ}{T:TreeTop}(h:lOverlaps P T):
    freqOffset P T=-1∨freqOffset P T=0∨freqOffset P T=1:=by
  let U:=Dyadic.cellAt P.freq.scale T.freq
  have hU:T.freq∈U.cell:=Dyadic.mem_cellAt _ _
  have hH:=mode_overlap_freq h
  have hl:P.lowerCell.len=P.freq.len:=Dyadic.translate_len _ _
  unfold freqOffset
  change U.index-P.lowerCell.index= -1∨U.index-P.lowerCell.index=0∨U.index-P.lowerCell.index=1
  have hd:P.lowerCell.scale=P.freq.scale:=rfl
  have hlen:U.len=P.freq.len:=rfl
  change U.lo≤T.freq∧T.freq<U.hi at hU
  rw [U.hi_eq_lo_add,hlen] at hU
  unfold Dyadic.lo at hU
  rw [hlen] at hU
  unfold MultiTile.lowerCenter Dyadic.center Dyadic.lo at hH
  rw [hl] at hH
  have hL:0<P.freq.len:=P.freq.len_pos
  have h₁:U.index-P.lowerCell.index≤1:=by
    by_contra hn
    have H:(2:ℝ)≤ (U.index:ℝ)-(P.lowerCell.index:ℝ):=
      by exact_mod_cast (show (2:ℤ)≤U.index-P.lowerCell.index by omega)
    nlinarith [mul_nonneg (sub_nonneg.mpr H) hL.le,hH.2,hU.1]
  have h₂:-1≤U.index-P.lowerCell.index:=by
    by_contra hn
    have H:(U.index:ℝ)-(P.lowerCell.index:ℝ)≤ -2:=
      by exact_mod_cast (show U.index-P.lowerCell.index≤(-2:ℤ) by omega)
    nlinarith [mul_nonneg (sub_nonneg.mpr H) hL.le,hH.1,hU.2]
  omega

def cellDiff (k:ℤ)(u v:ℝ):ℤ:=(Dyadic.cellAt k v).index-(Dyadic.cellAt k u).index

lemma cellAt_parent (k:ℤ)(x:ℝ):(Dyadic.cellAt k x).parent=Dyadic.cellAt (k+1) x:=by
  exact (Dyadic.cellAt_eq_of_mem ((Dyadic.cellAt k x).subset_parent (Dyadic.mem_cellAt k x))).symm

lemma cellDiff_parent (k:ℤ)(u v:ℝ):
    cellDiff (k+1) u v=(Dyadic.cellAt k v).index/2-(Dyadic.cellAt k u).index/2:=by
  unfold cellDiff
  rw [←cellAt_parent k v,←cellAt_parent k u];rfl

lemma cellDiff_parent_cases {k:ℤ}{u v:ℝ}{j:ℤ}
    (hj:-1≤j∧j≤1)(h:cellDiff k u v=0∨cellDiff k u v=j):
    cellDiff (k+1) u v=0∨cellDiff (k+1) u v=j:=by
  rw [cellDiff_parent]
  unfold cellDiff at h
  rcases h with h|h <;> omega

lemma cellDiff_coarsen {k l:ℤ}{u v:ℝ}{j:ℤ}
    (hj:-1≤j∧j≤1)(hkl:k≤l)(h:cellDiff k u v=0∨cellDiff k u v=j):
    cellDiff l u v=0∨cellDiff l u v=j:=by
  let n:ℕ:=(l-k).toNat
  have hn:(n:ℤ)=l-k:=Int.toNat_of_nonneg (sub_nonneg.mpr hkl)
  have H:∀n:ℕ,cellDiff (k+n) u v=0∨cellDiff (k+n) u v=j:=by
    intro n
    induction n with
    | zero=>simpa using h
    | succ n ih=>
      have H:=cellDiff_parent_cases hj ih
      convert H using 2 <;>push_cast <;>ring
  simpa [hn] using H n

lemma cellDiff_zero_coarsen {k l:ℤ}{u v:ℝ}(hkl:k≤l)(h:cellDiff k u v=0):
    cellDiff l u v=0:=by
  simpa using (cellDiff_coarsen (j:=0) (by norm_num) hkl (Or.inl h))

lemma lower_mem_cellDiff {ρ:TreeClass}{P:MultiTile ρ}{T:TreeTop}{u:ℝ}:
    u∈P.lowerBand↔cellDiff P.freq.scale u T.freq=freqOffset P T:=by
  unfold cellDiff freqOffset MultiTile.lowerBand
  constructor
  · intro h
    have H:Dyadic.cellAt P.freq.scale u=P.lowerCell:=Dyadic.cellAt_eq_of_mem h
    rw [H]
  · intro h
    have H:(Dyadic.cellAt P.freq.scale u).index=P.lowerCell.index:=by omega
    have he:Dyadic.cellAt P.freq.scale u=P.lowerCell:=by
      have E:∀A B:Dyadic,A.scale=B.scale→A.index=B.index→A=B:=by
        intro A B hs hi
        cases A
        cases B
        simp_all
      exact E _ _ rfl H
    rw [←he]
    exact Dyadic.mem_cellAt _ _

/-- True consecutive lower-scale membership for a common half-open
dyadic offset. This includes the endpoint cases j=-1 and j=1. -/
lemma lowerScale_between {ρ:TreeClass}{P Q R:MultiTile ρ}{T:TreeTop}{u:ℝ}{j:ℤ}
    (hsmall:-1≤j∧j≤1)
    (h1:P.freq.scale≤Q.freq.scale)(h2:Q.freq.scale≤R.freq.scale)
    (hp:freqOffset P T=j)(hq:freqOffset Q T=j)(hr:freqOffset R T=j)
    (hu:u∈P.lowerBand)(hv:u∈R.lowerBand):u∈Q.lowerBand:=by
  have hP:cellDiff P.freq.scale u T.freq=j:=(lower_mem_cellDiff.mp hu).trans hp
  have hR:cellDiff R.freq.scale u T.freq=j:=(lower_mem_cellDiff.mp hv).trans hr
  have H:=cellDiff_coarsen hsmall h1 (Or.inr hP)
  apply lower_mem_cellDiff.mpr
  rw [hq]
  rcases H with h|h
  · have hz:=cellDiff_zero_coarsen h2 h
    exact h.trans (hz.symm.trans hR)
  · exact h

lemma highBand_relative_bounds {ρ:TreeClass}{P:MultiTile ρ}{T:TreeTop}
    (hP:lOverlaps P T):
    T.freq+2*P.freq.len≤P.highLo∧P.highLo+P.freq.len≤T.freq+11*P.freq.len:=by
  have hO:=mode_overlap_freq hP
  have hM:(classM ρ:ℝ)≤3:=by exact_mod_cast (classM_bounds ρ).2
  have hM1:(1:ℝ)≤classM ρ:=by exact_mod_cast (classM_bounds ρ).1
  have hN:(classN ρ:ℝ)≤4:=by exact_mod_cast (classN_bounds ρ).2
  have hN1:(1:ℝ)≤classN ρ:=by exact_mod_cast (classN_bounds ρ).1
  have he:P.highLo=P.freq.center+((classN ρ:ℝ)+1/2)*P.freq.len:=by
    unfold MultiTile.highLo
    rw [Dyadic.translate_lo]
    unfold Dyadic.center
    push_cast;ring
  rw [P.lowerCenter_eq] at hO
  rw [he]
  constructor <;> nlinarith [hO.1,hO.2,
    mul_nonneg (sub_nonneg.mpr hM1) P.freq.len_pos.le,mul_nonneg (sub_nonneg.mpr hM) P.freq.len_pos.le,
    mul_nonneg (sub_nonneg.mpr hN1) P.freq.len_pos.le,mul_nonneg (sub_nonneg.mpr hN) P.freq.len_pos.le]

lemma highBand_exact {ρ:TreeClass}(P:MultiTile ρ):
    P.highBand=if classType ρ=1 then Ico P.highLo (P.highLo+P.freq.len) else Ici P.highLo:=by
  unfold MultiTile.highBand upperSelector MultiTile.highLo
  split_ifs with h
  · rw [Dyadic.cell,Dyadic.hi_eq_lo_add,Dyadic.translate_len]
  · rfl

lemma highBand_separate_order {ρ:TreeClass}{S:Finset (MultiTile ρ)}{P Q:MultiTile ρ}{T:TreeTop}
    (hsep:separated S)(hp:P∈S)(hq:Q∈S)(hP:lOverlaps P T)(hQ:lOverlaps Q T)
    (hW:P.freq.len<Q.freq.len):
    P.highLo+P.freq.len<Q.highLo:=by
  have h1:=highBand_relative_bounds hP
  have h2:=highBand_relative_bounds hQ
  have H: P.freq.len≤ (3/80:ℝ)*Q.freq.len:=(hsep Q hq P hp).1 hW
  linarith [h1.2,h2.1,H,P.freq.len_pos,Q.freq.len_pos]

lemma highScale_between {ρ:TreeClass}{S:Finset (MultiTile ρ)}{P Q R:MultiTile ρ}{T:TreeTop}{v:ℝ}
    (hsep:separated S)(hp:P∈S)(hq:Q∈S)(hr:R∈S)
    (hP:treeMember P T)(hQ:treeMember Q T)(hR:treeMember R T)
    (hpo:lOverlaps P T)(hqo:lOverlaps Q T)(hro:lOverlaps R T)
    (h1:P.freq.scale≤Q.freq.scale)(h2:Q.freq.scale≤R.freq.scale)
    (hv:v∈P.highBand)(hv':v∈R.highBand):v∈Q.highBand:=by
  have same {U V:MultiTile ρ}(hU:U∈S)(hV:V∈S)(hu:treeMember U T)(hv:treeMember V T)
      (hs:U.freq.scale=V.freq.scale):U.highBand=V.highBand:=by
    have ht:U.time.scale=V.time.scale:=by linarith [U.scale_eq,V.scale_eq]
    unfold MultiTile.highBand
    rw [same_tree_freq_of_scale hsep hU hV hu hv ht]
  rcases eq_or_lt_of_le h1 with h|h
  · rwa [←same hp hq hP hQ h]
  rcases eq_or_lt_of_le h2 with h'|h'
  · rwa [same hq hr hQ hR h']
  have H1:=highBand_separate_order hsep hp hq hpo hqo
    ((zpow_lt_zpow_iff_right₀ (by norm_num:(1:ℝ)<2)).mpr h)
  have H2:=highBand_separate_order hsep hq hr hqo hro
    ((zpow_lt_zpow_iff_right₀ (by norm_num:(1:ℝ)<2)).mpr h')
  rw [highBand_exact] at hv hv' ⊢
  split_ifs at * with ht
  · exact False.elim (by linarith [H1,H2,hv.2,hv'.1,Q.freq.len_pos])
  · change R.highLo≤v at hv'
    change Q.highLo≤v
    linarith [H2,Q.freq.len_pos]

lemma overlap_select_convex {ρ:TreeClass}{S:Finset (MultiTile ρ)}{P Q R:MultiTile ρ}{T:TreeTop}{J:Dyadic}
    {N:ℕ}{ξ:Fin (N+1)→ℝ→ℝ}{x:ℝ}{i:Fin N}{j:ℤ}
    (hsep:separated S)(hp:P∈S)(hq:Q∈S)(hr:R∈S)
    (hP:treeMember P T)(hQ:treeMember Q T)(hR:treeMember R T)
    (hpo:lOverlaps P T)(hqo:lOverlaps Q T)(hro:lOverlaps R T)
    (hj:-1≤j∧j≤1)(hjP:freqOffset P T=j)(hjQ:freqOffset Q T=j)(hjR:freqOffset R T=j)
    (h1:P.time.scale≤Q.time.scale)(h2:Q.time.scale≤R.time.scale)
    (hPj:J.scale+7<P.time.scale)(hi:tileSelect P ξ x i)(hi':tileSelect R ξ x i):
    J.scale+7<Q.time.scale∧tileSelect Q ξ x i:=by
  have hW1:R.freq.scale≤Q.freq.scale:=by linarith [Q.scale_eq,R.scale_eq]
  have hW2:Q.freq.scale≤P.freq.scale:=by linarith [P.scale_eq,Q.scale_eq]
  exact ⟨hPj.trans_le h1,lowerScale_between hj hW1 hW2 hjR hjQ hjP hi'.1 hi.1,
    highScale_between hsep hr hq hp hR hQ hP hro hqo hpo hW1 hW2 hi'.2 hi.2⟩

end
end PlanarFourier.OST
