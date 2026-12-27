import PlanarFourier.OSTLongDensity
namespace PlanarFourier.OST
open MeasureTheory Set Finset
open scoped Classical ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 2000000

lemma highBand_above_top {ρ:TreeClass}{P:MultiTile ρ}{T:TreeTop}
    (hP:treeMember P T){v:ℝ}(hv:v∈P.highBand):T.freq<v:=by
  have hmid:=hP.2 T.freq_mem_band
  change P.lowerCenter-P.freq.len≤T.freq∧T.freq<P.freq.center+P.freq.len at hmid
  have hhi:=upperSelector_lo_le ρ P.freq hv
  have hN:(1:ℝ)≤classN ρ:=by exact_mod_cast (classN_bounds ρ).1
  rw [P.freq.hi_eq_lo_add] at hhi
  unfold Dyadic.center at hmid
  nlinarith [hmid.2,hhi,P.freq.len_pos,mul_nonneg (sub_nonneg.mpr hN) P.freq.len_pos.le]

lemma lacunary_select_straddles {ρ:TreeClass}{P:MultiTile ρ}{T:TreeTop}
    (hP:treeMember P T)(hm:modeContains .lacunary P T)
    {N:ℕ}{ξ:Fin (N+1)→ℝ→ℝ}{x:ℝ}{i:Fin N}(hi:tileSelect P ξ x i):
    ξ i.castSucc x<T.freq∧T.freq<ξ i.succ x:=by
  have HL:=mode_lacunary_freq hP hm
  have hh:=hi.1
  rw [lowerBand_bounds] at hh
  exact ⟨by linarith [hh.2,HL,P.freq.len_pos],highBand_above_top hP hi.2⟩

lemma lacunary_lowerBand_disjoint {ρ:TreeClass}{S:Finset (MultiTile ρ)}{T:TreeTop}
    (hsep:separated S){P Q:MultiTile ρ}(hp:P∈S)(hq:Q∈S)
    (hP:treeMember P T)(hQ:treeMember Q T)
    (hm:modeContains .lacunary P T)(hW:Q.freq.len<P.freq.len):
    Disjoint P.lowerBand Q.lowerBand:=by
  have HL:=mode_lacunary_freq hP hm
  have hh:Q.freq.len≤ (3/80:ℝ)*P.freq.len:=(hsep P hp Q hq).1 hW
  rw [Set.disjoint_left]
  intro x hxP hxQ
  rw [lowerBand_bounds] at hxP
  have hnear:=lowerBand_near_top hQ hxQ
  linarith [HL,hh,hxP.2,hnear.1,P.freq.len_pos]

lemma lacunary_selected_unique {ρ:TreeClass}{S:Finset (MultiTile ρ)}{T:TreeTop}
    (hsep:separated S){P Q:MultiTile ρ}(hp:P∈S)(hq:Q∈S)
    (hP:treeMember P T)(hQ:treeMember Q T)
    (hm:modeContains .lacunary P T)(hn:modeContains .lacunary Q T)
    {N:ℕ}{ξ:Fin (N+1)→ℝ→ℝ}{x:ℝ}
    (hξ:StrictMono (fun i=>ξ i x)){i j:Fin N}
    (hi:tileSelect P ξ x i)(hj:tileSelect Q ξ x j):
    i=j∧P.time.scale=Q.time.scale:=by
  have hs:=lacunary_select_straddles hP hm hi
  have ht:=lacunary_select_straddles hQ hn hj
  have hij:i=j:=by
    rcases lt_trichotomy i j with h|h|h
    · have hh:i.succ≤j.castSucc:=by exact_mod_cast (show i.val+1≤j.val by omega)
      exact False.elim (not_lt_of_ge (hξ.monotone hh) (by linarith [hs.2,ht.1]))
    · exact h
    · have hh:j.succ ≤ i.castSucc:=by exact_mod_cast (show j.val+1 ≤ i.val by omega)
      exact False.elim (not_lt_of_ge (hξ.monotone hh) (by linarith [ht.2,hs.1]))
  subst j
  refine ⟨rfl,?_⟩
  have hW:P.freq.len=Q.freq.len:=by
    rcases lt_trichotomy P.freq.len Q.freq.len with h|h|h
    · exact False.elim (Set.disjoint_left.mp (lacunary_lowerBand_disjoint hsep hq hp hQ hP hn h) hj.1 hi.1)
    · exact h
    · exact False.elim (Set.disjoint_left.mp (lacunary_lowerBand_disjoint hsep hp hq hP hQ hm h) hi.1 hj.1)
  have hscale:P.freq.scale=Q.freq.scale:=by
    exact le_antisymm ((zpow_le_zpow_iff_right₀ (by norm_num:(1:ℝ)<2)).mp hW.le)
      ((zpow_le_zpow_iff_right₀ (by norm_num:(1:ℝ)<2)).mp hW.ge)
  linarith [P.scale_eq,Q.scale_eq]

lemma long_select_marginal {ρ:TreeClass}{B:Finset (MultiTile ρ)}{J:Dyadic}
    {P:MultiTile ρ}(hP:P∈longTiles B J){N:ℕ}
    (ξ:Fin (N+1)→ℝ→ℝ)(a:Fin N→ℝ→ℂ)(q:ℝ){x:ℝ}{i:Fin N}
    (hi:tileSelect P ξ x i):
    ENNReal.ofReal (‖a i x‖^q)≤longMarginal B J ξ a q x:=by
  unfold longMarginal
  have H: ξ i.castSucc x∈longLowerUnion B J:=by
    simp only [longLowerUnion,Set.mem_iUnion]
    exact ⟨P,hP,hi.1⟩
  have Hb:=Finset.single_le_sum
    (f:=fun j:Fin N=>if ξ j.castSucc x∈longLowerUnion B J then ENNReal.ofReal (‖a j x‖^q) else 0)
      (fun j _=>zero_le _) (Finset.mem_univ i)
  dsimp only at Hb
  rwa [if_pos H] at Hb

end
end PlanarFourier.OST
