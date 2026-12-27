import PlanarFourier.OSTTreeGeometry
import PlanarFourier.DyadicNesting
import PlanarFourier.OSTGreedyForest
namespace PlanarFourier.OST
open Set Finset MeasureTheory
open scoped ENNReal Classical BigOperators
noncomputable section

namespace Dyadic

lemma cell_volume (I:Dyadic):volume I.cell=ENNReal.ofReal I.len:=by
  rw [cell,Real.volume_Ico,hi_eq_lo_add,add_sub_cancel_left]

lemma bounded_len {I:Dyadic}{M:ℤ}(h:I.bounded M):I.len≤(2:ℝ)^(M+1):=by
  rw [zpow_add₀ (by norm_num:(2:ℝ)≠0),zpow_one]
  rw [bounded] at h
  rw [I.hi_eq_lo_add] at h
  linarith [h.1,h.2]

lemma bounded_scale {I:Dyadic}{M:ℤ}(h:I.bounded M):I.scale≤M+1:=
  (zpow_le_zpow_iff_right₀ (by norm_num:(1:ℝ)<2)).mp (bounded_len h)

lemma bounded_index {I:Dyadic}{L M:ℤ}(hb:I.bounded M)(hL:L≤I.scale):
    |(I.index:ℝ)|≤(2:ℝ)^M/(2:ℝ)^L := by
  have hpos:=I.len_pos
  have hpow:0<(2:ℝ)^L:=by positivity
  have hlen:(2:ℝ)^L≤I.len:=(zpow_le_zpow_iff_right₀ (by norm_num:(1:ℝ)<2)).mpr hL
  have hlo: |I.lo|≤(2:ℝ)^M:=by
    rw [abs_le]
    exact ⟨hb.1,(le_of_lt I.lo_lt_hi).trans hb.2⟩
  rw [lo,abs_mul,abs_of_pos hpos] at hlo
  apply (le_div_iff₀ hpow).mpr
  exact (mul_le_mul_of_nonneg_left hlen (abs_nonneg _)).trans hlo

end Dyadic

/-- Complete finite candidate top enumeration for a given minimum
time scale, not a supplied finite top oracle. -/
def topTimeUniverse (L M:ℤ):Finset Dyadic :=
  ((Finset.Icc L (M+1)) ×ˢ
    (Finset.Icc (-⌈(2:ℝ)^M/(2:ℝ)^L⌉) ⌈(2:ℝ)^M/(2:ℝ)^L⌉)).image
    (fun p=>⟨p.1,p.2⟩)

def topFreqBound (M:ℤ):ℤ := ⌈12*(2:ℝ)^(M+10)/TreeTop.freqStep M⌉

def topUniverse (L M:ℤ):Finset TreeTop :=
  ((topTimeUniverse L M) ×ˢ (Finset.Icc (-topFreqBound M) (topFreqBound M))).image
    (fun p=>⟨p.1,(p.2:ℝ)*TreeTop.freqStep M⟩)

lemma time_belongs_topUniverse {I:Dyadic}{L M:ℤ} (hL:L≤I.scale) (hb:I.bounded M):
    I∈topTimeUniverse L M:=by
  unfold topTimeUniverse
  refine mem_image.mpr ⟨(I.scale,I.index),?_,by cases I;rfl⟩
  rw [Finset.mem_product,Finset.mem_Icc,Finset.mem_Icc]
  refine ⟨⟨hL,Dyadic.bounded_scale hb⟩,?_⟩
  have habs := abs_le.mp (Dyadic.bounded_index hb hL)
  have hc:=Int.le_ceil ((2:ℝ)^M/(2:ℝ)^L)
  constructor
  · exact_mod_cast (show ((-⌈(2:ℝ)^M/(2:ℝ)^L⌉:ℤ):ℝ)≤I.index from by push_cast;linarith [habs.1])
  · exact_mod_cast (show (I.index:ℝ)≤(⌈(2:ℝ)^M/(2:ℝ)^L⌉:ℤ) from by linarith [habs.2])

lemma topUniverse_complete {T:TreeTop}{L M:ℤ} (hL:L≤T.time.scale) (hT:T.admissible M):
    T∈topUniverse L M:=by
  obtain ⟨k,hk⟩:=hT.2.2
  unfold topUniverse
  refine mem_image.mpr ⟨(T.time,k),?_,?_⟩
  · rw [Finset.mem_product,Finset.mem_Icc]
    refine ⟨time_belongs_topUniverse hL hT.1,?_⟩
    have hpos:0<TreeTop.freqStep M:=by unfold TreeTop.freqStep;positivity
    have hf:=hT.2.1
    rw [hk,abs_mul,abs_of_pos hpos] at hf
    have habs := abs_le.mp ((le_div_iff₀ hpos).mpr hf)
    have hc:=Int.le_ceil (12*(2:ℝ)^(M+10)/TreeTop.freqStep M)
    unfold topFreqBound
    constructor
    · exact_mod_cast (show ((-⌈12*(2:ℝ)^(M+10)/TreeTop.freqStep M⌉:ℤ):ℝ)≤k from by push_cast;linarith [habs.1])
    · exact_mod_cast (show (k:ℝ)≤(⌈12*(2:ℝ)^(M+10)/TreeTop.freqStep M⌉:ℤ) from by linarith [habs.2])
  · cases T with
    | mk t f =>
      simp only [TreeTop.freq] at hk
      simp only
      rw [hk]

lemma any_nonempty_top_in_universe {ρ:TreeClass} {S:Finset (MultiTile ρ)} {L M:ℤ}
    (hL:∀ P∈S,L≤P.time.scale) {T:TreeTop} (ht:T.admissible M) (hne:(fullTree S T).Nonempty):
    T∈topUniverse L M:=by
  obtain ⟨P,hP⟩:=hne
  have h:=mem_fullTree.mp hP
  exact topUniverse_complete ((hL P h.1).trans (Dyadic.scale_le_of_subset h.2.1)) ht

end
end PlanarFourier.OST
