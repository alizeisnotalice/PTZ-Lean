import PlanarFourier.WhitneyClasses
namespace PlanarFourier.OST
open Set
noncomputable section
open scoped Classical

/-- Exact time/frequency area 1/2 and prescribed frequency-child parity. -/
structure MultiTile (ρ:TreeClass) where
  time : Dyadic
  freq : Dyadic
  scale_eq : time.scale+freq.scale = -1
  side_eq : freq.right = classRight ρ
deriving DecidableEq

namespace MultiTile
def lowerCell {ρ:TreeClass}(P:MultiTile ρ):Dyadic := P.freq.translate (-(classM ρ:ℤ)-1)
def lowerCenter {ρ:TreeClass}(P:MultiTile ρ):ℝ := P.lowerCell.center
def lowerBand {ρ:TreeClass}(P:MultiTile ρ):Set ℝ := P.lowerCell.cell
def upperBand {ρ:TreeClass}(P:MultiTile ρ):Set ℝ := P.freq.cell
def highBand {ρ:TreeClass}(P:MultiTile ρ):Set ℝ := upperSelector ρ P.freq
def highLo {ρ:TreeClass}(P:MultiTile ρ):ℝ := (P.freq.translate ((classN ρ:ℤ)+1)).lo
def lowerDouble {ρ:TreeClass}(P:MultiTile ρ):Set ℝ := P.lowerCell.dilate 2
def upperDouble {ρ:TreeClass}(P:MultiTile ρ):Set ℝ := P.freq.dilate 2
def middle {ρ:TreeClass}(P:MultiTile ρ):Set ℝ :=
  Ico (P.lowerCenter-P.freq.len) (P.freq.center+P.freq.len)
def bounded {ρ:TreeClass}(P:MultiTile ρ)(M:ℤ):Prop :=
  P.time.bounded M ∧ P.freq.bounded M
lemma area {ρ:TreeClass}(P:MultiTile ρ):P.time.len*P.freq.len=1/2:=by
  rw [Dyadic.len,Dyadic.len,←zpow_add₀ (by norm_num:(2:ℝ)≠0),P.scale_eq];norm_num
lemma freq_len {ρ:TreeClass}(P:MultiTile ρ):P.freq.len=1/(2*P.time.len):=by
  apply (eq_div_iff (mul_pos (by norm_num) P.time.len_pos).ne').2
  nlinarith [P.area]
lemma lowerCenter_eq {ρ:TreeClass}(P:MultiTile ρ):
    P.lowerCenter=P.freq.center-((classM ρ:ℝ)+1)*P.freq.len:=by
  unfold lowerCenter lowerCell Dyadic.center
  rw [Dyadic.translate_lo,Dyadic.translate_len];push_cast;ring
lemma lowerDouble_eq {ρ:TreeClass}(P:MultiTile ρ):P.lowerDouble=Ico
    (P.lowerCenter-P.freq.len) (P.lowerCenter+P.freq.len):=by
  unfold lowerDouble Dyadic.dilate lowerCenter lowerCell
  rw [Dyadic.translate_len];congr 1 <;> ring
lemma upperDouble_eq {ρ:TreeClass}(P:MultiTile ρ):P.upperDouble=Ico
    (P.freq.center-P.freq.len) (P.freq.center+P.freq.len):=by
  unfold upperDouble Dyadic.dilate;congr 1 <;> ring
lemma middle_contains_lower {ρ:TreeClass}(P:MultiTile ρ):P.lowerDouble⊆P.middle:=by
  rw [lowerDouble_eq];intro x hx
  refine ⟨hx.1,hx.2.trans_le ?_⟩
  have hm:(1:ℝ)≤classM ρ:=by exact_mod_cast (classM_bounds ρ).1
  rw [lowerCenter_eq];nlinarith [mul_nonneg (by linarith:0≤(classM ρ:ℝ)+1) P.freq.len_pos.le]
lemma middle_contains_upper {ρ:TreeClass}(P:MultiTile ρ):P.upperDouble⊆P.middle:=by
  rw [upperDouble_eq];intro x hx
  refine ⟨?_,hx.2⟩
  rw [lowerCenter_eq]
  have hm:(1:ℝ)≤classM ρ:=by exact_mod_cast (classM_bounds ρ).1
  nlinarith [hx.1,mul_nonneg (by linarith:0≤(classM ρ:ℝ)+1) P.freq.len_pos.le]
end MultiTile

structure TreeTop where
  time : Dyadic
  freq : ℝ
deriving DecidableEq

namespace TreeTop
def len (T:TreeTop):ℝ := T.time.len
def rad (T:TreeTop):ℝ := 1/(4*T.len)
def band (T:TreeTop):Set ℝ := Ico (T.freq-T.rad) (T.freq+T.rad)
def phase (T:TreeTop):Set (ℝ×ℝ) := T.time.cell ×ˢ T.band
def shift (T:TreeTop)(k:ℤ):TreeTop := ⟨T.time,T.freq+(k:ℝ)*2*T.rad⟩
def freqStep (M:ℤ):ℝ := (2:ℝ)^(-M-10)
def admissible (M:ℤ)(T:TreeTop):Prop :=
  T.time.bounded M ∧ |T.freq|≤12*(2:ℝ)^(M+10) ∧
  ∃ k:ℤ,T.freq=(k:ℝ)*freqStep M
lemma len_pos (T:TreeTop):0<T.len:=T.time.len_pos
lemma rad_pos (T:TreeTop):0<T.rad:=by have H:=T.len_pos;unfold rad;positivity
lemma freq_mem_band (T:TreeTop):T.freq∈T.band:=by unfold band;constructor<;>linarith [T.rad_pos]
lemma band_measurable (T:TreeTop):MeasurableSet T.band:=measurableSet_Ico
lemma phase_measurable (T:TreeTop):MeasurableSet T.phase:=T.time.cell_measurable.prod T.band_measurable
end TreeTop

def treeMember {ρ:TreeClass}(P:MultiTile ρ)(T:TreeTop):Prop :=
  P.time.cell⊆T.time.cell ∧ T.band⊆P.middle
def lOverlaps {ρ:TreeClass}(P:MultiTile ρ)(T:TreeTop):Prop :=
  T.freq∈P.lowerDouble
def fullTree {ρ:TreeClass}(S:Finset (MultiTile ρ))(T:TreeTop):Finset (MultiTile ρ) :=
  S.filter (fun P=>treeMember P T)
def lTree {ρ:TreeClass}(S:Finset (MultiTile ρ))(T:TreeTop):Finset (MultiTile ρ) :=
  S.filter (fun P=>treeMember P T ∧ lOverlaps P T)
def separated {ρ:TreeClass}(S:Finset (MultiTile ρ)):Prop :=
  ∀ P∈S,∀ Q∈S,
    (Q.freq.len<P.freq.len → Q.freq.len≤(3/80:ℝ)*P.freq.len) ∧
    (Q.freq.len=P.freq.len → (P.freq.dilate 12 ∩ Q.freq.dilate 12).Nonempty → P.freq=Q.freq)

lemma mem_fullTree {ρ:TreeClass}{S:Finset (MultiTile ρ)}{T:TreeTop}{P:MultiTile ρ}:
    P∈fullTree S T↔P∈S∧treeMember P T:=Finset.mem_filter
lemma mem_lTree {ρ:TreeClass}{S:Finset (MultiTile ρ)}{T:TreeTop}{P:MultiTile ρ}:
    P∈lTree S T↔P∈S∧treeMember P T∧lOverlaps P T:=Finset.mem_filter

end
end PlanarFourier.OST
