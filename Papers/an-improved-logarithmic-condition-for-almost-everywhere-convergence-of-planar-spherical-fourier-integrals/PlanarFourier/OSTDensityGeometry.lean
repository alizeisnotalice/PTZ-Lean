import PlanarFourier.OSTTreeFinite
namespace PlanarFourier.OST
open Set MeasureTheory
open scoped Classical ENNReal
noncomputable section

lemma ico_subset_bounds {a b c d:ℝ}(hab:a<b)(h:Ico a b⊆Ico c d):c≤a∧b≤d:=by
  refine ⟨(h ⟨le_rfl,hab⟩).1,?_⟩
  by_contra! hh
  have hm:max a d∈Ico a b:=⟨le_max_left _ _,max_lt hab hh⟩
  exact (not_lt_of_ge (le_max_right _ _)) (h hm).2

lemma ico_subset_of_bounds {a b c d:ℝ}(h₁:c≤a)(h₂:b≤d):Ico a b⊆Ico c d:=
  fun x hx=>⟨h₁.trans hx.1,hx.2.trans_le h₂⟩

namespace TreeTop
lemma band_width (T:TreeTop):2*T.rad=1/(2*T.len):=by unfold rad;ring
lemma band_nonempty (T:TreeTop):T.band.Nonempty:=⟨T.freq,T.freq_mem_band⟩
lemma band_bounds {T:TreeTop}{a b:ℝ}(h:T.band⊆Ico a b):
    a≤T.freq-T.rad ∧ T.freq+T.rad≤b:=ico_subset_bounds (by linarith [T.rad_pos]) h
lemma rad_mono {T U:TreeTop}(h:T.len≤U.len):U.rad≤T.rad:=by
  unfold rad
  exact one_div_le_one_div_of_le (mul_pos (by norm_num) T.len_pos) (by linarith)
lemma shifted_band (T:TreeTop)(j:ℤ):
    (T.shift j).band=Ico (T.freq-T.rad+(j:ℝ)*2*T.rad) (T.freq+T.rad+(j:ℝ)*2*T.rad):=by
  unfold band shift rad len
  congr 1 <;> ring
end TreeTop

lemma tile_middle_width {ρ:TreeClass}(P:MultiTile ρ):
    P.freq.center+P.freq.len-(P.lowerCenter-P.freq.len)=((classM ρ:ℝ)+3)*P.freq.len:=by
  rw [P.lowerCenter_eq];ring

lemma tree_member_width {ρ:TreeClass}{P:MultiTile ρ}{T:TreeTop}(h:treeMember P T):
    2*T.rad≤P.freq.len:=by
  rw [TreeTop.band_width,P.freq_len]
  exact one_div_le_one_div_of_le (mul_pos (by norm_num) P.time.len_pos)
    (by unfold TreeTop.len;linarith [Dyadic.len_le_of_subset h.1])

lemma tree_middle_bounds {ρ:TreeClass}{P:MultiTile ρ}{T:TreeTop}(h:treeMember P T):
    P.lowerCenter-P.freq.len≤T.freq-T.rad ∧ T.freq+T.rad≤P.freq.center+P.freq.len:=
  TreeTop.band_bounds h.2

/-- A later nonempty top intersecting a previously maximal-length
top must fall inside one of the original or ±one-band-shift trees.
This is literal §4.4 geometry for half-open actual intervals. -/
theorem intersecting_top_removed {ρ:TreeClass}{P:MultiTile ρ}{T U:TreeTop}
    (hsize:U.len≤T.len) (hinter:(T.phase∩U.phase).Nonempty)
    (hP:treeMember P U):
    treeMember P T∨treeMember P (T.shift 1)∨treeMember P (T.shift (-1)) := by
  obtain ⟨⟨x,ξ⟩,hT,hU⟩:=hinter
  have htime : U.time.cell⊆T.time.cell := by
    apply Dyadic.subset_of_nondisjoint_scale_le
      ((zpow_le_zpow_iff_right₀ (by norm_num:(1:ℝ)<2)).mp hsize)
    exact ⟨x,hU.1,hT.1⟩
  have htimeP:=hP.1.trans htime
  have he:ξ∈P.middle:=hP.2 hU.2
  have hRad:T.rad≤U.rad:=TreeTop.rad_mono hsize
  have hTR:=T.rad_pos
  have hUR:=U.rad_pos
  have hwidth:4*T.rad≤P.freq.center+P.freq.len-(P.lowerCenter-P.freq.len):=by
    rw [tile_middle_width]
    have hm:(1:ℝ)≤classM ρ:=by exact_mod_cast (classM_bounds ρ).1
    have h:=tree_member_width hP
    nlinarith [mul_nonneg (by linarith:0≤(classM ρ:ℝ)+1) P.freq.len_pos.le]
  have hξT:T.freq-T.rad≤ξ∧ξ<T.freq+T.rad:=hT.2
  have hξM:P.lowerCenter-P.freq.len≤ξ∧ξ<P.freq.center+P.freq.len:=he
  by_cases hleft:P.lowerCenter-P.freq.len≤T.freq-T.rad
  · by_cases hright:T.freq+T.rad≤P.freq.center+P.freq.len
    · exact Or.inl ⟨htimeP,ico_subset_of_bounds hleft hright⟩
    · right;right
      refine ⟨htimeP,?_⟩
      rw [TreeTop.shifted_band]
      apply ico_subset_of_bounds
      · push_cast;linarith [hξM.2,hξT.1,lt_of_not_ge hright]
      · push_cast;linarith [hξM.2,hξT.1]
  · right;left
    refine ⟨htimeP,?_⟩
    rw [TreeTop.shifted_band]
    apply ico_subset_of_bounds
    · push_cast;linarith [hξM.1,hξT.2]
    · push_cast;linarith [lt_of_not_ge hleft,hwidth]

lemma tile_middle_bound {ρ:TreeClass}{P:MultiTile ρ}{M:ℤ}(hP:P.bounded M)
    {ξ:ℝ}(hx:ξ∈P.middle):|ξ|≤11*(2:ℝ)^M:=by
  have hh:|P.freq.center|≤(2:ℝ)^M:=by
    have hc:=P.freq.center_eq_average
    have h:=hP.2
    rw [Dyadic.bounded] at h
    rw [hc,abs_le]
    constructor <;> linarith [P.freq.lo_lt_hi,h.1,h.2]
  have hf:=Dyadic.bounded_len hP.2
  rw [zpow_add₀ (by norm_num:(2:ℝ)≠0),zpow_one] at hf
  have hm:(classM ρ:ℝ)≤3:=by exact_mod_cast (classM_bounds ρ).2
  rw [abs_le] at hh ⊢
  change P.lowerCenter-P.freq.len≤ξ∧ξ<P.freq.center+P.freq.len at hx
  rw [P.lowerCenter_eq] at hx
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hm) P.freq.len_pos.le]
  · linarith

/-- Frequency grid step of shifted top is an integral multiple of
the actual Ξ_top lattice because the top interval is bounded. -/
lemma top_shift_grid {T:TreeTop}{M:ℤ} (hT:T.admissible M)(j:ℤ):
    ∃ k:ℤ,(T.shift j).freq=(k:ℝ)*TreeTop.freqStep M:=by
  obtain ⟨a,ha⟩:=hT.2.2
  have hs:=Dyadic.bounded_scale hT.1
  let d:ℕ:=(M+9-T.time.scale).toNat
  have hd:(d:ℤ)=M+9-T.time.scale:=Int.toNat_of_nonneg (by omega)
  have he:2*T.rad=(2:ℝ)^d*TreeTop.freqStep M:=by
    rw [TreeTop.band_width,TreeTop.len,Dyadic.len,TreeTop.freqStep,←zpow_natCast,
      ←zpow_add₀ (by norm_num:(2:ℝ)≠0),hd]
    rw [show M+9-T.time.scale+(-M-10)= -T.time.scale-1 by ring,
      sub_eq_add_neg,zpow_add₀ (by norm_num:(2:ℝ)≠0),zpow_neg,zpow_neg,zpow_one]
    ring
  refine ⟨a+j*(2^d:ℕ),?_⟩
  unfold TreeTop.shift
  simp only
  rw [ha]
  push_cast
  rw [show (j:ℝ)*2*T.rad=(j:ℝ)*(2*T.rad) by ring,he]
  ring

lemma top_shift_admissible {ρ:TreeClass}{P:MultiTile ρ}{T:TreeTop}{M:ℤ}
    (hP:P.bounded M)(hT:T.admissible M)(hmem:treeMember P T)
    (j:ℤ)(hj:|j|≤1):(T.shift j).admissible M:=by
  refine ⟨hT.1,?_,top_shift_grid hT j⟩
  have hfreq:=tile_middle_bound hP (hmem.2 T.freq_mem_band)
  have hr:=tree_member_width hmem
  have hlen:=Dyadic.bounded_len hP.2
  rw [zpow_add₀ (by norm_num:(2:ℝ)≠0),zpow_one] at hlen
  have hj':|(j:ℝ)|≤1:=by exact_mod_cast hj
  have hpow:0<(2:ℝ)^M:=by positivity
  calc
    |(T.shift j).freq|≤|T.freq|+|(j:ℝ)*2*T.rad|:=abs_add _ _
    _≤11*(2:ℝ)^M+2*(2:ℝ)^M:=by
      apply add_le_add hfreq
      rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num:(0:ℝ)≤2),abs_of_pos T.rad_pos]
      nlinarith [mul_le_mul_of_nonneg_right hj' T.rad_pos.le]
    _≤12*(2:ℝ)^(M+10):=by rw [zpow_add₀ (by norm_num:(2:ℝ)≠0)];norm_num;nlinarith

end
end PlanarFourier.OST
