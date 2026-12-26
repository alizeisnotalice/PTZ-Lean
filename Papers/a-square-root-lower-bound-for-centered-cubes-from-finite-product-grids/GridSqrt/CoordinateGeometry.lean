import GridSqrt.GridGeometry
import Mathlib.MeasureTheory.Measure.Real

/-! Actual one-coordinate capture geometry at nested sides.
Given sampled site k and uniform noise u, only its immediate
neighbors can appear before b' reaches 2d. Draft, no compiler claim. -/
noncomputable section
namespace GridSqrt
open MeasureTheory Real Set Finset
open scoped ENNReal

def sampleCenter {m : ℕ} (d : ℝ) (k : Fin m) (u : ℝ) : ℝ := (k.val:ℝ)*d+u
def RNeighbor {m : ℕ} (d b : ℝ) (k : Fin m) (u : ℝ) : Prop :=
  k.val+1<m ∧ d-b/2≤u
def LNeighbor {m : ℕ} (d b : ℝ) (k : Fin m) (u : ℝ) : Prop :=
  0<k.val ∧ u≤b/2-d

theorem sample_site_mem {m : ℕ} {d b u : ℝ} {k : Fin m}
    (hu : u∈Set.Icc (-b/2) (b/2)) :
    k∈sites m d b (sampleCenter d k u) := by
  rw [mem_sites]
  unfold sampleCenter
  exact ⟨by linarith [hu.2],by linarith [hu.1]⟩

theorem sample_double_iff {m : ℕ} {d b u : ℝ} {k : Fin m}
    (hd : 0<d) (hb : b<2*d) (hu : u∈Set.Icc (-b/2) (b/2)) :
    capture m d b (sampleCenter d k u)=2 ↔
      RNeighbor d b k u ∨ LNeighbor d b k u := by
  classical
  let x := sampleCenter d k u
  have hkm : k∈sites m d b x := sample_site_mem hu
  have hcap := capture_le_two (m:=m) (x:=x) hd hb
  constructor
  · intro hc
    change capture m d b x=2 at hc
    have htwo : 1<(sites m d b x).card := by change 1<capture m d b x; rw [hc]; decide
    obtain ⟨r,hr,l,hl,hn⟩ := Finset.one_lt_card.mp htwo
    have he : ∃ v∈sites m d b x, v≠k := by
      by_cases h : r=k
      · exact ⟨l,hl,by intro h';exact hn (h.trans h'.symm)⟩
      · exact ⟨r,hr,h⟩
    obtain ⟨v,hv,hvk⟩ := he
    have hgap := sites_index_gap hd hb hkm hv
    have hne : v.val≠k.val := fun he => hvk (Fin.ext he)
    have hv' := (mem_sites.mp hv)
    by_cases h : k.val<v.val
    · have hidx : v.val=k.val+1 := by omega
      have hidx' : (v.val:ℝ)=(k.val:ℝ)+1 := by exact_mod_cast hidx
      left
      refine ⟨by omega,?_⟩
      rw [hidx'] at hv'
      unfold x sampleCenter at hv'
      linarith [hv'.2,show ((k.val:ℝ)+1)*d=(k.val:ℝ)*d+d by ring]
    · have hidx : v.val+1=k.val := by omega
      have hidx' : (v.val:ℝ)+1=(k.val:ℝ) := by exact_mod_cast hidx
      right
      refine ⟨by omega,?_⟩
      unfold x sampleCenter at hv'
      have hmul := congrArg (fun t:ℝ=>t*d) hidx'
      linarith [hv'.1,show ((v.val:ℝ)+1)*d=(v.val:ℝ)*d+d by ring]
  · intro he
    have hother : ∃ v∈sites m d b x, v≠k := by
      rcases he with hr|hl
      · let l : Fin m := ⟨k.val+1,hr.1⟩
        refine ⟨l,?_,?_⟩
        · rw [mem_sites]
          unfold l x sampleCenter
          push_cast
          exact ⟨by linarith [hu.2,show ((k.val:ℝ)+1)*d=(k.val:ℝ)*d+d by ring],
            by linarith [hr.2,show ((k.val:ℝ)+1)*d=(k.val:ℝ)*d+d by ring]⟩
        · intro he'
          have h := congrArg Fin.val he'
          change k.val+1=k.val at h
          omega
      · have hkpos : 0<k.val := hl.1
        let l : Fin m := ⟨k.val-1,by omega⟩
        have hidx : (l.val:ℝ)+1=(k.val:ℝ) := by
          exact_mod_cast (show l.val+1=k.val by change k.val-1+1=k.val; omega)
        have hm' := congrArg (fun t:ℝ=>t*d) hidx
        refine ⟨l,?_,?_⟩
        · rw [mem_sites]
          unfold x sampleCenter
          exact ⟨by linarith [hl.2,show ((l.val:ℝ)+1)*d=(l.val:ℝ)*d+d by ring],
            by linarith [hu.1,show ((l.val:ℝ)+1)*d=(l.val:ℝ)*d+d by ring]⟩
        · intro he'
          have h := congrArg Fin.val he'
          change k.val-1=k.val at h
          omega
    obtain ⟨v,hv,hne⟩ := hother
    have htwo : 1<(sites m d b x).card :=
      Finset.one_lt_card.mpr ⟨v,hv,k,hkm,hne⟩
    change 1<capture m d b x at htwo
    change capture m d b x=2
    omega

/-- For fixed original sample, a new right double and a new left double
are actual disjoint strips, with strict old-side exclusion. -/
theorem sample_transition_iff {m : ℕ} {d b c u : ℝ} {k : Fin m}
    (hd : 0<d) (hbc : b≤c) (hc : c<2*d)
    (hu : u∈Set.Icc (-b/2) (b/2)) :
    capture m d b (sampleCenter d k u)=1 ∧
      capture m d c (sampleCenter d k u)=2 ↔
    (k.val+1<m ∧ d-c/2≤u ∧ u<d-b/2) ∨
    (0<k.val ∧ b/2-d<u ∧ u≤c/2-d) := by
  have hb : b<2*d := hbc.trans_lt hc
  have huc : u∈Set.Icc (-c/2) (c/2) := ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have hb2 := sample_double_iff (k:=k) hd hb hu
  have hc2 := sample_double_iff (k:=k) hd hc huc
  have hcap : capture m d b (sampleCenter d k u)≤2 := capture_le_two hd hb
  have hlo : 1≤capture m d b (sampleCenter d k u) :=
    Finset.card_pos.mpr ⟨k,sample_site_mem hu⟩
  have hsign1 : 0<d-c/2 := by linarith
  have hsign2 : b/2-d<0 := by linarith
  have hrb : 0<d-b/2 := by linarith
  have hlc : c/2-d<0 := by linarith
  constructor
  · rintro ⟨h1,h2⟩
    rcases hc2.mp h2 with hR|hL
    · left
      refine ⟨hR.1,hR.2,?_⟩
      by_contra! hu'
      have hh := hb2.mpr (Or.inl ⟨hR.1,hu'⟩)
      omega
    · right
      refine ⟨hL.1,?_,hL.2⟩
      by_contra! hu'
      have hh := hb2.mpr (Or.inr ⟨hL.1,hu'⟩)
      omega
  · intro h
    rcases h with hR|hL
    · refine ⟨?_,hc2.mpr (Or.inl ⟨hR.1,hR.2.1⟩)⟩
      by_contra! he
      have h2 : capture m d b (sampleCenter d k u)=2 := by omega
      rcases hb2.mp h2 with h'|h'
      · linarith [h'.2,hR.2.2]
      · linarith [h'.2,hR.2.1]
    · refine ⟨?_,hc2.mpr (Or.inr ⟨hL.1,hL.2.2⟩)⟩
      by_contra! he
      have h2 : capture m d b (sampleCenter d k u)=2 := by omega
      rcases hb2.mp h2 with h'|h'
      · linarith [h'.2,hL.2.2]
      · linarith [h'.2,hL.2.1]

/-- Right-neighbor noise interval, already inside the positive half of
the old sample window when c<2d. -/
def rightWindow (d b c : ℝ) : Set ℝ := Set.Icc (d-c/2) (b/2)

theorem rightWindow_length (d b c : ℝ) :
    volume.real (rightWindow d b c)=max 0 ((b+c)/2-d) := by
  unfold rightWindow
  rw [Measure.real,Real.volume_Icc,show b/2-(d-c/2)=(b+c)/2-d by ring]
  by_cases h : 0≤(b+c)/2-d
  · rw [ENNReal.toReal_ofReal h,max_eq_right h]
  · rw [ENNReal.ofReal_eq_zero.mpr (le_of_not_ge h),ENNReal.toReal_zero,max_eq_left (le_of_not_ge h)]

theorem rightWindow_subset {d b c : ℝ} (hb : 0≤b) (hbc : b≤c) (hc : c<2*d) :
    rightWindow d b b ⊆ rightWindow d b c ∧
      rightWindow d b c⊆Set.Icc (-b/2) (b/2) := by
  constructor <;> intro u hu <;> exact ⟨by linarith [hu.1],hu.2⟩

/-- Exact new-right-strip volume in the single-to-double transition. -/
theorem rightWindow_difference_length {d b c : ℝ} (hb : 0≤b) (hbc : b≤c)
    (hc : c<2*d) :
    volume.real (rightWindow d b c \ rightWindow d b b)=
      max 0 ((b+c)/2-d)-max 0 (b-d) := by
  have hh := (rightWindow_subset hb hbc hc).1
  rw [measureReal_sdiff hh (by unfold rightWindow;exact measurableSet_Icc)
      (by unfold rightWindow; exact measure_Icc_lt_top.ne),
      rightWindow_length,rightWindow_length]
  congr 2
  ring

end GridSqrt
