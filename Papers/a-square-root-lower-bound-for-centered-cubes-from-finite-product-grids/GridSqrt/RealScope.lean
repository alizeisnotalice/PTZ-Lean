import GridSqrt.MainLimit
import GridSqrt.ActualGridFinite
import GridSqrt.WeakFinite

/-! Literal real supremum, real optimal-constant and eventual real
inequality correspondence. This makes explicit why no infinity
normalization changes the statements. Draft only. -/
noncomputable section
open scoped Classical
namespace GridSqrt
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology

def admissibleSpacing (n m : ℕ) := {d : Point n // validSpacing m d}

def realGridValue {n m : ℕ} (d : admissibleSpacing n m) : ℝ :=
  ((m:ℝ)⁻¹)^n * volume.real (gridLevel m d.val)

def realGridBest (n m : ℕ) : ℝ :=
  sSup (Set.range (realGridValue (n:=n) (m:=m)))

def scaledGridReal (m n : ℕ) : ℝ := realGridBest n m / √(n:ℝ)

theorem admissibleSpacing_nonempty (n m : ℕ) (hm : 4≤m) :
    Nonempty (admissibleSpacing n m) := by
  refine ⟨⟨fun _=>1,fun _=>⟨le_rfl,?_⟩⟩⟩
  rw [←Real.rpow_zero (2:ℝ)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (P_pos hm).le

theorem realGridValue_eq_toReal {n m : ℕ} (d : admissibleSpacing n m) :
    realGridValue d = (weight n m*volume (gridLevel m d.val)).toReal := by
  unfold realGridValue weight
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  rfl

theorem realGridValue_nonneg {n m : ℕ} (d : admissibleSpacing n m) :
    0≤realGridValue d := by
  rw [realGridValue_eq_toReal]
  exact ENNReal.toReal_nonneg

theorem gridValue_le_gridBest {n m : ℕ} (d : admissibleSpacing n m) :
    weight n m*volume (gridLevel m d.val)≤gridBest n m :=
  le_iSup_of_le d.val (le_iSup_of_le d.property le_rfl)

theorem realGridBest_eq_toReal {n m : ℕ} (hn : 0<n) (hm : 4≤m) :
    realGridBest n m=(gridBest n m).toReal := by
  let S := Set.range (realGridValue (n:=n) (m:=m))
  letI := admissibleSpacing_nonempty n m hm
  have hS : S.Nonempty := Set.range_nonempty _
  have hb := gridBest_finite hn hm
  have hupper (d : admissibleSpacing n m) :
      realGridValue d≤(gridBest n m).toReal := by
    rw [realGridValue_eq_toReal]
    exact ENNReal.toReal_mono hb (gridValue_le_gridBest d)
  have hBdd : BddAbove S := by
    refine ⟨(gridBest n m).toReal,?_⟩
    rintro x ⟨d,rfl⟩;exact hupper d
  have hnonneg : 0≤sSup S := by
    obtain ⟨d⟩ := admissibleSpacing_nonempty n m hm
    exact (realGridValue_nonneg d).trans (le_csSup hBdd ⟨d,rfl⟩)
  apply le_antisymm
  · apply csSup_le hS
    rintro x ⟨d,rfl⟩; exact hupper d
  · have he : gridBest n m≤ENNReal.ofReal (sSup S) := by
      unfold gridBest
      apply iSup_le
      intro d
      apply iSup_le
      intro hd
      let e : admissibleSpacing n m := ⟨d,hd⟩
      have hterm : weight n m*volume (gridLevel m d)≠∞ :=
        ne_top_of_le_ne_top hb (gridValue_le_gridBest e)
      have hreal : realGridValue e≤sSup S := le_csSup hBdd ⟨e,rfl⟩
      rw [realGridValue_eq_toReal] at hreal
      have h := ENNReal.ofReal_le_ofReal hreal
      rw [ENNReal.ofReal_toReal hterm] at h
      exact h
    change (gridBest n m).toReal≤sSup S
    simpa [ENNReal.toReal_ofReal hnonneg] using ENNReal.toReal_mono ENNReal.ofReal_ne_top he

/-- Exact equivalence of supremum over all actual real admissible
spacings, not a finite substitute or a numerical grid sample. -/
theorem ofReal_realGridBest_eq {n m : ℕ} (hn : 0<n) (hm : 4≤m) :
    ENNReal.ofReal (realGridBest n m)=gridBest n m := by
  rw [realGridBest_eq_toReal hn hm,ENNReal.ofReal_toReal (gridBest_finite hn hm)]

theorem scaledGridReal_eq {n m : ℕ} (hn : 0<n) (hm : 4≤m) :
    ENNReal.ofReal (scaledGridReal m n)=scaledGrid m n := by
  unfold scaledGridReal scaledGrid
  rw [ENNReal.ofReal_div_of_pos (Real.sqrt_pos.mpr (by exact_mod_cast hn)),
    ofReal_realGridBest_eq hn hm]

/-- Fully real eventual formulation, equivalent to the original
liminf lower bound even if the asymptotic liminf is +infinity. -/
theorem paper_grid_real_eventual {m : ℕ} (hm : 4≤m) (c : ℝ)
    (hc : c<L (P m)) :
    ∀ᶠ n : ℕ in atTop,c<scaledGridReal m n := by
  by_cases hc0 : c<0
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have h0 : 0≤realGridBest n m := by rw [realGridBest_eq_toReal hn hm];exact ENNReal.toReal_nonneg
    exact hc0.trans_le (div_nonneg h0 (Real.sqrt_nonneg _))
  · have hL : 0<L (P m) := lt_of_le_of_lt (le_of_not_gt hc0) hc
    have he : ENNReal.ofReal c<Filter.liminf (scaledGrid m) atTop :=
      ((ENNReal.ofReal_lt_ofReal_iff hL).mpr hc).trans_le (actual_grid_liminf hm)
    filter_upwards [eventually_lt_of_lt_liminf he,eventually_gt_atTop (0:ℕ)] with n hh hn
    rw [←scaledGridReal_eq hn hm] at hh
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_of_not_gt hc0)).mp hh

/-- True real weak constants and their infimum. The bridge uses only
the usual nonempty admissible constant set, never an assumed lower
bound or a replacement maximal operator. -/
def realWeakConstants (n : ℕ) : Set ℝ :=
  {C | 0≤C ∧ weakAdmissible n (ENNReal.ofReal C)}

def realBest (n : ℕ) : ℝ := sInf (realWeakConstants n)

theorem best_le_realAdmissible {n : ℕ} {C : ℝ}
    (hC : weakAdmissible n (ENNReal.ofReal C)) :
    best n≤ENNReal.ofReal C :=
  iInf_le_of_le (ENNReal.ofReal C) (iInf_le _ hC)

theorem best_finite_of_realAdmissible {n : ℕ}
    (hne : (realWeakConstants n).Nonempty) : best n≠∞ := by
  obtain ⟨C,hC⟩ := hne
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (best_le_realAdmissible hC.2)

theorem ofReal_realBest_eq {n : ℕ} (hne : (realWeakConstants n).Nonempty) :
    ENNReal.ofReal (realBest n)=best n := by
  have hB : best n≠∞ := best_finite_of_realAdmissible hne
  have hbd : BddBelow (realWeakConstants n) := ⟨0,fun C hC=>hC.1⟩
  have hnonneg : 0≤realBest n := le_csInf hne (fun C hC=>hC.1)
  apply le_antisymm
  · unfold best
    apply le_iInf
    intro C
    apply le_iInf
    intro hC
    by_cases htop : C=∞
    · rw [htop];exact le_top
    · have hC' : C.toReal∈realWeakConstants n := by
        refine ⟨ENNReal.toReal_nonneg,?_⟩
        rw [ENNReal.ofReal_toReal htop]
        exact hC
      have hle : realBest n≤C.toReal := csInf_le hbd hC'
      exact (ENNReal.ofReal_le_ofReal hle).trans_eq (ENNReal.ofReal_toReal htop)
  · rw [←ENNReal.ofReal_toReal hB]
    apply ENNReal.ofReal_le_ofReal
    exact le_csInf hne fun C hC=>by
      have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top (best_le_realAdmissible hC.2)
      simpa [ENNReal.toReal_ofReal hC.1] using he

/-- Fully real unconditional lower bound for every admissible weak
constant in sufficiently high dimension. No existence premise is
added to the lower-bound claim; choosing the optimal real constants
recovers the original paper's limiting inequality. -/
theorem paper_main_real_eventual (c : ℝ) (hc : c<L limitP) :
    ∀ᶠ n : ℕ in atTop, ∀ C : ℝ, 0≤C →
      weakAdmissible n (ENNReal.ofReal C) → c*√(n:ℝ)≤C := by
  by_cases hc0 : c≤0
  · exact Eventually.of_forall fun n C hC _=>
      (mul_nonpos_of_nonpos_of_nonneg hc0 (Real.sqrt_nonneg _)).trans hC
  · have hc' := lt_of_not_ge hc0
    have hL := hc'.trans hc
    have he : ENNReal.ofReal c<Filter.liminf scaledBest atTop :=
      ((ENNReal.ofReal_lt_ofReal_iff hL).mpr hc).trans_le paper_theorem_1_1.1
    filter_upwards [eventually_lt_of_lt_liminf he,eventually_gt_atTop (0:ℕ)]
      with n hlim hn C hC hadm
    have hs : 0<√(n:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    have h' : ENNReal.ofReal c≤ENNReal.ofReal C/ENNReal.ofReal (√(n:ℝ)) :=
      hlim.le.trans (ENNReal.div_le_div_right (best_le_realAdmissible hadm) _)
    have h'' : ENNReal.ofReal c*ENNReal.ofReal (√(n:ℝ))≤ENNReal.ofReal C :=
      (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr hs))
        (Or.inl ENNReal.ofReal_ne_top)).mp h'
    rw [←ENNReal.ofReal_mul hc'.le] at h''
    exact (ENNReal.ofReal_le_ofReal_iff hC).mp h''

/-- A genuine finite admissible weak constant in each positive
dimension, following from cube Vitali and actual volume. -/
theorem realWeakConstants_nonempty {n : ℕ} (hn : 0<n) :
    (realWeakConstants n).Nonempty :=
  ⟨(4:ℝ)^n,by positivity,weakAdmissible_four_pow hn⟩

theorem best_finite {n : ℕ} (hn : 0<n) : best n≠∞ :=
  best_finite_of_realAdmissible (realWeakConstants_nonempty hn)

/-- Actual optimal real weak constant agrees with its extended-real
formalization for every positive dimension, unconditionally. -/
theorem ofReal_realBest_eq_positiveDim {n : ℕ} (hn : 0<n) :
    ENNReal.ofReal (realBest n)=best n :=
  ofReal_realBest_eq (realWeakConstants_nonempty hn)

/-- The infimum is genuinely the least admissible constant, not merely
an infimum of values with no guaranteed inequality at the optimum. -/
theorem best_weakAdmissible {n : ℕ} (hn : 0<n) : weakAdmissible n (best n) := by
  intro f hf lam hlam
  let mass := ENNReal.ofReal (∫ x,|f x| ∂volume)
  let lhs := ENNReal.ofReal lam*volume {x | ENNReal.ofReal lam<maximal f x}
  change lhs≤best n*mass
  by_cases hz : mass=0
  · have hw := weakAdmissible_four_pow hn f hf lam hlam
    change lhs≤ENNReal.ofReal ((4:ℝ)^n)*mass at hw
    simpa only [hz,mul_zero] using hw
  · have ht : mass≠∞ := ENNReal.ofReal_ne_top
    have hbound : lhs/mass≤best n := by
      unfold best
      apply le_iInf
      intro C
      apply le_iInf
      intro hC
      apply (ENNReal.div_le_iff_le_mul (Or.inl hz) (Or.inl ht)).mpr
      exact hC f hf lam hlam
    exact (ENNReal.div_le_iff_le_mul (Or.inl hz) (Or.inl ht)).mp hbound

theorem realBest_isLeast {n : ℕ} (hn : 0<n) :
    IsLeast (realWeakConstants n) (realBest n) := by
  have hne := realWeakConstants_nonempty hn
  have hbd : BddBelow (realWeakConstants n) := ⟨0,fun C hC=>hC.1⟩
  have hnonneg : 0≤realBest n := le_csInf hne (fun C hC=>hC.1)
  refine ⟨⟨hnonneg,?_⟩,fun C hC=>csInf_le hbd hC⟩
  rw [ofReal_realBest_eq_positiveDim hn]
  exact best_weakAdmissible hn

/-- Exact real formulation of the first paper claim. Quantification
over c below the limiting constant also covers an infinite liminf. -/
theorem paper_main_realBest_eventual (c : ℝ) (hc : c<L limitP) :
    ∀ᶠ n : ℕ in atTop, c<realBest n/√(n:ℝ) := by
  let c' := (c+L limitP)/2
  have hc' : c<c' ∧ c'<L limitP := ⟨by unfold c';linarith,by unfold c';linarith⟩
  filter_upwards [paper_main_real_eventual c' hc'.2,eventually_gt_atTop (0:ℕ)]
    with n h hn
  have hs : 0<√(n:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hr : c'*√(n:ℝ)≤realBest n :=
    le_csInf (realWeakConstants_nonempty hn) (fun C hC=>h C hC.1 hC.2)
  exact hc'.1.trans_le ((le_div_iff₀ hs).mpr hr)

end GridSqrt
