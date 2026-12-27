import Caloric.ActualDimensions
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! The literal spatial Cantor series and nested absorbing targets
of the public lower construction. Finite prefix covers prove length
zero; independent stationary random clocks are a separate obligation.
Draft. -/
noncomputable section
open scoped ENNReal NNReal Topology BigOperators MeasureTheory
namespace Caloric.Actual
open Set Filter Real MeasureTheory

abbrev BinaryStream := ℕ→Bool

def digit (b : Bool) : ℝ := if b then 1 else 0

theorem digit_mem_Icc (b : Bool) : digit b∈Icc (0:ℝ) 1 := by cases b<;>simp [digit]

def cantorValue (b ρ : ℝ) (e : BinaryStream) :=
  -b*∑' i : ℕ,digit (e i)*ρ^i

def absorbingCantor (b ρ : ℝ) : Set ℝ := range (cantorValue b ρ)

theorem cantorDigit_summable {ρ : ℝ} (hρ : 0≤ρ) (hρ1 : ρ<1) (e : BinaryStream) :
    Summable (fun i : ℕ=>digit (e i)*ρ^i) :=
  (summable_geometric_of_lt_one hρ hρ1).of_nonneg_of_le
    (fun i=>mul_nonneg (digit_mem_Icc (e i)).1 (pow_nonneg hρ _))
    (fun i=>mul_le_of_le_one_left (pow_nonneg hρ _) (digit_mem_Icc (e i)).2)

theorem cantorValue_continuous (b : ℝ) {ρ : ℝ} (hρ : 0≤ρ) (hρ1 : ρ<1) :
    Continuous (cantorValue b ρ) := by
  unfold cantorValue
  apply continuous_const.mul
  refine continuous_tsum (f:=fun i (x:BinaryStream)=>digit (x i)*ρ^i) (fun i=>?_) (summable_geometric_of_lt_one hρ hρ1) (fun i e=>?_)
  ·
    have hd : Continuous digit := continuous_of_discreteTopology
    exact (hd.comp (show Continuous (fun x : BinaryStream=>x i) from continuous_apply i)).mul continuous_const
  · rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (digit_mem_Icc (e i)).1 (pow_nonneg hρ _))]
    exact mul_le_of_le_one_left (pow_nonneg hρ _) (digit_mem_Icc (e i)).2

theorem absorbingCantor_compact (b : ℝ) {ρ : ℝ} (hρ : 0≤ρ) (hρ1 : ρ<1) :
    IsCompact (absorbingCantor b ρ) :=
  isCompact_range (cantorValue_continuous b hρ hρ1)

theorem absorbingCantor_nonempty (b ρ : ℝ) : (absorbingCantor b ρ).Nonempty :=
  ⟨cantorValue b ρ (fun _=>false),mem_range_self _⟩

def cantorPrefix {k : ℕ} (b ρ : ℝ) (e : Fin k→Bool) :=
  -b*∑ i : Fin k,digit (e i)*ρ^(i:ℕ)

def cantorPieceBox {k : ℕ} (b ρ : ℝ) (e : Fin k→Bool) : Set ℝ :=
  Icc (cantorPrefix b ρ e-b*ρ^k/(1-ρ)) (cantorPrefix b ρ e)

def cantorPiece {k : ℕ} (b ρ : ℝ) (e : Fin k→Bool) : Set ℝ :=
  cantorValue b ρ '' {u : BinaryStream | ∀ i : Fin k,u i=e i}

theorem cantor_tail_bounds {ρ : ℝ} (hρ : 0≤ρ) (hρ1 : ρ<1)
    (u : BinaryStream) (k : ℕ) :
    0≤(∑' i : ℕ,digit (u (i+k))*ρ^(i+k)) ∧
      (∑' i : ℕ,digit (u (i+k))*ρ^(i+k))≤ρ^k/(1-ρ) := by
  constructor
  · exact tsum_nonneg (fun i=>mul_nonneg (digit_mem_Icc _).1 (pow_nonneg hρ _))
  · have hs := (cantorDigit_summable hρ hρ1 u).comp_injective (i:=fun i:ℕ=>i+k) (fun i j hij=>Nat.add_right_cancel hij)
    have hgeo : Summable (fun i : ℕ=>ρ^(i+k)) := by
      simp_rw [pow_add]
      exact (summable_geometric_of_lt_one hρ hρ1).mul_right _
    have hb := hs.tsum_le_tsum (fun i=>mul_le_of_le_one_left (pow_nonneg hρ _) (digit_mem_Icc _).2) hgeo
    simp_rw [pow_add] at hb
    rw [tsum_mul_right,tsum_geometric_of_lt_one hρ hρ1] at hb
    simpa [pow_add,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using hb

theorem cantorValue_prefix_tail {ρ : ℝ} (hρ : 0≤ρ) (hρ1 : ρ<1)
    (b : ℝ) (u : BinaryStream) (k : ℕ) :
    cantorValue b ρ u=
      cantorPrefix b ρ (fun i : Fin k=>u i)-b*(∑' i : ℕ,digit (u (i+k))*ρ^(i+k)) := by
  unfold cantorValue cantorPrefix
  rw [←(cantorDigit_summable hρ hρ1 u).sum_add_tsum_nat_add k,←Fin.sum_univ_eq_sum_range]
  ring

theorem cantorPiece_subset_box {b ρ : ℝ} (hb : 0≤b) (hρ : 0≤ρ) (hρ1 : ρ<1)
    {k : ℕ} (e : Fin k→Bool) : cantorPiece b ρ e⊆cantorPieceBox b ρ e := by
  rintro _ ⟨u,hu,rfl⟩
  have hprefix : (fun i : Fin k=>u i)=e := funext hu
  rw [cantorValue_prefix_tail hρ hρ1,hprefix]
  have h := cantor_tail_bounds hρ hρ1 u k
  unfold cantorPieceBox
  refine ⟨?_,?_⟩
  · exact sub_le_sub_left (by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left h.2 hb) _
  · exact sub_le_self _ (mul_nonneg hb h.1)

theorem absorbingCantor_eq_union_pieces (b ρ : ℝ) (k : ℕ) :
    absorbingCantor b ρ=⋃ e : Fin k→Bool,cantorPiece b ρ e := by
  ext x
  constructor
  · rintro ⟨u,rfl⟩
    exact mem_iUnion.mpr ⟨fun i=>u i,⟨u,fun _=>rfl,rfl⟩⟩
  · intro hx
    obtain ⟨e,u,hu,he⟩ := mem_iUnion.mp hx
    exact ⟨u,he⟩

theorem cantorPieceBox_volume {b ρ : ℝ} (hb : 0≤b) (hρ : 0≤ρ) (hρ1 : ρ<1)
    {k : ℕ} (e : Fin k→Bool) :
    volume (cantorPieceBox b ρ e)=ENNReal.ofReal (b*ρ^k/(1-ρ)) := by
  unfold cantorPieceBox
  rw [Real.volume_Icc]
  congr 1
  ring

theorem absorbingCantor_volume_bound {b ρ : ℝ} (hb : 0≤b) (hρ : 0≤ρ) (hρ1 : ρ<1)
    (k : ℕ) :
    volume (absorbingCantor b ρ)≤ENNReal.ofReal (b*(2*ρ)^k/(1-ρ)) := by
  classical
  have hsub : absorbingCantor b ρ⊆⋃ e : Fin k→Bool,cantorPieceBox b ρ e := by
    rw [absorbingCantor_eq_union_pieces _ _ k]
    exact iUnion_mono (fun e=>cantorPiece_subset_box hb hρ hρ1 e)
  calc
    _≤volume (⋃ e : Fin k→Bool,cantorPieceBox b ρ e) := measure_mono hsub
    _≤∑' e : Fin k→Bool,volume (cantorPieceBox b ρ e) := measure_iUnion_le _
    _=ENNReal.ofReal (b*(2*ρ)^k/(1-ρ)) := by
      simp_rw [cantorPieceBox_volume hb hρ hρ1,tsum_fintype,Finset.sum_const,nsmul_eq_mul,
        Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
      rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity)]
      congr 1
      push_cast
      rw [mul_pow]
      ring

/-- Genuine length zero of the actual compact series-Cantor set. -/
theorem absorbingCantor_volume_zero {b ρ : ℝ} (hb : 0≤b) (hρ : 0≤ρ) (hρh : ρ<1/2) :
    volume (absorbingCantor b ρ)=0 := by
  have hρ1 : ρ<1 := by linarith
  have hT : Tendsto (fun k : ℕ=>ENNReal.ofReal (b*(2*ρ)^k/(1-ρ))) atTop (𝓝 0) := by
    have hReal : Tendsto (fun k:ℕ=>b*(2*ρ)^k/(1-ρ)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0≤2*ρ)
        (by linarith : 2*ρ<1)).const_mul b).div_const (1-ρ)
    simpa only [Function.comp_def,ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hReal
  exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hT
    (Eventually.of_forall (absorbingCantor_volume_bound hb hρ hρ1))) zero_le

/-- Physical open windows indexed by an arbitrary two-sided onset
process. All window endpoints are excluded from the announced open
set, exactly as in the manuscript. -/
def clockOpenWindows (ℓ : ℝ) (onset : ℤ→ℝ) : Set ℝ :=
  ⋃ j : ℤ,Ioo (onset j) (onset j+ℓ)

theorem clockOpenWindows_open (ℓ : ℝ) (onset : ℤ→ℝ) :
    IsOpen (clockOpenWindows ℓ onset) := isOpen_iUnion (fun _=>isOpen_Ioo)

def clockLevelOpen (ρ : ℝ) (onsets : ℕ→ℤ→ℝ) (j : ℕ) : Set ℝ :=
  clockOpenWindows ((ρ^j)^2) (onsets j)

def finiteAbsorbingTimes (ρ : ℝ) (onsets : ℕ→ℤ→ℝ) (k : ℕ) : Set ℝ :=
  ⋂ j∈Finset.range k,(clockLevelOpen ρ onsets j)ᶜ

def infiniteAbsorbingTimes (ρ : ℝ) (onsets : ℕ→ℤ→ℝ) : Set ℝ :=
  ⋂ j : ℕ,(clockLevelOpen ρ onsets j)ᶜ

def finiteAbsorbingTarget (b ρ : ℝ) (onsets : ℕ→ℤ→ℝ) (k : ℕ) : Set (ℝ×ℝ) :=
  absorbingCantor b ρ ×ˢ finiteAbsorbingTimes ρ onsets k

def infiniteAbsorbingTarget (b ρ : ℝ) (onsets : ℕ→ℤ→ℝ) : Set (ℝ×ℝ) :=
  absorbingCantor b ρ ×ˢ infiniteAbsorbingTimes ρ onsets

theorem finiteAbsorbingTarget_closed (b : ℝ) {ρ : ℝ} (hρ : 0≤ρ) (hρ1 : ρ<1)
    (onsets : ℕ→ℤ→ℝ) (k : ℕ) : IsClosed (finiteAbsorbingTarget b ρ onsets k) :=
  (absorbingCantor_compact b hρ hρ1).isClosed.prod
    (isClosed_iInter (fun _=>isClosed_iInter (fun _=>(clockOpenWindows_open _ _).isClosed_compl)))

theorem infiniteAbsorbingTarget_closed (b : ℝ) {ρ : ℝ} (hρ : 0≤ρ) (hρ1 : ρ<1)
    (onsets : ℕ→ℤ→ℝ) : IsClosed (infiniteAbsorbingTarget b ρ onsets) :=
  (absorbingCantor_compact b hρ hρ1).isClosed.prod
    (isClosed_iInter (fun _=>(clockOpenWindows_open _ _).isClosed_compl))

theorem finiteAbsorbingTarget_antitone (b ρ : ℝ) (onsets : ℕ→ℤ→ℝ) :
    Antitone (finiteAbsorbingTarget b ρ onsets) := by
  intro j k hjk
  apply Set.prod_mono subset_rfl
  intro t ht
  apply mem_iInter.mpr
  intro i
  apply mem_iInter.mpr
  intro hi
  exact mem_iInter.mp (mem_iInter.mp ht i) (Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hjk))

theorem infiniteAbsorbingTarget_eq_iInter (b ρ : ℝ) (onsets : ℕ→ℤ→ℝ) :
    infiniteAbsorbingTarget b ρ onsets=⋂ k : ℕ,finiteAbsorbingTarget b ρ onsets k := by
  ext z
  simp only [infiniteAbsorbingTarget,finiteAbsorbingTarget,infiniteAbsorbingTimes,finiteAbsorbingTimes,
    mem_prod,mem_iInter]
  constructor
  · rintro ⟨hx,ht⟩ k
    exact ⟨hx,fun j _=>ht j⟩
  · intro h
    exact ⟨(h 0).1,fun j=>(h (j+1)).2 j (Finset.mem_range.mpr (Nat.lt_succ_self j))⟩

end Caloric.Actual
