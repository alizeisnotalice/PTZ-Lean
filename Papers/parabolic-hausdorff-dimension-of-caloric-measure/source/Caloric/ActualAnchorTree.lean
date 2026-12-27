import Caloric.ActualAnchorDigits
import Caloric.ActualAnchorRetain
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

/-! Draft genuine infinite retained-interval tree. Every branch
limit is a physical time, and its distribution is the actual
pushforward of independent finite uniform choices. -/
noncomputable section
open scoped ENNReal Topology BigOperators
namespace Caloric.Actual
open Set Real Filter MeasureTheory Finset Metric

def anchorRad (B j : ℕ) : ℝ := (B:ℝ)⁻¹^j

def anchorLeft {K B : ℕ} (pick : ℕ→ℝ→Fin K↪Fin B) (a : ℝ)
    (ω : AnchorDigits K) : ℕ→ℝ
  | 0=>a
  | j+1=>anchorLeft pick a ω j+
      ((pick j (anchorLeft pick a ω j) (ω j):Fin B):ℕ)*anchorRad B (j+1)

def anchorRight {K B : ℕ} (pick : ℕ→ℝ→Fin K↪Fin B) (a : ℝ)
    (ω : AnchorDigits K) (j : ℕ) : ℝ :=
  anchorLeft pick a ω j+anchorRad B j

theorem anchorRad_pos {B : ℕ} (hB : 0<B) (j : ℕ) : 0<anchorRad B j := by
  unfold anchorRad;positivity

theorem anchorRad_succ_mul {B : ℕ} (hB : 0<B) (j : ℕ) :
    (B:ℝ)*anchorRad B (j+1)=anchorRad B j := by
  unfold anchorRad
  rw [pow_succ,←mul_assoc,mul_comm (B:ℝ),mul_assoc,mul_inv_cancel₀ (by exact_mod_cast hB.ne'),mul_one]

theorem anchorLeft_monotone {K B : ℕ} (hB : 0<B)
    (pick : ℕ→ℝ→Fin K↪Fin B) (a : ℝ) (ω : AnchorDigits K) :
    Monotone (anchorLeft pick a ω) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [anchorLeft]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (anchorRad_pos hB _).le)

theorem anchorRight_antitone {K B : ℕ} (hB : 0<B)
    (pick : ℕ→ℝ→Fin K↪Fin B) (a : ℝ) (ω : AnchorDigits K) :
    Antitone (anchorRight pick a ω) := by
  apply antitone_nat_of_succ_le
  intro j
  unfold anchorRight
  rw [anchorLeft,←anchorRad_succ_mul hB j]
  have hd : (((pick j (anchorLeft pick a ω j) (ω j):Fin B):ℕ):ℝ)+1≤B := by
    exact_mod_cast Nat.succ_le_of_lt (pick j (anchorLeft pick a ω j) (ω j)).isLt
  nlinarith [mul_le_mul_of_nonneg_right hd (anchorRad_pos hB (j+1)).le]

def anchorLimit {K B : ℕ} (pick : ℕ→ℝ→Fin K↪Fin B) (a : ℝ)
    (ω : AnchorDigits K) := sSup (range (anchorLeft pick a ω))

theorem anchorLeft_le_right_all {K B : ℕ} (hB : 0<B)
    (pick : ℕ→ℝ→Fin K↪Fin B) (a : ℝ) (ω : AnchorDigits K) (j k : ℕ) :
    anchorLeft pick a ω j≤anchorRight pick a ω k := by
  have h0 (j : ℕ) : anchorLeft pick a ω j≤anchorRight pick a ω j :=
    le_add_of_nonneg_right (anchorRad_pos hB _).le
  by_cases hj:j≤k
  · exact (anchorLeft_monotone hB pick a ω hj).trans (h0 k)
  · exact (h0 j).trans (anchorRight_antitone hB pick a ω (le_of_not_ge hj))

theorem anchorLimit_bounds {K B : ℕ} (hB : 0<B)
    (pick : ℕ→ℝ→Fin K↪Fin B) (a : ℝ) (ω : AnchorDigits K) (j : ℕ) :
    anchorLimit pick a ω∈Icc (anchorLeft pick a ω j) (anchorRight pick a ω j) := by
  have hb : BddAbove (range (anchorLeft pick a ω)) :=
    ⟨anchorRight pick a ω 0,by rintro _ ⟨k,rfl⟩;exact anchorLeft_le_right_all hB pick a ω k 0⟩
  exact ⟨le_csSup hb (mem_range_self _),
    csSup_le (range_nonempty _) (by rintro _ ⟨k,rfl⟩;exact anchorLeft_le_right_all hB pick a ω k j)⟩

theorem anchorLeft_prefix_congr {K B : ℕ} (pick : ℕ→ℝ→Fin K↪Fin B)
    (a : ℝ) {ω τ : AnchorDigits K} (j : ℕ)
    (h : ∀ k<j,ω k=τ k) :
    anchorLeft pick a ω j=anchorLeft pick a τ j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hp := ih (fun k hk=>h k (hk.trans (Nat.lt_succ_self j)))
    rw [anchorLeft,anchorLeft,hp,h j (Nat.lt_succ_self j)]

def anchorGridIndex {K B : ℕ} (pick : ℕ→ℝ→Fin K↪Fin B) (a : ℝ)
    (ω : AnchorDigits K) : ℕ→ℕ
  | 0=>0
  | j+1=>B*anchorGridIndex pick a ω j+
      (pick j (anchorLeft pick a ω j) (ω j):Fin B).val

theorem anchorLeft_grid {K B : ℕ} (hB : 0<B) (pick : ℕ→ℝ→Fin K↪Fin B)
    (a : ℝ) (ω : AnchorDigits K) (j : ℕ) :
    anchorLeft pick a ω j=a+(anchorGridIndex pick a ω j:ℝ)*anchorRad B j := by
  induction j with
  | zero => simp [anchorLeft,anchorGridIndex]
  | succ j ih =>
    rw [anchorLeft,anchorGridIndex]
    push_cast
    rw [ih,←anchorRad_succ_mul hB j]
    ring

theorem anchorGridIndex_injective_prefix {K B : ℕ} (hB : 0<B)
    (pick : ℕ→ℝ→Fin K↪Fin B) (a : ℝ) {ω τ : AnchorDigits K} (j : ℕ)
    (he : anchorGridIndex pick a ω j=anchorGridIndex pick a τ j) :
    ∀ k<j,ω k=τ k := by
  induction j with
  | zero => intro k hk;omega
  | succ j ih =>
    let d (σ : AnchorDigits K) := (pick j (anchorLeft pick a σ j) (σ j):Fin B).val
    have hd (σ : AnchorDigits K) : d σ<B := (pick j (anchorLeft pick a σ j) (σ j)).isLt
    change B*anchorGridIndex pick a ω j+d ω=B*anchorGridIndex pick a τ j+d τ at he
    have hm := congrArg (· % B) he
    simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt (hd ω),Nat.mod_eq_of_lt (hd τ)] at hm
    have hf : anchorGridIndex pick a ω j=anchorGridIndex pick a τ j := by
      rw [hm] at he
      exact Nat.eq_of_mul_eq_mul_left hB (Nat.add_right_cancel he)
    have hp := ih hf
    have hL := anchorLeft_prefix_congr pick a j hp
    have heq : pick j (anchorLeft pick a ω j) (ω j)=pick j (anchorLeft pick a ω j) (τ j) := by
      apply Fin.ext
      change d ω=_
      rw [hL]
      exact hm
    intro k hk
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hk|he

    · exact hp k hk
    · rw [he]
      exact (pick j (anchorLeft pick a ω j)).injective heq

theorem anchorLeft_prefix_injective {K B : ℕ} (hB : 0<B)
    (pick : ℕ→ℝ→Fin K↪Fin B) (a : ℝ) {ω τ : AnchorDigits K} (j : ℕ)
    (he : anchorLeft pick a ω j=anchorLeft pick a τ j) :
    ∀ k<j,ω k=τ k := by
  rw [anchorLeft_grid hB,anchorLeft_grid hB] at he
  have h := mul_right_cancel₀ (anchorRad_pos hB j).ne' (add_left_cancel he)
  exact anchorGridIndex_injective_prefix hB pick a j (by exact_mod_cast h)

def anchorExtend {K : ℕ} [NeZero K] {j : ℕ} (e : Fin j→Fin K) : AnchorDigits K :=
  fun i=>if h:i<j then e ⟨i,h⟩ else 0

theorem anchorExtend_prefix {K : ℕ} [NeZero K] {j : ℕ} (e : Fin j→Fin K) (i : Fin j) :
    anchorExtend e i=e i := by simp [anchorExtend,i.isLt]

theorem anchorLeft_measurable {K B : ℕ} [NeZero K]
    (pick : ℕ→ℝ→Fin K↪Fin B) (a : ℝ) (j : ℕ) :
    Measurable (fun ω=>anchorLeft pick a ω j) := by
  classical
  let F (e : Fin j→Fin K) : AnchorDigits K→ℝ :=
    (anchorPrefixCylinder j e).indicator (fun _=>anchorLeft pick a (anchorExtend e) j)
  have hF : ∀ e,Measurable (F e) := fun e=>measurable_const.indicator (anchorPrefixCylinder_measurable j e)
  have hEq : (fun ω=>anchorLeft pick a ω j)=fun ω=>∑ e : Fin j→Fin K,F e ω := by
    funext ω
    let e (i : Fin j) := ω i
    have hp : ω∈anchorPrefixCylinder j e := fun _=>rfl
    rw [Finset.sum_eq_single e]
    · unfold F
      rw [indicator_of_mem hp]
      exact anchorLeft_prefix_congr pick a j (fun k hk=>by
        simpa [e] using (anchorExtend_prefix e ⟨k,hk⟩).symm)
    · intro f hf hfe
      apply indicator_of_notMem
      intro h
      apply hfe
      funext i
      exact (h i).symm
    · simp
  rw [hEq]
  exact Finset.measurable_sum _ (fun e _=>hF e)

theorem anchorRad_tendsto {B : ℕ} (hB : 1<B) :
    Tendsto (anchorRad B) atTop (𝓝 0) := by
  unfold anchorRad
  apply tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hB)

theorem anchorLimit_tendsto {K B : ℕ} (hB : 1<B)
    (pick : ℕ→ℝ→Fin K↪Fin B) (a : ℝ) (ω : AnchorDigits K) :
    Tendsto (anchorLeft pick a ω) atTop (𝓝 (anchorLimit pick a ω)) := by
  have hp : 0<B := zero_lt_one.trans hB
  apply tendsto_iff_dist_tendsto_zero.2
  apply squeeze_zero (fun j=>dist_nonneg)
    (fun j=>by
      rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (anchorLimit_bounds hp pick a ω j).1)]
      have h := (anchorLimit_bounds hp pick a ω j).2
      unfold anchorRight at h
      linarith)
    (anchorRad_tendsto hB)

theorem anchorLimit_measurable {K B : ℕ} [NeZero K] (hB : 1<B)
    (pick : ℕ→ℝ→Fin K↪Fin B) (a : ℝ) :
    Measurable (anchorLimit pick a) := by
  apply measurable_of_tendsto_metrizable (anchorLeft_measurable pick a)
  exact tendsto_pi_nhds.2 (anchorLimit_tendsto hB pick a)

def anchorTimeMeasure {K B : ℕ} (pick : ℕ→ℝ→Fin K↪Fin B) (a : ℝ) :=
  Measure.map (anchorLimit pick a) (anchorDigitMeasure K)

theorem anchorTimeMeasure_probability {K B : ℕ} [NeZero K] (hB : 1<B)
    (pick : ℕ→ℝ→Fin K↪Fin B) (a : ℝ) :
    IsProbabilityMeasure (anchorTimeMeasure pick a) :=
  (Measure.isProbabilityMeasure_map_iff (anchorLimit_measurable hB pick a).aemeasurable).2 inferInstance

end Caloric.Actual
