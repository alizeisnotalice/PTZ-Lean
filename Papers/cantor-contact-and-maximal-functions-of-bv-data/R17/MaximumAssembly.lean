import R17.BallBandGradient
import R17.ProductIBP

namespace R17
open Finset Set MeasureTheory Real Filter
open scoped BigOperators ENNReal NNReal Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {d:ℕ} {ι:Type*} [DecidableEq ι]

/-- Actual maximum of a finite nonempty family of functions, not an
abstract selected-component assumption. -/
def finiteMaximum (I:Finset ι) (G:ι→X d→ℝ) (x:X d):ℝ :=
  sSup ((fun i=>G i x) '' (I:Set ι))

lemma max_bddAbove {I:Finset ι} (G:ι→X d→ℝ) (x:X d) :
    BddAbove ((fun i=>G i x) '' (I:Set ι)):= (I.finite_toSet.image _).bddAbove

lemma finiteMaximum_ge {I:Finset ι} (G:ι→X d→ℝ) (x:X d) {i:ι} (hi:i∈I) :
    G i x≤finiteMaximum I G x :=
  le_csSup (max_bddAbove G x) ⟨i,hi,rfl⟩

lemma finiteMaximum_exists_active {I:Finset ι} (hI:I.Nonempty) (G:ι→X d→ℝ) (x:X d) :
    ∃i∈I,finiteMaximum I G x=G i x := by
  obtain ⟨i,hi,hmax⟩:=I.exists_max_image (fun i=>G i x) hI
  refine ⟨i,hi,le_antisymm ?_ (finiteMaximum_ge G x hi)⟩
  apply csSup_le ( (show (I:Set ι).Nonempty from hI).image _ )
  rintro t ⟨j,hj,rfl⟩
  exact hmax j hj

theorem finiteMaximum_lipschitz {I:Finset ι} (hI:I.Nonempty) {G:ι→X d→ℝ}
    {K:ℝ≥0} (hG:∀i∈I,LipschitzWith K (G i)) :
    LipschitzWith K (finiteMaximum I G) := by
  have haux (x y:X d):finiteMaximum I G x-finiteMaximum I G y≤(K:ℝ)*dist x y := by
    obtain ⟨i,hi,hmax⟩:=finiteMaximum_exists_active hI G x
    have H:=finiteMaximum_ge G y hi
    have HDist:|G i x-G i y|≤(K:ℝ)*dist x y:=by
      simpa [Real.dist_eq] using (hG i hi).dist_le_mul x y
    linarith [(le_abs_self _).trans HDist]
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq]
  apply abs_le.mpr
  constructor
  · have hh := haux y x
    rw [dist_comm] at hh
    linarith only [hh]
  · exact haux x y

def reverseConeError (n p:X d) (γ:ℝ):ℝ:=
  if @inner ℝ _ _ n p ≤ γ*‖p‖ then ‖p‖ else 0

lemma reverseConeError_nonneg (n p:X d) (γ:ℝ):0≤reverseConeError n p γ:=by
  unfold reverseConeError;split_ifs <;> positivity

lemma cone_component_bound {n p:X d} (hn:‖n‖=1) {γ:ℝ} (hγ:0≤γ) :
    γ*‖p‖≤@inner ℝ _ _ n p+(1+γ)*reverseConeError n p γ := by
  unfold reverseConeError
  split_ifs with H
  · have h := abs_real_inner_le_norm n p
    rw [hn,one_mul] at h
    linarith [(abs_le.mp h).1]
  · rw [mul_zero,add_zero]
    exact le_of_not_ge H

/-- The actual maximum's gradient is controlled by the signed derivative
in a common direction and the TRUE selected components' reverse cone
errors, as used for each constant segment of a direction history. -/
theorem finiteMaximum_cone_bound [Nonempty (Fin d)] {I:Finset ι} (hI:I.Nonempty)
    {G:ι→X d→ℝ} {x p n:X d} {p_i:ι→X d}
    (hmax:HasGradientAt (finiteMaximum I G) p x)
    (hgrad:∀i∈I,HasGradientAt (G i) (p_i i) x)
    (hn:‖n‖=1) {γ:ℝ} (hγ:0≤γ) :
    γ*‖p‖≤@inner ℝ _ _ n p+(1+γ)*∑ i∈I,reverseConeError n (p_i i) γ := by
  obtain ⟨i,hi,he⟩:=finiteMaximum_exists_active hI G x
  have hp := equal_gradient_of_touching hmax (hgrad i hi) (fun y=>finiteMaximum_ge G y hi) he
  have hC:=cone_component_bound (p:=p) hn hγ
  have hB : reverseConeError n p γ≤∑ i∈I,reverseConeError n (p_i i) γ := by
    rw [hp]
    exact single_le_sum (fun j _=>reverseConeError_nonneg n (p_i j) γ) hi
  linarith [mul_le_mul_of_nonneg_left hB (show 0≤1+γ by linarith)]

/-- Shared-radius gate: actual increment of a running maximum is bounded
by the corresponding oscillation whenever both components contain the
same reference average. -/
theorem max_increment_shared {a b W v:ℝ} (ha:W≤a) (hb:W≤b)
    (hV:b-W≤v):
    0 ≤ max a b-a ∧ max a b-a≤v := by
  constructor
  · exact sub_nonneg.mpr (le_max_left _ _)
  · rw [sub_le_iff_le_add]
    apply max_le
    · have hv:0≤v:=by linarith
      linarith
    · linarith

end
end R17
