import Directional.ExampleDigits
namespace Directional
open Set Filter MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 1800000
namespace Example

def xIndex {D:ℕ} (hD:3≤D):Fin D:=⟨0,by omega⟩
def yIndex {D:ℕ} (hD:3≤D):Fin D:=⟨1,by omega⟩
def zIndex {D:ℕ} (hD:3≤D):Fin D:=⟨2,by omega⟩
def X {D:ℕ} (hD:3≤D):Form (EVec D):=coordForm (xIndex hD)
def Y {D:ℕ} (hD:3≤D):Form (EVec D):=coordForm (yIndex hD)
def Z {D:ℕ} (hD:3≤D):Form (EVec D):=coordForm (zIndex hD)

def rawVec {D n:ℕ} (s:word n):EVec D:=
  (EuclideanSpace.equiv (Fin D) ℝ).symm (fun i=>if i.val=0 then 1 else if i.val=1 then t s else if i.val=2 then z s else 0)
lemma raw_X {D n:ℕ} (hD:3≤D) (s:word n):X hD (rawVec s)=1:=by
  change (if (0:ℕ)=0 then 1 else if (0:ℕ)=1 then t s else if (0:ℕ)=2 then z s else 0)=1
  simp
lemma raw_Y {D n:ℕ} (hD:3≤D) (s:word n):Y hD (rawVec s)=t s:=by
  change (if (1:ℕ)=0 then 1 else if (1:ℕ)=1 then t s else if (1:ℕ)=2 then z s else 0)=t s
  simp
lemma raw_Z {D n:ℕ} (hD:3≤D) (s:word n):Z hD (rawVec s)=z s:=by
  change (if (2:ℕ)=0 then 1 else if (2:ℕ)=1 then t s else if (2:ℕ)=2 then z s else 0)=z s
  simp

lemma rawVec_ne {D n:ℕ} (hD:3≤D) (s:word n):(rawVec s:EVec D)≠0:=by
  intro h
  have H:=raw_X hD s
  rw [h,map_zero] at H
  norm_num at H

def direction {D n:ℕ} (s:word n):EVec D:=tubeUnitAxis (rawVec s)
lemma direction_norm {D n:ℕ} (hD:3≤D) (s:word n):‖(direction s:EVec D)‖=1:=
  tubeUnitAxis_norm (rawVec_ne hD s)
lemma direction_X_ne {D n:ℕ} (hD:3≤D) (s:word n):X hD (direction s)≠0:=by
  unfold direction tubeUnitAxis
  rw [map_smul,raw_X hD,smul_eq_mul,mul_one]
  exact inv_ne_zero (norm_ne_zero_iff.mpr (rawVec_ne hD s))
lemma direction_ratio {D n:ℕ} (hD:3≤D) (s:word n) (l:Form (EVec D)):
    l (direction s)/X hD (direction s)=l (rawVec s):=by
  unfold direction tubeUnitAxis
  rw [map_smul,map_smul,raw_X hD,smul_eq_mul,smul_eq_mul,mul_one]
  field_simp [norm_ne_zero_iff.mpr (rawVec_ne hD s)]

def readingForm {D n:ℕ} (hD:3≤D) (a:word n) (k:ℕ):Form (EVec D):=
  (delta n k)⁻¹•(Z hD-prefixC a k•X hD-prefixD a k•Y hD)
lemma readingForm_formula {D n:ℕ} (hD:3≤D) (a s:word n) (k:ℕ):
    readingForm hD a k (direction s)/X hD (direction s)=
      (z s-prefixC a k-prefixD a k*t s)/delta n k:=by
  rw [direction_ratio hD]
  simp only [readingForm,LinearMap.smul_apply,LinearMap.sub_apply,raw_X,raw_Y,raw_Z,smul_eq_mul,mul_one]
  ring

def prefixSet {D n:ℕ} (a:word n) (k:ℕ):Set (EVec D):=
  {u|∃ s:word n,PrefixEq a s k ∧ u=direction s}

def directions {D:ℕ} (hD:3≤D):Set (EVec D):=
  ⋃ n:{n:ℕ//2≤n},Set.range (direction (D:=D) (n:=n.val))

lemma directions_countable {D:ℕ} (hD:3≤D):(directions hD).Countable:=
  countable_iUnion (fun _=>countable_range _)
lemma directions_sphere {D:ℕ} (hD:3≤D):∀ u∈directions hD,‖u‖=1:=by
  rintro u hu
  obtain ⟨n,s,rfl⟩:=mem_iUnion.mp hu
  exact direction_norm hD s

lemma prefixSet_subset_directions {D n:ℕ} (hD:3≤D) (hn:2≤n) (a:word n) (k:ℕ):
    prefixSet a k⊆directions hD:=by
  rintro u ⟨s,hs,rfl⟩
  exact mem_iUnion.mpr ⟨⟨n,hn⟩,⟨s,rfl⟩⟩

lemma prefix_child_band {D n:ℕ} (hD:3≤D) (hn:2≤n) (a:word n)
    {k:ℕ} (hk:k<n) (b:Bool):
    prefixSet (Function.update a ⟨k,hk⟩ b) (k+1)⊆
      band (X hD) (readingForm hD a k) (1/(400*(n:ℝ))) (bitValue b) (prefixSet a k):=by
  rintro u ⟨s,hs,rfl⟩
  have hp:PrefixEq a s k:=by
    intro j hj
    have hne:j≠⟨k,hk⟩:=by
      intro h
      have H:=congrArg Fin.val h
      change j.val=k at H
      omega
    have H:=hs j (by omega)
    rwa [Function.update_of_ne hne] at H
  refine ⟨⟨s,hp,rfl⟩,direction_X_ne hD s,?_⟩
  have hb:s ⟨k,hk⟩=b:=by
    have H:=hs ⟨k,hk⟩ (by change k<k+1;omega)
    rw [Function.update_self] at H
    exact H.symm
  have hd:digit s k=bitValue b:=by simp [digit,hk,hb]
  rw [readingForm_formula hD,←hd]
  exact actual_digit_error hn hk hp

/-- All genuine prefix tests form a complete adaptive tree in the
original projective directions, at the precise tolerance of Theorem C. -/
theorem actual_example_prefix_tree {D n:ℕ} (hD:3≤D) (hn:2≤n)
    (m k:ℕ) (hkm:k+m=n) (a:word n):
    HasTree (X hD) (1/(400*(n:ℝ))) m (prefixSet a k):=by
  induction m generalizing k a with
  |zero=>
    exact ⟨direction a,⟨a,fun _ _=>rfl,rfl⟩,direction_X_ne hD a⟩
  |succ m ih=>
    have hk:k<n:=by omega
    have hstep:(k+1)+m=n:=by omega
    refine ⟨readingForm hD a k,
      (ih (k+1) hstep (Function.update a ⟨k,hk⟩ false)).mono ?_,
      (ih (k+1) hstep (Function.update a ⟨k,hk⟩ true)).mono ?_⟩
    · simpa [bitValue] using prefix_child_band hD hn a hk false
    · simpa [bitValue] using prefix_child_band hD hn a hk true

theorem actual_example_tree {D n:ℕ} (hD:3≤D) (hn:2≤n):
    HasTree (X hD) (1/(400*(n:ℝ))) n (directions hD):=
  (actual_example_prefix_tree hD hn n 0 (by omega) (fun _=>false)).mono
    (prefixSet_subset_directions hD hn _ _)

theorem actual_example_geometric {D n:ℕ} (hD:3≤D) (hn:2≤n) {δ:ℝ} (hδ:0<δ):
    GeometricTubeWitness (directions hD) n δ:=
  actual_geometric_realization_precise (by omega) hn _ (X hD) hδ (actual_example_tree hD hn)

end Example
end
end Directional
