import Directional.Weight

namespace Directional
open Set
noncomputable section
set_option maxHeartbeats 1500000
variable {V : Type* } [AddCommGroup V] [Module ℝ V]

theorem tree_union_finset_bound {ι:Type* } (h:Form V) (η:ℝ) (k:ℕ)
    (I:Finset ι) (A:ι → Set V) (ha:∀ i ∈ I,¬HasTree h η k (A i)) :
    ¬HasTree h η (I.card * k) (⋃ i ∈ I,A i)  :=  by
  classical
  induction I using Finset.induction_on with
  | empty  =>  simp [HasTree]
  | @insert a I hni ih  => 
    have ha0 := ha a (Finset.mem_insert_self _ _)
    have haI:∀ i ∈ I,¬HasTree h η k (A i) := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have he:(⋃ i ∈ insert a I,A i)=A a∪(⋃ i ∈ I,A i) := by
      ext u
      simp only [mem_iUnion,Finset.mem_insert,mem_union]
      aesop
    rw [Finset.card_insert_of_notMem hni,he,show (I.card + 1) * k=k + I.card * k by ring]
    exact tree_union_bound h η k (I.card * k) (A a) _ ha0 (ih haI)

theorem actual_partition_retain {B k m : ℕ} (h : Form V) (η : ℝ)
    (S : Set V) (A : Fin B → Set V)
    (hcover : S ⊆ (⋃ j, A j)) (ht : HasTree h η m S) (hm : B * k ≤ m) :
    ∃ j,HasTree h η k (A j)  :=  by
  classical
  by_contra! hn
  have H := tree_union_finset_bound h η k (Finset.univ:Finset (Fin B)) A (fun i _ => hn i)
  have he:(⋃ i ∈ (Finset.univ:Finset (Fin B)),A i)=⋃ i,A i := by simp
  rw [he,Finset.card_univ,Fintype.card_fin] at H
  exact H ((ht.truncate hm).mono hcover)

lemma unit_cell_cover {B:ℕ} (hB:0<B) {t:ℝ} (ht0:0 ≤ t) (htB:t ≤ (B:ℝ)):
    ∃ j:Fin B,(j.val:ℝ) ≤ t ∧ t ≤ (j.val:ℝ) + 1  :=  by
  have hf := Nat.floor_le ht0
  have hft := Nat.lt_floor_add_one t
  by_cases hb:⌊t⌋₊<B
  · exact ⟨⟨⌊t⌋₊,hb⟩,hf,hft.le⟩
  · have hBf:B ≤ ⌊t⌋₊ := by omega
    have h1:(B:ℝ) ≤ (⌊t⌋₊:ℝ) := by exact_mod_cast hBf
    have hte:t=(B:ℝ) := le_antisymm htB (h1.trans hf)
    refine ⟨⟨B - 1,by omega⟩,?_,?_⟩
    · rw [hte]
      exact_mod_cast Nat.sub_le B 1
    · rw [hte,show ((B - 1:ℕ):ℝ)=(B:ℝ) - 1 by rw [Nat.cast_sub (show 1 ≤ B by omega)]; norm_num]
      linarith

def refinedMid (η i : ℝ) (B : ℕ) (j : Fin B) : ℝ  := 
    i - η + ((j.val:ℝ) + 1 / 2) * (2 * η / B)

lemma refinedMid_bounds {η i:ℝ} {B:ℕ} (hη:0<η) (j:Fin B):
    i - η ≤ refinedMid η i B j ∧ refinedMid η i B j ≤ i + η  :=  by
  have hB:0<(B:ℝ) := by exact_mod_cast (show 0<B from j.pos)
  have hj0:0 ≤ (j.val:ℝ) := by positivity
  have hj1:(j.val:ℝ) + 1 ≤ B := by exact_mod_cast j.isLt
  unfold refinedMid
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · have hc:(j.val:ℝ) + 1 / 2 ≤ B := by linarith
    have H := mul_le_mul_of_nonneg_right hc (show 0 ≤ 2 * η / B by positivity)
    have he:(B:ℝ) * (2 * η / B)=2 * η := by field_simp
    rw [he] at H
    linarith

lemma refinedMid_cover {η i x:ℝ} {B:ℕ} (hη:0<η) (hB:0<B)
    (hx:|x - i| ≤ η):∃ j:Fin B,|x - refinedMid η i B j| ≤ η / B  :=  by
  have hB':0<(B:ℝ) := by exact_mod_cast hB
  let d := 2 * η / B
  have hd:0<d := by dsimp [d];positivity
  have hx'  :=  abs_le.mp hx
  have hx0:0 ≤ x - (i - η) := by linarith
  have hx1:x - (i - η) ≤ (B:ℝ) * d := by dsimp [d];field_simp [hB'.ne'];nlinarith
  obtain ⟨j,hj0,hj1⟩ := unit_cell_cover hB (div_nonneg hx0 hd.le)
    ((div_le_iff₀ hd).mpr hx1)
  have H0: (j.val:ℝ) * d ≤ x - (i - η) := (le_div_iff₀ hd).mp hj0
  have H1: x - (i - η) ≤ ((j.val:ℝ) + 1) * d := (div_le_iff₀ hd).mp hj1
  have he:d / 2=η / B := by dsimp [d];ring
  refine ⟨j,abs_le.mpr ⟨?_,?_⟩⟩ <;>
    unfold refinedMid <;> change _ ≤ _ <;>
    nlinarith [he]

def fineBand (h l:Form V) (η i:ℝ) (B:ℕ) (j:Fin B) (S:Set V):Set V  := 
  {u ∈ band h l η i S | |l u / h u - refinedMid η i B j| ≤ η / B}

lemma fineBand_cover (h l:Form V) {η:ℝ} (i:ℝ) {B:ℕ}
    (hη:0<η) (hB:0<B) (S:Set V):
    band h l η i S ⊆ ⋃ j:Fin B,fineBand h l η i B j S  :=  by
  intro u hu
  obtain ⟨j,hj⟩ := refinedMid_cover hη hB hu.2.2
  exact mem_iUnion.mpr ⟨j,hu,hj⟩

def preciseDepth (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => B * (preciseDepth B n + 1)

lemma preciseDepth_step_pos {B n : ℕ} (hB:0<B) : 0<preciseDepth B (n + 1)  :=  by
  simp only [preciseDepth];positivity

def newNumerator (h l : Form V) (mid0 mid1 : ℝ) : Form V  := 
  (mid1 - mid0)⁻¹ • (l - mid0•h)

lemma newNumerator_quot (h l:Form V) (mid0 mid1:ℝ) {u:V}
    (hu:h u≠0) (hm:mid1 - mid0≠0):
    newNumerator h l mid0 mid1 u / h u=(l u / h u - mid0) / (mid1 - mid0)  :=  by
  simp only [newNumerator,LinearMap.smul_apply,LinearMap.sub_apply,smul_eq_mul]
  field_simp [hu,hm] <;> ring

lemma fineBand_new (h l:Form V) {η θ:ℝ} {B:ℕ} (j0 j1:Fin B)
    (hη:0<η) (hη1:η<1 / 2) (hθ:0<θ) (hB:η / B ≤ θ * (1 - 2 * η))
    (S:Set V):
    fineBand h l η 0 B j0 S ⊆ band h (newNumerator h l (refinedMid η 0 B j0) (refinedMid η 1 B j1)) θ 0 S ∧
    fineBand h l η 1 B j1 S ⊆ band h (newNumerator h l (refinedMid η 0 B j0) (refinedMid η 1 B j1)) θ 1 S  :=  by
  let mid0 := refinedMid η 0 B j0
  let mid1 := refinedMid η 1 B j1
  have hmid0 := refinedMid_bounds hη j0 (i := 0)
  have hmid1 := refinedMid_bounds hη j1 (i := 1)
  have hm:1 - 2 * η ≤ mid1 - mid0 := by dsimp [mid0,mid1];linarith [hmid0.2,hmid1.1]
  have hp : 0 < mid1 - mid0 := lt_of_lt_of_le (show 0 < 1-2*η by linarith) hm
  have hright:η / B ≤ θ * (mid1 - mid0) := hB.trans (mul_le_mul_of_nonneg_left hm hθ.le)
  constructor <;> intro u hu
  · refine ⟨hu.1.1,hu.1.2.1,?_⟩
    change |newNumerator h l mid0 mid1 u / h u - 0| ≤ θ
    rw [newNumerator_quot h l mid0 mid1 hu.1.2.1 hp.ne',sub_zero,abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact hu.2.trans hright
  · refine ⟨hu.1.1,hu.1.2.1,?_⟩
    change |newNumerator h l mid0 mid1 u / h u - 1| ≤ θ
    rw [newNumerator_quot h l mid0 mid1 hu.1.2.1 hp.ne',
      show (l u / h u - mid0) / (mid1 - mid0) - 1=(l u / h u - mid1) / (mid1 - mid0) by field_simp [hp.ne'] <;> ring,
      abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact hu.2.trans hright

theorem precise_depth_refinement (h : Form V) {η θ:ℝ} {B:ℕ} (hη:0<η) (hη1:η<1 / 2)
    (hθ:0<θ) (hB:0<B) (hBprec:η / B ≤ θ * (1 - 2 * η))
    (n:ℕ) (S:Set V) (ht:HasTree h η (preciseDepth B n) S):
    HasTree h θ n S  :=  by
  induction n generalizing S with
  | zero  =>  exact ht
  | succ n ih  => 
    let q := preciseDepth B n
    let m := B * (q + 1) - 1
    have he:preciseDepth B (n + 1)=m + 1 := by
      simp only [preciseDepth,m,q]
      have hp:0<B * (preciseDepth B n + 1) := by positivity
      omega
    rw [he] at ht
    obtain ⟨l,ha,hb⟩ := ht
    have hm:B * q ≤ m := by
      dsimp [m]
      rw [Nat.mul_add,Nat.mul_one]
      omega
    obtain ⟨j0,ha'⟩ := actual_partition_retain h η (band h l η 0 S)
      (fun j => fineBand h l η 0 B j S) (fineBand_cover h l 0 hη hB S) ha hm
    obtain ⟨j1,hb'⟩ := actual_partition_retain h η (band h l η 1 S)
      (fun j => fineBand h l η 1 B j S) (fineBand_cover h l 1 hη hB S) hb hm
    have H := fineBand_new h l j0 j1 hη hη1 hθ hBprec S
    exact ⟨newNumerator h l (refinedMid η 0 B j0) (refinedMid η 1 B j1),
      (ih _ ha').mono H.1,(ih _ hb').mono H.2⟩

def precisionB (η θ:ℝ) : ℕ  :=  max 1 ⌈2 * η / (θ * (1 - 2 * η))⌉₊

lemma precisionB_pos (η θ:ℝ) : 0<precisionB η θ := by
  unfold precisionB; omega

lemma precisionB_bound {η θ:ℝ} (hη:0<η) (hη1:η<1 / 2) (hθ:0<θ):
    η / (precisionB η θ:ℝ) ≤ θ * (1 - 2 * η) := by
  have hd:0<θ * (1 - 2 * η) := mul_pos hθ (by linarith)
  have hB:0<(precisionB η θ:ℝ) := by exact_mod_cast precisionB_pos η θ
  have hb:2 * η / (θ * (1 - 2 * η)) ≤ (precisionB η θ:ℝ) := 
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈2 * η / (θ * (1 - 2 * η))⌉₊)
  have hb':2 * η ≤ (precisionB η θ:ℝ) * (θ * (1 - 2 * η)) := (div_le_iff₀ hd).mp hb
  exact (div_le_iff₀ hB).mpr (by nlinarith)

theorem actual_precision (h:Form V) {η θ:ℝ} (hη:0<η) (hη1:η<1 / 2) (hθ:0<θ)
    (n:ℕ) (S:Set V) (ht:HasTree h η (preciseDepth (precisionB η θ) n) S):
    HasTree h θ n S  := 
  precise_depth_refinement h hη hη1 hθ (precisionB_pos η θ)
    (precisionB_bound hη hη1 hθ) n S ht

end
end Directional
