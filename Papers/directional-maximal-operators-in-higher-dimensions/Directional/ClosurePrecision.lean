import Directional.Precision
namespace Directional
open Set
noncomputable section
set_option maxHeartbeats 1000000

section Algebra
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem adaptiveWeight_mono {η : ℝ} {S T : Set V} (hST:S ⊆ T) :
    adaptiveWeight η S ≤ adaptiveWeight η T := by
  unfold adaptiveWeight
  exact iSup_mono (fun _ => treeWeight_mono hST)

theorem finiteRank_iff_bounded_depth {η : ℝ} {S : Set V} :
    HasFiniteRank η S ↔ ∃ k : ℕ, ∀ h : Form V, ¬HasTree h η k S := by
  constructor
  · intro hf
    obtain ⟨k,hk⟩:=ENat.ne_top_iff_exists.mp hf
    exact ⟨k,adaptiveWeight_le_iff.mp hk.ge⟩
  · rintro ⟨k,hk⟩
    exact ne_top_of_le_ne_top (ENat.coe_ne_top k) (adaptiveWeight_le_iff.mpr hk)

theorem finiteRank_precision {η θ : ℝ} (hη : 0 < η) (hη1 : η < 1/2)
    (hθ : 0 < θ) (hθ1 : θ < 1/2) (S : Set V) :
    HasFiniteRank η S ↔ HasFiniteRank θ S := by
  constructor
  · intro hfin
    obtain ⟨k,hk⟩:=finiteRank_iff_bounded_depth.mp hfin
    refine finiteRank_iff_bounded_depth.mpr ⟨preciseDepth (precisionB θ η) k,fun h ht=>?_⟩
    exact hk h (actual_precision h hθ hθ1 hη k S ht)
  · intro hfin
    obtain ⟨k,hk⟩:=finiteRank_iff_bounded_depth.mp hfin
    refine finiteRank_iff_bounded_depth.mpr ⟨preciseDepth (precisionB η θ) k,fun h ht=>?_⟩
    exact hk h (actual_precision h hη hη1 hθ k S ht)

/-- Actual tolerance required by the geometric theorem, retaining at
most 2^n physical representatives and the same denominator. -/
theorem actual_precision_geometric (h : Form V) {η : ℝ} (hη:0 < η) (hη1:η < 1/2)
    {n : ℕ} (hn:2 ≤ n) (S:Set V)
    (ht:HasTree h η (preciseDepth (max 1 ⌈800*(n:ℝ)*η/(1-2*η)⌉₊) n) S):
    ∃ T : Finset V,(↑T:Set V)⊆S ∧ T.card≤2^n ∧ HasTree h (1/(400*(n:ℝ))) n ↑T := by
  have hnp:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have hθ:0<(1/(400*(n:ℝ))):=by positivity
  have he:precisionB η (1/(400*(n:ℝ)))=max 1 ⌈800*(n:ℝ)*η/(1-2*η)⌉₊:=by
    unfold precisionB
    congr 2
    field_simp [hnp.ne',show 1-2*η≠0 by linarith] <;> ring
  rw [←he] at ht
  exact (actual_precision h hη hη1 hθ n S ht).finite_witness
end Algebra

section Topology
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A strict chart band is open, checked by multiplying through by the
absolute value of its genuine denominator. -/
def strictBand (h l:Form V) (θ i:ℝ):Set V :=
  {u| h u≠0 ∧ |l u-i*h u|<θ*|h u|}

theorem strictBand_open (h l:Form V) (θ i:ℝ) : IsOpen (strictBand h l θ i) := by
  have hh:Continuous h:=h.continuous_of_finiteDimensional
  have hl:Continuous l:=l.continuous_of_finiteDimensional
  have h0:IsOpen {u:V|h u≠0}:=isOpen_ne_fun hh continuous_const
  have h1:IsOpen {u : V | |l u - i*h u| < θ*|h u|}:=
    isOpen_lt (hl.sub (continuous_const.mul hh)).abs (continuous_const.mul hh.abs)
  exact h0.inter h1

theorem band_closure_subset (h l:Form V) {η θ:ℝ} (hηθ:η < θ) (i:ℝ) (S:Set V):
    band h l η i (closure S)⊆closure (band h l θ i S) := by
  intro u hu
  have hu' : u∈strictBand h l θ i := by
    refine ⟨hu.2.1,?_⟩
    have he:l u-i*h u=(l u/h u-i)*h u:=by field_simp [hu.2.1] <;> ring
    rw [he,abs_mul]
    exact mul_lt_mul_of_pos_right (hu.2.2.trans_lt hηθ) (abs_pos.mpr hu.2.1)
  have hc:= (strictBand_open h l θ i).closure_inter (show u∈closure S∩strictBand h l θ i from ⟨hu.1,hu'⟩)
  apply closure_mono ?_ hc
  intro x hx
  refine ⟨hx.1,hx.2.1,?_⟩
  have he:l x-i*h x=(l x/h x-i)*h x:=by field_simp [hx.2.1] <;> ring
  have ht:=hx.2.2
  change |l x-i*h x|<θ*|h x| at ht
  rw [he,abs_mul] at ht
  exact ((mul_lt_mul_right (abs_pos.mpr hx.2.1)).mp ht).le

theorem tree_of_closure (h:Form V) {η θ:ℝ} (hηθ:η < θ) {n:ℕ} {S:Set V}
    (ht:HasTree h η n (closure S)):HasTree h θ n S := by
  induction n generalizing S with
  | zero =>
    obtain ⟨u,hu,hne⟩:=ht
    have hopen:IsOpen {v:V|h v≠0}:=isOpen_ne_fun h.continuous_of_finiteDimensional continuous_const
    obtain ⟨x,hx⟩:=mem_closure_iff.mp hu _ hopen hne
    exact ⟨x,hx.2,hx.1⟩
  | succ n ih =>
    obtain ⟨l,ha,hb⟩:=ht
    exact ⟨l,ih (ha.mono (band_closure_subset h l hηθ 0 S)),
      ih (hb.mono (band_closure_subset h l hηθ 1 S))⟩

theorem actual_rank_closure {η θ:ℝ} (hηθ:η < θ) (S:Set V):
    adaptiveWeight η S ≤ adaptiveWeight η (closure S) ∧
      adaptiveWeight η (closure S) ≤ adaptiveWeight θ S := by
  refine ⟨adaptiveWeight_mono subset_closure,?_⟩
  classical
  unfold adaptiveWeight treeWeight
  apply iSup_le
  intro h
  apply iSup_le
  intro n
  by_cases ht:HasTree h η n (closure S)
  · rw [if_pos ht]
    apply (le_iSup (fun g:Form V=>⨆ m:ℕ,if HasTree g θ m S then (↑(m+1):ℕ∞) else 0) h).trans'
    exact (le_iSup (fun m:ℕ=>if HasTree h θ m S then (↑(m+1):ℕ∞) else 0) n).trans'
      (by simp [tree_of_closure h hηθ ht])
  · simp [ht]
end Topology
end
end Directional
