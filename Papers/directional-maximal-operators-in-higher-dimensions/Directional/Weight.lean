import Directional.AdaptiveRank

namespace Directional
open Set
noncomputable section
set_option maxHeartbeats 1200000
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The actual finite tree as a fully balanced recursive data object:
a leaf representative at each leaf and a real form at each node. -/
inductive FullTree (V : Type*) [AddCommGroup V] [Module ℝ V] : ℕ→Type _
  | leaf (u : V) : FullTree V 0
  | fork {n : ℕ} (l : Form V) (left right : FullTree V n) : FullTree V (n+1)

def FullTree.leaves : {n : ℕ}→FullTree V n→Set V
  | _, .leaf u => {u}
  | _, .fork _ a b => a.leaves ∪ b.leaves

def FullTree.Valid (h : Form V) (η : ℝ) (S : Set V) :
    {n : ℕ} → FullTree V n → Prop
  | _, .leaf u => u∈S ∧ h u≠0
  | _, .fork l a b => a.Valid h η (band h l η 0 S) ∧ b.Valid h η (band h l η 1 S)

theorem actual_tree_iff (h : Form V) (η : ℝ) (n : ℕ) (S : Set V) :
    HasTree h η n S ↔ ∃ t : FullTree V n,t.Valid h η S := by
  induction n generalizing S with
  | zero =>
    constructor
    · rintro ⟨u,hu,hne⟩
      exact ⟨.leaf u,hu,hne⟩
    · rintro ⟨t,ht⟩
      cases t with
      | leaf u => exact ⟨u,ht.1,ht.2⟩
  | succ n ih =>
    constructor
    · rintro ⟨l,ha,hb⟩
      obtain ⟨a,ha⟩ := (ih _).mp ha
      obtain ⟨b,hb⟩ := (ih _).mp hb
      exact ⟨.fork l a b,ha,hb⟩
    · rintro ⟨t,ht⟩
      cases t with
      | fork l a b =>
        exact ⟨l,(ih _).mpr ⟨a,ht.1⟩,(ih _).mpr ⟨b,ht.2⟩⟩

theorem FullTree.Valid.leaf_mem {h : Form V} {η : ℝ} {S : Set V} {n : ℕ}
    {t : FullTree V n} (ht : t.Valid h η S) :
    t.leaves ⊆ {u∈S | h u≠0} := by
  induction t generalizing S with
  | leaf u =>
    intro x hx
    have he:x=u:=hx
    simpa [he] using ht
  | fork l a b ihA ihB =>
    intro x hx
    exact hx.elim (fun hx=>⟨((ihA ht.1) hx).1.1,((ihA ht.1) hx).2⟩)
      (fun hx=>⟨((ihB ht.2) hx).1.1,((ihB ht.2) hx).2⟩)

/-- Supremum of depth plus one, including zero for no eligible leaf and
infinity when all finite depths exist. This is 1+r_h in the manuscript. -/
def treeWeight (h : Form V) (η : ℝ) (S : Set V) : ℕ∞ := by
  classical
  exact ⨆ n:ℕ, if HasTree h η n S then (↑(n+1):ℕ∞) else 0

theorem depth_le_weight {h : Form V} {η : ℝ} {S : Set V} {n : ℕ}
    (ht : HasTree h η n S) : ((n+1:ℕ):ℕ∞)≤treeWeight h η S := by
  classical
  unfold treeWeight
  exact (le_iSup (fun m:ℕ=>if HasTree h η m S then (↑(m+1):ℕ∞) else 0) n).trans' (by simp [ht])

theorem treeWeight_le_iff {h : Form V} {η : ℝ} {S : Set V} {k : ℕ} :
    treeWeight h η S≤(k:ℕ∞) ↔ ¬HasTree h η k S := by
  classical
  constructor
  · intro hw ht
    have hp:=ENat.coe_le_coe.mp ((depth_le_weight ht).trans hw)
    omega
  · intro hnot
    unfold treeWeight
    apply iSup_le
    intro n
    by_cases ht:HasTree h η n S
    · rw [if_pos ht,ENat.coe_le_coe]
      by_contra! h
      exact hnot (ht.truncate (by omega))
    · simp [ht]

theorem treeWeight_mono {h : Form V} {η : ℝ} {S T : Set V} (hST : S⊆T) :
    treeWeight h η S≤treeWeight h η T := by
  classical
  unfold treeWeight
  apply iSup_le
  intro n
  by_cases ht:HasTree h η n S
  · rw [if_pos ht]
    exact (le_iSup (fun m:ℕ=>if HasTree h η m T then (↑(m+1):ℕ∞) else 0) n).trans'
      (by simp [ht.mono hST])
  · simp [ht]

/-- Lemma 5.1 (coloring) on the actual extended-rank weights. -/
theorem actual_weight_union (h : Form V) (η : ℝ) (S T : Set V) :
    treeWeight h η (S∪T)≤treeWeight h η S+treeWeight h η T := by
  classical
  by_cases hs : treeWeight h η S=⊤
  · simp [hs]
  by_cases ht : treeWeight h η T=⊤
  · simp [ht]
  obtain ⟨k,hk⟩:=ENat.ne_top_iff_exists.mp hs
  obtain ⟨l,hl⟩:=ENat.ne_top_iff_exists.mp ht
  have hS:¬HasTree h η k S:=treeWeight_le_iff.mp (by simp [←hk])
  have hT:¬HasTree h η l T:=treeWeight_le_iff.mp (by simp [←hl])
  rw [←hk,←hl,←ENat.coe_add]
  exact treeWeight_le_iff.mpr (tree_union_bound h η k l S T hS hT)

def adaptiveWeight (η : ℝ) (S : Set V) : ℕ∞ := ⨆ h : Form V, treeWeight h η S

def HasFiniteRank (η : ℝ) (S : Set V) : Prop := adaptiveWeight η S≠⊤

theorem adaptiveWeight_le_iff {η : ℝ} {S : Set V} {k : ℕ} :
    adaptiveWeight η S≤(k:ℕ∞) ↔ ∀ h:Form V,¬HasTree h η k S := by
  rw [adaptiveWeight,iSup_le_iff]
  exact forall_congr' (fun _=>treeWeight_le_iff)

end
end Directional
