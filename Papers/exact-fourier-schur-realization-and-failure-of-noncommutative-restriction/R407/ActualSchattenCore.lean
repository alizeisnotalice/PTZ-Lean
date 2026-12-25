import R407.ActualFiniteZeroExtend
import Mathlib.Analysis.Normed.Module.Completion
namespace R407
open Set Filter Matrix
open scoped ENNReal
noncomputable section
open Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 300000
variable {Γ:Type*}
local instance coreLabelsDecEq (F:Finset Γ) : DecidableEq F := Classical.decEq _

def matrixCoreLabels (a:Γ×Γ→₀ℂ):Finset Γ :=
  a.support.image Prod.fst∪a.support.image Prod.snd

lemma matrixCoreLabels_mem (a:Γ×Γ→₀ℂ) (t s:Γ) (h:a (t,s)≠0):
    t∈matrixCoreLabels a∧s∈matrixCoreLabels a := by
  have hs:(t,s)∈a.support:=Finsupp.mem_support_iff.mpr h
  exact ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(t,s),hs,rfl⟩),
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(t,s),hs,rfl⟩)⟩

def matrixOnLabels (a:Γ×Γ→₀ℂ) (F:Finset Γ):Matrix F F ℂ :=
  fun i j=>a (i.val,j.val)

def labelInclusion {F G:Finset Γ} (hFG:F⊆G):F↪G :=
  ⟨fun x=>⟨x.val,hFG x.property⟩,fun _ _ h=>Subtype.ext (congrArg (fun z:G=>z.val) h)⟩

lemma matrixOnLabels_extend (a:Γ×Γ→₀ℂ) {F G:Finset Γ}
    (hAF:matrixCoreLabels a⊆F) (hFG:F⊆G):
    matrixOnLabels a G=matrixZeroExtend (labelInclusion hFG) (matrixOnLabels a F) := by
  ext i j
  by_cases hi:i.val∈F
  · by_cases hj:j.val∈F
    · have hI:labelInclusion hFG ⟨i.val,hi⟩=i:=Subtype.ext rfl
      have hJ:labelInclusion hFG ⟨j.val,hj⟩=j:=Subtype.ext rfl
      have h:=matrixZeroExtend_on (labelInclusion hFG) (matrixOnLabels a F) ⟨i.val,hi⟩ ⟨j.val,hj⟩
      rw [hI,hJ] at h
      exact h.symm
    · have hR:j∉Set.range (labelInclusion hFG):=by
        rintro ⟨k,hk⟩
        exact hj (by rw [←hk];exact k.property)
      rw [matrixZeroExtend_off_col _ _ _ _ hR]
      by_contra hn
      exact hj (hAF (matrixCoreLabels_mem a i.val j.val hn).2)
  · have hR:i∉Set.range (labelInclusion hFG):=by
      rintro ⟨k,hk⟩
      exact hi (by rw [←hk];exact k.property)
    rw [matrixZeroExtend_off_row _ _ _ _ hR]
    by_contra hn
    exact hi (hAF (matrixCoreLabels_mem a i.val j.val hn).1)

def finitelySupportedSchattenPNorm (p:ℝ) (a:Γ×Γ→₀ℂ):ℝ :=
  finiteSchatten p (matrixOnLabels a (matrixCoreLabels a))

lemma finitelySupportedSchattenPNorm_on_labels {p:ℝ}(hp:0<p)(a:Γ×Γ→₀ℂ)
    (F:Finset Γ)(hAF:matrixCoreLabels a⊆F):
    finitelySupportedSchattenPNorm p a=finiteSchatten p (matrixOnLabels a F) := by
  unfold finitelySupportedSchattenPNorm
  rw [matrixOnLabels_extend a (Finset.Subset.refl _) hAF,finiteSchatten_zero_extend (labelInclusion hAF) _ hp]

lemma matrixCoreLabels_add (a b:Γ×Γ→₀ℂ):
    matrixCoreLabels (a+b)⊆matrixCoreLabels a∪matrixCoreLabels b := by
  have hs:(a+b).support⊆a.support∪b.support:=Finsupp.support_add
  unfold matrixCoreLabels
  intro t ht
  rcases Finset.mem_union.mp ht with ht|ht
  · obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp ht
    rcases Finset.mem_union.mp (hs hp) with ha|hb
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p,ha,rfl⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p,hb,rfl⟩))
  · obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp ht
    rcases Finset.mem_union.mp (hs hp) with ha|hb
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p,ha,rfl⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p,hb,rfl⟩))

lemma matrixCoreLabels_smul (c:ℂ)(a:Γ×Γ→₀ℂ):
    matrixCoreLabels (c•a)⊆matrixCoreLabels a := by
  have hs:(c•a).support⊆a.support:=Finsupp.support_smul
  unfold matrixCoreLabels
  exact Finset.union_subset_union (Finset.image_mono Prod.fst hs) (Finset.image_mono Prod.snd hs)

lemma finitelySupportedSchattenPNorm_triangle {p:ℝ}(hp:1≤p)(a b:Γ×Γ→₀ℂ):
    finitelySupportedSchattenPNorm p (a+b)≤finitelySupportedSchattenPNorm p a+finitelySupportedSchattenPNorm p b := by
  let F:=matrixCoreLabels a∪matrixCoreLabels b
  have hp0:0<p:=zero_lt_one.trans_le hp
  rw [finitelySupportedSchattenPNorm_on_labels hp0 (a+b) F (matrixCoreLabels_add a b),
    finitelySupportedSchattenPNorm_on_labels hp0 a F Finset.subset_union_left,
    finitelySupportedSchattenPNorm_on_labels hp0 b F Finset.subset_union_right]
  exact finiteSchatten_triangle (matrixOnLabels a F) (matrixOnLabels b F) hp

lemma finitelySupportedSchattenPNorm_smul {p:ℝ}(hp:0<p)(c:ℂ)(a:Γ×Γ→₀ℂ):
    finitelySupportedSchattenPNorm p (c•a)=‖c‖*finitelySupportedSchattenPNorm p a := by
  rw [finitelySupportedSchattenPNorm_on_labels hp (c•a) (matrixCoreLabels a) (matrixCoreLabels_smul c a)]
  exact finiteSchatten_smul c (matrixOnLabels a (matrixCoreLabels a)) hp

lemma finitelySupportedSchattenPNorm_definite {p:ℝ}(hp:0<p)(a:Γ×Γ→₀ℂ):
    finitelySupportedSchattenPNorm p a=0↔a=0 := by
  unfold finitelySupportedSchattenPNorm
  rw [finiteSchatten_definite _ hp]
  constructor
  · intro h
    ext p
    by_contra hn
    have hs:=matrixCoreLabels_mem a p.1 p.2 hn
    have he:=congrArg (fun A:Matrix (matrixCoreLabels a) (matrixCoreLabels a) ℂ=>
      A ⟨p.1,hs.1⟩ ⟨p.2,hs.2⟩) h
    exact hn he
  · rintro rfl
    ext i j
    rfl

/-- Type synonym for genuine finitely supported matrices on arbitrary labels,
with the proved Schatten norm rather than the usual function-space norm. -/
def ActualSchattenCore (Γ:Type*) (p:ℝ):Type _:=Γ×Γ→₀ℂ
instance (p:ℝ):AddCommGroup (ActualSchattenCore Γ p):=inferInstanceAs (AddCommGroup (Γ×Γ→₀ℂ))
instance (p:ℝ):Module ℂ (ActualSchattenCore Γ p):=inferInstanceAs (Module ℂ (Γ×Γ→₀ℂ))
instance (p:ℝ):Norm (ActualSchattenCore Γ p):=⟨fun a=>finitelySupportedSchattenPNorm p a⟩

def schattenNormedCore (p:ℝ) [Fact (1≤p)] : NormedSpace.Core ℂ (ActualSchattenCore Γ p) where
  norm_nonneg a:=finiteSchatten_nonneg p _
  norm_smul c a:=finitelySupportedSchattenPNorm_smul (zero_lt_one.trans_le (Fact.out:(1:ℝ)≤p)) c a
  norm_triangle a b:=finitelySupportedSchattenPNorm_triangle (Fact.out:(1:ℝ)≤p) a b
  norm_eq_zero_iff a:=finitelySupportedSchattenPNorm_definite (zero_lt_one.trans_le (Fact.out:(1:ℝ)≤p)) a

instance (p:ℝ) [Fact (1≤p)]:NormedAddCommGroup (ActualSchattenCore Γ p):=
  NormedAddCommGroup.ofCore (schattenNormedCore (Γ:=Γ) p)
instance (p:ℝ) [Fact (1≤p)]:NormedSpace ℂ (ActualSchattenCore Γ p):=
  NormedSpace.ofCore (schattenNormedCore (Γ:=Γ) p)

/-- Actual Banach completion of the legitimate finite Schatten matrix norm
space; the standard finite-coordinate construction of the Schatten class.
Identification with every bounded operator satisfying the trace condition
is a separate density theorem, not an assumed axiom. -/
abbrev ActualSchattenCompletion (Γ:Type*) (p:ℝ) [Fact (1≤p)]:Type _ :=
  UniformSpace.Completion (ActualSchattenCore Γ p)

end
end R407
