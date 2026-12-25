import R407.ActualSchattenCore
import Mathlib.Analysis.Normed.Group.HomCompletion
namespace R407
open Filter Set Matrix UniformSpace
open scoped ENNReal Topology
noncomputable section
open Classical
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 300000
variable {Γ:Type*} [Group Γ]
local instance schurLabelsDecEq (F:Finset Γ) : DecidableEq F := Classical.decEq _

def coreSchur (m:Γ→ℂ) (a:Γ×Γ→₀ℂ) : Γ×Γ→₀ℂ :=
  Finsupp.onFinset a.support (fun z=>m (z.1*z.2⁻¹)*a z)
    (fun z hz=>Finsupp.mem_support_iff.mpr (fun he=>hz (by change m (z.1*z.2⁻¹)*a z=0;rw [he,mul_zero])))

@[simp] lemma coreSchur_apply (m:Γ→ℂ) (a:Γ×Γ→₀ℂ) (z:Γ×Γ):
    coreSchur m a z=m (z.1*z.2⁻¹)*a z := rfl
lemma coreSchur_support (m:Γ→ℂ) (a:Γ×Γ→₀ℂ):
    (coreSchur m a).support⊆a.support := Finsupp.support_onFinset_subset
lemma matrixCoreLabels_schur (m:Γ→ℂ) (a:Γ×Γ→₀ℂ):
    matrixCoreLabels (coreSchur m a)⊆matrixCoreLabels a := by
  unfold matrixCoreLabels
  exact Finset.union_subset_union (Finset.image_mono Prod.fst (coreSchur_support m a))
    (Finset.image_mono Prod.snd (coreSchur_support m a))

def finiteLabelSchur (m:Γ→ℂ)(F:Finset Γ)(A:Matrix F F ℂ):Matrix F F ℂ :=
  fun i j=>m (i.val*j.val⁻¹)*A i j

def finiteLabelSchurBound (m:Γ→ℂ) (p C:ℝ) : Prop :=
  ∀(F:Finset Γ)(A:Matrix F F ℂ),
    finiteSchatten p (finiteLabelSchur m F A)≤C*finiteSchatten p A

lemma coreSchur_bound (m:Γ→ℂ) {p C:ℝ} (hp:0<p)
    (h:finiteLabelSchurBound m p C) (a:Γ×Γ→₀ℂ):
    finitelySupportedSchattenPNorm p (coreSchur m a)≤C*finitelySupportedSchattenPNorm p a := by
  let F:=matrixCoreLabels a
  rw [finitelySupportedSchattenPNorm_on_labels hp _ F (matrixCoreLabels_schur m a),
    finitelySupportedSchattenPNorm_on_labels hp a F (Finset.Subset.refl _)]
  exact h F (matrixOnLabels a F)

section Completion
variable (m:Γ→ℂ) (p:ℝ) [Fact (1≤p)]

def coreSchurLinear : ActualSchattenCore Γ p→ₗ[ℂ]ActualSchattenCore Γ p where
  toFun:=coreSchur m
  map_add':=by
    intro a b
    change Γ×Γ→₀ℂ at a b
    change coreSchur m (a+b)=coreSchur m a+coreSchur m b
    ext z
    change m (z.1*z.2⁻¹)*((a:Γ×Γ→₀ℂ) z+(b:Γ×Γ→₀ℂ) z)=m (z.1*z.2⁻¹)*(a:Γ×Γ→₀ℂ) z+m (z.1*z.2⁻¹)*(b:Γ×Γ→₀ℂ) z
    ring
  map_smul':=by
    intro c a
    change Γ×Γ→₀ℂ at a
    change coreSchur m (c•a)=c•coreSchur m a
    ext z
    change m (z.1*z.2⁻¹)*(c*(a:Γ×Γ→₀ℂ) z)=c*(m (z.1*z.2⁻¹)*(a:Γ×Γ→₀ℂ) z)
    ring

def coreSchurContinuous {C:ℝ}(h:finiteLabelSchurBound m p C):
    ActualSchattenCore Γ p→L[ℂ]ActualSchattenCore Γ p :=
  (coreSchurLinear m p).mkContinuous C (coreSchur_bound m (zero_lt_one.trans_le (Fact.out:(1:ℝ)≤p)) h)

lemma coreSchurContinuous_bound {C:ℝ}(hC:0≤C)(h:finiteLabelSchurBound m p C):
    ‖coreSchurContinuous m p h‖≤C :=
  LinearMap.mkContinuous_norm_le _ hC _

def coreSchurAdd {C:ℝ}(h:finiteLabelSchurBound m p C):
    NormedAddGroupHom (ActualSchattenCore Γ p) (ActualSchattenCore Γ p) :=
  (coreSchurLinear m p).toAddMonoidHom.mkNormedAddGroupHom C
    (coreSchur_bound m (zero_lt_one.trans_le (Fact.out:(1:ℝ)≤p)) h)

/-- Genuine continuous extension of the finite Schatten action to its
Banach completion, without assuming any action on arbitrary infinite
matrices or their norm. -/
def completedSchurAdd {C:ℝ}(h:finiteLabelSchurBound m p C):
    NormedAddGroupHom (ActualSchattenCompletion Γ p) (ActualSchattenCompletion Γ p) :=
  (coreSchurAdd m p h).completion

@[simp] lemma completedSchurAdd_coe {C:ℝ}(h:finiteLabelSchurBound m p C)
    (a:ActualSchattenCore Γ p):
    completedSchurAdd m p h (a:ActualSchattenCompletion Γ p)=
      ((coreSchurLinear m p a:ActualSchattenCore Γ p):ActualSchattenCompletion Γ p) :=
  NormedAddGroupHom.completion_coe _ _

def completedSchur {C:ℝ}(h:finiteLabelSchurBound m p C):
    ActualSchattenCompletion Γ p→L[ℂ]ActualSchattenCompletion Γ p where
  toFun:=completedSchurAdd m p h
  map_add':=(completedSchurAdd m p h).map_add'
  map_smul':=by
    intro c a
    let F:=completedSchurAdd m p h
    change F (c•a)=c•F a
    refine UniformSpace.Completion.induction_on a ?_ ?_
    · exact isClosed_eq (F.continuous.comp (continuous_const_smul c))
        ((continuous_const_smul c).comp F.continuous)
    · intro x
      change completedSchurAdd m p h (c•(x:ActualSchattenCompletion Γ p))=c•completedSchurAdd m p h x
      rw [←UniformSpace.Completion.coe_smul,completedSchurAdd_coe,completedSchurAdd_coe,map_smul,
        UniformSpace.Completion.coe_smul]
  cont:=(completedSchurAdd m p h).continuous

theorem completedSchur_norm_le {C:ℝ}(hC:0≤C)(h:finiteLabelSchurBound m p C) :
    ‖completedSchur m p h‖≤C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro x
  have he:=NormedAddGroupHom.le_opNorm (completedSchurAdd m p h) x
  apply he.trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg x)
  unfold completedSchurAdd
  rw [NormedAddGroupHom.norm_completion]
  exact (coreSchurAdd m p h).opNorm_le_bound hC (coreSchur_bound m (zero_lt_one.trans_le (Fact.out:(1:ℝ)≤p)) h)

end Completion
end
end R407
