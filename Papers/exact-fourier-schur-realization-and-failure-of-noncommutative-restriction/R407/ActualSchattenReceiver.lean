import R407.ActualSchattenBoundedSchur
import Mathlib.MeasureTheory.Function.LpSpace.Basic
namespace R407
open Filter Set Matrix MeasureTheory UniformSpace
open scoped ENNReal Topology
noncomputable section
open Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000
variable {Γ:Type*} [Group Γ]
local instance receiverLabelsDecEq (F:Finset Γ) : DecidableEq F := Classical.decEq _

def matrixToCore (F:Finset Γ)(A:Matrix F F ℂ):Γ×Γ→₀ℂ :=
  Finsupp.onFinset (F.product F) (fun z=>if h:z.1∈F∧z.2∈F then A ⟨z.1,h.1⟩ ⟨z.2,h.2⟩ else 0)
    (fun z hz=>by
      by_cases h:z.1∈F∧z.2∈F
      · exact Finset.mem_product.mpr h
      · exact False.elim (hz (by simp [h])))

lemma matrixToCore_on (F:Finset Γ)(A:Matrix F F ℂ)(i j:F):
    matrixToCore F A (i.val,j.val)=A i j:=by
  unfold matrixToCore
  rw [Finsupp.onFinset_apply,dif_pos (show i.val∈F∧j.val∈F from ⟨i.property,j.property⟩)]

lemma matrixToCore_labels (F:Finset Γ)(A:Matrix F F ℂ):
    matrixCoreLabels (matrixToCore F A)⊆F := by
  have hs:(matrixToCore F A).support⊆F.product F:=Finsupp.support_onFinset_subset
  unfold matrixCoreLabels
  intro t ht
  rcases Finset.mem_union.mp ht with ht|ht
  · obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp ht
    exact (Finset.mem_product.mp (hs hz)).1
  · obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp ht
    exact (Finset.mem_product.mp (hs hz)).2

lemma matrixToCore_norm {p:ℝ}(hp:0<p)(F:Finset Γ)(A:Matrix F F ℂ):
    finitelySupportedSchattenPNorm p (matrixToCore F A)=finiteSchatten p A := by
  rw [finitelySupportedSchattenPNorm_on_labels hp _ F (matrixToCore_labels F A)]
  congr 1
  ext i j
  exact matrixToCore_on F A i j

lemma matrixToCore_schur (m:Γ→ℂ)(F:Finset Γ)(A:Matrix F F ℂ):
    coreSchur m (matrixToCore F A)=matrixToCore F (finiteLabelSchur m F A) := by
  ext z
  rcases z with ⟨t,s⟩
  simp only [coreSchur_apply,matrixToCore,Finsupp.onFinset_apply]
  by_cases h:t∈F∧s∈F <;> simp [h,finiteLabelSchur]

variable (m:Γ→ℂ)(p:ℝ)[Fact (1≤p)]
theorem completedSchur_bound_iff {C C₀:ℝ}
    (h:finiteLabelSchurBound m p C₀) (hC:0≤C):
    ‖completedSchur m p h‖≤C↔finiteLabelSchurBound m p C := by
  constructor
  · intro hnorm F A
    let a:ActualSchattenCore Γ p:=matrixToCore F A
    have hp:0<p:=zero_lt_one.trans_le (Fact.out:(1:ℝ)≤p)
    have he:completedSchur m p h (a:ActualSchattenCompletion Γ p)=
        ((coreSchurLinear m p a:ActualSchattenCore Γ p):ActualSchattenCompletion Γ p):=
      completedSchurAdd_coe m p h a
    have hb:‖completedSchur m p h (a:ActualSchattenCompletion Γ p)‖≤C*‖(a:ActualSchattenCompletion Γ p)‖:=
      ((completedSchur m p h).le_opNorm _).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
    rw [he,UniformSpace.Completion.norm_coe,UniformSpace.Completion.norm_coe] at hb
    change finitelySupportedSchattenPNorm p (coreSchur m (matrixToCore F A))≤C*finitelySupportedSchattenPNorm p (matrixToCore F A) at hb
    simpa only [matrixToCore_schur,matrixToCore_norm hp] using hb
  · intro hnew
    have hb:∀a:ActualSchattenCompletion Γ p,completedSchur m p h a=completedSchur m p hnew a:=by
      intro a
      refine UniformSpace.Completion.induction_on a ?_ ?_
      · exact isClosed_eq (completedSchur m p h).continuous (completedSchur m p hnew).continuous
      · intro x
        change completedSchurAdd m p h x=completedSchurAdd m p hnew x
        rw [completedSchurAdd_coe,completedSchurAdd_coe]
    have he:completedSchur m p h=completedSchur m p hnew:=ContinuousLinearMap.ext hb
    rw [he]
    exact completedSchur_norm_le m p hC hnew

section Bochner
variable {X:Type*} [MeasurableSpace X](μ:Measure X)
def schattenLpExponent := ENNReal.ofReal p
instance : Fact (1≤schattenLpExponent p) :=
  ⟨by unfold schattenLpExponent; rw [←ENNReal.ofReal_one];exact ENNReal.ofReal_le_ofReal (Fact.out:(1:ℝ)≤p)⟩
abbrev ActualSchattenFieldLp :=
  Lp (ActualSchattenCompletion Γ p) (schattenLpExponent p) μ

def actualFieldSchur {C:ℝ}(h:finiteLabelSchurBound m p C):
    ActualSchattenFieldLp (Γ:=Γ) p μ→L[ℂ]ActualSchattenFieldLp (Γ:=Γ) p μ :=
  (completedSchur m p h).compLpL (schattenLpExponent p) μ

theorem actualFieldSchur_norm_le {C:ℝ}(hC:0≤C)(h:finiteLabelSchurBound m p C):
    ‖actualFieldSchur m p μ h‖≤C :=
  (ContinuousLinearMap.norm_compLpL_le (p:=schattenLpExponent p) (μ:=μ) (completedSchur m p h)).trans
    (completedSchur_norm_le m p hC h)

theorem actualFieldSchur_ae {C:ℝ}(h:finiteLabelSchurBound m p C)
    (f:ActualSchattenFieldLp (Γ:=Γ) p μ):
    actualFieldSchur m p μ h f=ᵐ[μ] fun x=>completedSchur m p h (f x):=
  ContinuousLinearMap.coeFn_compLpL _ _
end Bochner
end
end R407
