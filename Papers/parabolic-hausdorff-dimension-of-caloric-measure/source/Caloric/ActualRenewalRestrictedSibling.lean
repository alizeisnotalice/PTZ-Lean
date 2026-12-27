import Caloric.ActualRenewalIsolatedFamilyEnergy
import Caloric.ActualRestrictedListJointTransport

/-! True two singleton representatives in one original sibling
parent, as a restricted original compact geometry. The ambient
Cantor labels are used only for their valid separation bound.
The actual carrier is precisely the two endpoints. Source-only
pending primary restricted list transport verification. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1000000

def renewalRestrictedSibling {k:ℕ}{ρ:ℝ}(hρ:0<ρ)(hρ1:ρ<1)(p:Fin k→Bool):
    ActualRestrictedGroups (k+1) ρ Bool where
  label:=⟨actualCantorChild p,by
    intro b c h
    have he(i:Bool):(actualCantorChild p i) (Fin.last k)=i:=
      congrArg Prod.snd ((actualBinaryWordSplit k).apply_symm_apply (p,i))
    rw [←he b,←he c,h]⟩
  group:=fun b=>{actualNormalizedCantorRep ρ (actualCantorChild p b)}
  compact:=fun _=>isCompact_singleton
  nonempty:=fun _=>Set.singleton_nonempty _
  subset:=fun b x hx=>by
    rw [mem_singleton_iff] at hx
    rw [hx]
    exact actualNormalizedCantorRep_group hρ hρ1 _

theorem renewalRestrictedSibling_carrier {k:ℕ}{ρ:ℝ}(hρ:0<ρ)(hρ1:ρ<1)(p:Fin k→Bool)(b:Bool):
    (renewalRestrictedSibling hρ hρ1 p).carrier=actualNormalizedSibling ρ (actualCantorChild p b):=by
  have h:=congrArg Prod.fst ((actualBinaryWordSplit k).apply_symm_apply (p,b))
  change ((actualBinaryWordSplit k) (actualCantorChild p b)).1=p at h
  ext x
  change (x∈⋃i:Bool,{actualNormalizedCantorRep ρ (actualCantorChild p i)})↔
    (x=actualNormalizedCantorRep ρ (actualCantorChild ((actualBinaryWordSplit k) (actualCantorChild p b)).1 false)∨
      x=actualNormalizedCantorRep ρ (actualCantorChild ((actualBinaryWordSplit k) (actualCantorChild p b)).1 true))
  rw [h]
  simp [Bool.exists_bool]

theorem renewalRestrictedSibling_label {k:ℕ}{ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3)(p:Fin k→Bool)
    (x:Spatial 1)(hx:x∈(renewalRestrictedSibling hρ (by linarith) p).carrier):
    actualSpatialLabel ρ x=actualCantorChild p ((renewalRestrictedSibling hρ (by linarith) p).outputLabel x):=by
  let G:=renewalRestrictedSibling hρ (by linarith:ρ<1) p
  have h:=G.outputLabel_mem hx
  change x=actualNormalizedCantorRep ρ (actualCantorChild p (G.outputLabel x)) at h
  exact (congrArg (actualSpatialLabel ρ) h).trans (actualNormalizedCantorRep_label hρ hρ3 _)

def renewalRestrictedSiblingLocation {k:ℕ}(ρ:ℝ)(p:Fin k→Bool):
    Kernel (RestrictedListInput 0 Bool) (Spatial 1):=
  Kernel.deterministic (fun v=>actualNormalizedCantorRep ρ (actualCantorChild p v.2.2))
    ((measurable_of_countable (fun b:Bool=>actualNormalizedCantorRep ρ (actualCantorChild p b))).comp measurable_snd.snd)

instance {k:ℕ}(ρ:ℝ)(p:Fin k→Bool):IsMarkovKernel (renewalRestrictedSiblingLocation ρ p):=by
  unfold renewalRestrictedSiblingLocation
  infer_instance

theorem renewalRestrictedSiblingLocation_support {k:ℕ}{ρ:ℝ}(hρ:0<ρ)(hρ1:ρ<1)(p:Fin k→Bool)
    (v:RestrictedListInput 0 Bool):
    ∀ᵐx∂renewalRestrictedSiblingLocation ρ p v,x∈(renewalRestrictedSibling hρ hρ1 p).group v.2.2:=by
  rw [renewalRestrictedSiblingLocation,Kernel.deterministic_apply]
  exact (ae_dirac_iff (measurableSet_singleton _)).2 rfl

/-- The n=0 restricted list consists of one true unit clock. -/
theorem actualNormalizedSingleClock_domain (B:ℕ)(hB:0<B)(C:Set (Spatial 1))
    (v:ClockEnvironment 0):
    actualListDomain C (normalizedListLength B 1) (normalizedListOnset B 1) (listPhaseAssembly v)=
      renewalAcceptedDomain C v.2:=by
  have hlen(i:Fin 1):normalizedListLength B 1 i=1:=by
    rw [normalizedListLength_power hB];simp
  have hw(i:Fin 1):listPhaseAssembly v i=v.2:=by
    have h:i=listNewest (N:=1) (by omega):=Subsingleton.elim _ _
    rw [h,listPhaseAssembly_newest]
  ext x
  unfold actualListDomain renewalAcceptedDomain renewalActualOpenAt listWindowOpen
  change (x.1∉C∨timeValue x.2∈⋃i:Fin 1,clockOpenWindows (normalizedListLength B 1 i)
    (normalizedListOnset B 1 (listPhaseAssembly v) i))↔_
  have hon(i:Fin 1):normalizedListOnset B 1 (listPhaseAssembly v) i=renewalOnset v.2:=by
    funext j;unfold normalizedListOnset;rw [hlen,hw,one_mul]
  simp only [hlen,hon]
  simp

end Caloric.Actual
