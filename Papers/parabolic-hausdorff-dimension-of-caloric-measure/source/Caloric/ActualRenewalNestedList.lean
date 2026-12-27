import Caloric.ActualRenewalNestedMarkov

/-! Literal finite older-to-newer physical list continuation. The
previous clock domain is a subset of the new full clock domain.
The genuine mixed full-hit law is the report of the actual
physical hit measure. Inserting the previous list hit before
continuing by a truly independent Wiener future preserves the
entire new hit law, even before any AC assumption or conditional
group-density choice. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 900000

theorem renewalForgetNewest_domain_subset {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (w:RenewalFamily (n+2))(C:Set (Spatial 1)):
    renewalTailDomain B a (renewalForgetNewest w) C 0⊆
      renewalTailDomain B a w C 0:=by
  intro z hz
  by_cases hNot : z ∈ renewalTailDomain B a w C 0
  · exact hNot
  exfalso
  have hNew: z.1∈C∧∀i:Fin (n+2),0 ≤ i.val→
      ¬renewalActualOpenAt (timeValue z.2/renewalListScale B a i.val) (w i):=
    (renewalTailDomain_notMem_iff hB ha w C 0 z).mp hNot
  exact ((renewalTailDomain_notMem_iff hB ha (renewalForgetNewest w) C 0 z).mpr
    ⟨hNew.1,fun j hj=>hNew.2 j.castSucc hj⟩) hz

def renewalPhysicalReport (L:Spatial 1→ℝ)(z:SpaceTime 1):ℝ×ℝ:=
  (timeValue z.2,L z.1)

theorem renewalPhysicalReport_measurable (L:Spatial 1→ℝ)(hL:Measurable L):
    Measurable (renewalPhysicalReport L):=
  (continuous_timeValue.measurable.comp measurable_snd).prodMk (hL.comp measurable_fst)

/-- Exact physical hit report from a previous or current finite list. -/
theorem renewalMixedHitKernel_physical_bind {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C)(m:ℕ)(L:Spatial 1→ℝ)(hL:Measurable L)
    (η:Measure (SpaceTime 1))[IsFiniteMeasure η](w:RenewalFamily (n+1)):
    renewalMixedHitKernel hB ha hC m L η w=
      Measure.map (renewalPhysicalReport L)
        (η.bind (actualPhysicalHitKernel (renewalTailDomain_open B a w hC m))):=by
  let D:=renewalTailDomain B a w C m
  let J:=actualPhysicalHitKernel (renewalTailDomain_open B a w hC m)
  let Q:=renewalPhysicalReport L
  have hQ:=renewalPhysicalReport_measurable L hL
  ext S hS
  rw [renewalMixedHitKernel_apply hB ha hC m L hL η w hS,
    Measure.map_apply hQ hS,Measure.bind_apply (hQ hS) (Kernel.measurable J).aemeasurable]
  apply lintegral_congr
  intro z
  change renewalTailPhysicalHitKernel hB ha hC m z L w S=J z (Q ⁻¹' S)
  rw [show J=actualPhysicalHitKernel (renewalTailDomain_open B a w hC m) from rfl,
    actualPhysicalHitKernel_apply _ _ (hQ hS)]
  unfold renewalTailPhysicalHitKernel
  rw [actualRenewalHitKernel_apply _ _ _ _ (renewalTailHitRecord_measurable hB ha hC m z L hL) _ hS]
  congr 1

/-- Actual source next-stage mixed full law, as previous real
physical hitting measure followed by the next true finite-list
physical kernel. No loss of nonfinite paths or hidden new
randomness in the same-path identification. -/
theorem renewalMixedNextHit_restarted {n M:ℕ}(hM:16 ≤ M){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty)
    (L:Spatial 1→ℝ)(hL:Measurable L)(η:Measure (SpaceTime 1))[IsFiniteMeasure η]
    (w:RenewalFamily (n+2)):
    let hB:0<2*M:=by omega
    let D:=renewalTailDomain (2*M) a (renewalForgetNewest w) C 0
    let Ω:=renewalTailDomain (2*M) a w C 0
    let hD:=renewalTailDomain_open (2*M) a (renewalForgetNewest w) hC.isClosed 0
    let hΩ:=renewalTailDomain_open (2*M) a w hC.isClosed 0
    renewalMixedHitKernel hB ha hC.isClosed 0 L η w=
      Measure.map (renewalPhysicalReport L)
        ((η.bind (actualPhysicalHitKernel hD)).bind (actualPhysicalHitKernel hΩ)):=by
  intro hB D Ω hD hΩ
  have hDc:Dᶜ.Nonempty:=
    renewalTail_complement_nonempty hM ha (renewalForgetNewest w) hC hCn 0
      (0,timeMake 0)
  have hSub:D⊆Ω:=renewalForgetNewest_domain_subset hB ha w C
  rw [actualNestedPhysicalHitKernel_bind_entrance hD hDc hΩ hSub η]
  exact renewalMixedHitKernel_physical_bind hB ha hC.isClosed 0 L hL η w

end Caloric.Actual
