import Caloric.ActualRenewalLiteralInputBudget

/-! Actual conditional input kernels for the literal source at
every finite stage. Right endpoints furnish the measurable
fallback support. The old location may be singular. Causal
clock adaptation, newest-independent raw density and location,
and closed support all follow from the actual stopped-law CDF;
the stage-zero CDF is constant on the actual empty clock family.
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 1000000

def actualLiteralStageLocation {n k B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {ρ:ℝ}(hρ:0<ρ)(hρ1:ρ<1){C:Set (Spatial 1)}(hC:IsClosed C)
    (η:Measure (SpaceTime 1))[IsFiniteMeasure η](e:Fin k→Bool):
    Kernel (RenewalIncomingParam n) ℝ:=
  renewalOlderLocationKernel (renewalLiteralGroupedKernel hρ hρ1 (actualLiteralStageKernel hB ha hC η n) e)
    (renewalLiteralGroup ρ e) (renewalLiteralRep ρ e)

instance {n k B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {ρ:ℝ}(hρ:0<ρ)(hρ1:ρ<1){C:Set (Spatial 1)}(hC:IsClosed C)
    (η:Measure (SpaceTime 1))[IsFiniteMeasure η](e:Fin k→Bool):
    IsMarkovKernel (actualLiteralStageLocation (n:=n) hB ha hρ hρ1 hC η e):=
  renewalOlderLocationKernel_markov _ _ (renewalLiteralGroup_measurable hρ hρ1 e) _

def actualLiteralFullDensity {n k B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {ρ:ℝ}(hρ:0<ρ)(hρ1:ρ<1){C:Set (Spatial 1)}(hC:IsClosed C)
    (η:Measure (SpaceTime 1))[IsFiniteMeasure η](v:RenewalIncomingParam n×(Fin k→Bool)):ℝ≥0∞:=
  renewalOlderInputDensity (fun i=>renewalListScale B a i.val)
    (renewalLiteralGroupedKernel hρ hρ1 (actualLiteralStageKernel hB ha hC η n) v.2) v.1

theorem actualLiteralStageLocation_support {n k B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {ρ:ℝ}(hρ:0<ρ)(hρ1:ρ<1){C:Set (Spatial 1)}(hC:IsClosed C)
    (η:Measure (SpaceTime 1))[IsFiniteMeasure η](e:Fin k→Bool)(v:RenewalIncomingParam n):
    ∀ᵐx∂actualLiteralStageLocation hB ha hρ hρ1 hC η e v,x∈renewalLiteralGroup ρ e:=by
  let κ:=renewalLiteralGroupedKernel hρ hρ1 (actualLiteralStageKernel hB ha hC η n) e
  let G:=renewalLiteralGroup ρ e
  let x₀:=renewalLiteralRep ρ e
  have hG:MeasurableSet G:=renewalLiteralGroup_measurable hρ hρ1 e
  letI:IsMarkovKernel (renewalOlderLocationKernel κ G x₀):=renewalOlderLocationKernel_markov κ G hG x₀
  have hM:renewalOlderLocationKernel κ G x₀ v G=1:=by
    change renewalGroupLocation κ G x₀ (renewalForgetNewest v.1,v.2) G=1
    exact renewalGroupLocation_support κ hG (renewalLiteralRep_mem hρ hρ1 e) _
  apply ae_iff.mpr
  change renewalOlderLocationKernel κ G x₀ v Gᶜ=0
  rw [measure_compl hG (measure_ne_top _ _),hM,measure_univ,tsub_self]

theorem actualLiteralFullDensity_measurable {n k B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {ρ:ℝ}(hρ:0<ρ)(hρ1:ρ<1){C:Set (Spatial 1)}(hC:IsClosed C)
    (η:Measure (SpaceTime 1))[IsFiniteMeasure η]:
    Measurable (actualLiteralFullDensity (n:=n) (k:=k) hB ha hρ hρ1 hC η):=by
  apply measurable_from_prod_countable_left
  intro i
  change Measurable (renewalOlderInputDensity (fun j:Fin (n+1)=>renewalListScale B a j.val)
    (renewalLiteralGroupedKernel hρ hρ1 (actualLiteralStageKernel hB ha hC η n) i))
  exact renewalOlderInputDensity_measurable _ _

theorem actualLiteralFullDensity_ind {n k B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {ρ:ℝ}(hρ:0<ρ)(hρ1:ρ<1){C:Set (Spatial 1)}(hC:IsClosed C)
    (η:Measure (SpaceTime 1))[IsFiniteMeasure η](e:Fin k→Bool):
    renewalNewestIndependent (fun v:RenewalIncomingParam n=>actualLiteralFullDensity hB ha hρ hρ1 hC η (v,e)):=by
  change renewalNewestIndependent (renewalOlderInputDensity (fun j:Fin (n+1)=>renewalListScale B a j.val)
    (renewalLiteralGroupedKernel hρ hρ1 (actualLiteralStageKernel hB ha hC η n) e))
  exact renewalOlderInputDensity_independent _ _

theorem actualLiteralStageLocation_ind {n k B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {ρ:ℝ}(hρ:0<ρ)(hρ1:ρ<1){C:Set (Spatial 1)}(hC:IsClosed C)
    (η:Measure (SpaceTime 1))[IsFiniteMeasure η](e:Fin k→Bool):
    renewalNewestIndependent (fun v:RenewalIncomingParam n=>actualLiteralStageLocation hB ha hρ hρ1 hC η e v):=
  renewalOlderLocationKernel_independent _ _ _

theorem actualLiteralInput_descended {n k B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {ρ:ℝ}(hρ:0<ρ)(hρ1:ρ<1){C:Set (Spatial 1)}(hC:IsClosed C)
    (η:Measure (SpaceTime 1))[IsFiniteMeasure η](w₀:RenewalPhase):
    renewalDescendedInput w₀ (actualLiteralFullDensity (n:=n) (k:=k) hB ha hρ hρ1 hC η)=
      actualLiteralOldDensity hB ha hρ hρ1 hC η w₀:=rfl

theorem actualLiteralInput_olderClosed {n k B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {ρ:ℝ}(hρ:0<ρ)(hρ1:ρ<1){C:Set (Spatial 1)}(hC:IsClosed C)
    (η:Measure (SpaceTime 1))[IsFiniteMeasure η](e:Fin k→Bool)
    (w:RenewalFamily (n+1))(t:ℝ)(l:Fin (n+1))(hl:l.val<n)
    (ho:renewalActualOpenAt (t/renewalListScale B a l.val) (w l)):
    actualLiteralFullDensity hB ha hρ hρ1 hC η ((w,t),e)=0:=
  renewalOlderInputDensity_closed _ _ w t l hl ho

theorem actualLiteralInput_adapted {n k B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {ρ:ℝ}(hρ:0<ρ)(hρ1:ρ<1){C:Set (Spatial 1)}(hC:IsClosed C)
    (η:Measure (SpaceTime 1))[IsFiniteMeasure η](e:Fin k→Bool):
    let r:Fin (n+1)→ℝ:=fun i=>renewalListScale B a i.val
    let hr:∀i,0<r i:=fun i=>renewalListScale_pos hB ha i.val
    renewalInputDensityAdapted r hr (fun v=>actualLiteralFullDensity hB ha hρ hρ1 hC η (v,e))∧
      renewalInputLawAdapted r hr (actualLiteralStageLocation hB ha hρ hρ1 hC η e):=by
  intro r hr
  let κ:=renewalLiteralGroupedKernel hρ hρ1 (actualLiteralStageKernel hB ha hC η n) e
  let G:=renewalLiteralGroup ρ e
  let x₀:=renewalLiteralRep ρ e
  have hG:=renewalLiteralGroup_measurable hρ hρ1 e
  have hCDF:(∀t,Measurable[renewalFamilyFiltration (fun j:Fin n=>r j.castSucc)
      (fun j=>hr j.castSucc) t] (fun w=>κ.fst w (Iic t)))∧
    (∀q:ℚ,∀t,Measurable[renewalFamilyFiltration (fun j:Fin n=>r j.castSucc)
      (fun j=>hr j.castSucc) t] (fun w=>renewalLocationRestricted κ q w (Iic t))):=by
    cases n with
    | zero =>
        constructor
        · intro t
          have hEq:(fun w:RenewalFamily 0=>κ.fst w (Iic t))=
              fun _=>κ.fst (fun j=>Fin.elim0 j) (Iic t):=by funext w;rw [show w=(fun j=>Fin.elim0 j) by funext j;exact Fin.elim0 j]
          rw [hEq];exact measurable_const
        · intro q t
          have hEq:(fun w:RenewalFamily 0=>renewalLocationRestricted κ q w (Iic t))=
              fun _=>renewalLocationRestricted κ q (fun j=>Fin.elim0 j) (Iic t):=by funext w;rw [show w=(fun j=>Fin.elim0 j) by funext j;exact Fin.elim0 j]
          rw [hEq];exact measurable_const
    | succ n =>
        have hκ:=actualLiteralStage_group_succ (n:=n) hB ha hρ hρ1 hC η e
        have h:=renewalMixedGroupedHitKernel_CDF_past (n:=n) hB ha hC 0 renewalScalarReportCoord
          renewalScalarReportCoord_measurable η hG
        exact h
  exact ⟨renewalOlderInputDensity_adapted r hr κ hCDF.1,
    renewalOlderLocationKernel_adapted r hr κ hG x₀ hCDF.1 hCDF.2⟩

end Caloric.Actual
