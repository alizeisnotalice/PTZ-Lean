import Caloric.ActualRenewalTailHitCDF
import Caloric.ActualRenewalOlderInput

/-! True group-restricted hit CDF, as used by the source at each
parent/child split. A Borel group restriction is the genuine
path-success event with reported spatial coordinate in that group;
the same past reconstruction preserves it through the time cut.
No arbitrary conditional law selected after viewing future clocks. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 850000

variable {W E H:Type*}[mW:MeasurableSpace W][MeasurableSpace E][MeasurableSpace H]

theorem actualRenewalHitKernel_group_eq (ν:Measure E)[IsFiniteMeasure ν]
    (A:Set (W×E))(hA:MeasurableSet A)(Z:W×E→ℝ×ℝ)(hZ:Measurable Z)
    {G:Set ℝ}(hG:MeasurableSet G):
    (actualRenewalHitKernel ν A hA Z).restrict (MeasurableSet.univ.prod hG)=
      actualRenewalHitKernel ν (A∩{v|(Z v).2∈G}) (hA.inter (hZ.snd hG)) Z:=by
  ext w S hS
  rw [Kernel.restrict_apply' _ _ _ hS,
    actualRenewalHitKernel_apply _ _ _ _ hZ _ (hS.inter (MeasurableSet.univ.prod hG)),
    actualRenewalHitKernel_apply _ _ _ _ hZ _ hS]
  congr 1
  ext e
  simp [and_assoc,and_left_comm,and_comm]

theorem actualHitKernel_group_CDF_past
    (ℱ:Filtration ℝ mW)
    (history:ℝ→ W→ H)(hHist:∀t,Measurable[ℱ t] (history t))
    (reconstruct:ℝ→ H→ W)(hR:∀t,Measurable (reconstruct t))
    (ν:Measure E)[IsFiniteMeasure ν]
    (A:Set (W×E))(hA:MeasurableSet A)
    (Z:W×E→ℝ×ℝ)(hZ:Measurable Z)
    (hInv:∀t (w:W) e,
      let w':=reconstruct t (history t w)
      ((w,e)∈A∧(Z (w,e)).1 ≤ t)↔((w',e)∈A∧(Z (w',e)).1 ≤ t))
    (hVal:∀t (w:W) e,(w,e)∈A→(Z (w,e)).1 ≤ t→
      (Z (reconstruct t (history t w),e)).2=(Z (w,e)).2)
    {G:Set ℝ}(hG:MeasurableSet G):
    let κ:=(actualRenewalHitKernel ν A hA Z).restrict (MeasurableSet.univ.prod hG)
    (∀t,Measurable[ℱ t] (fun w=>κ.fst w (Iic t)))∧
      (∀q:ℚ,∀t,Measurable[ℱ t]
        (fun w=>renewalLocationRestricted κ q w (Iic t))):=by
  intro κ
  let A':Set (W×E):=A∩{v|(Z v).2∈G}
  have hA':MeasurableSet A':=hA.inter (hZ.snd hG)
  have he:κ=actualRenewalHitKernel ν A' hA' Z:=
    actualRenewalHitKernel_group_eq ν A hA Z hZ hG
  have hInv':∀t w e,
      let w':=reconstruct t (history t w)
      ((w,e)∈A'∧(Z (w,e)).1 ≤ t)↔((w',e)∈A'∧(Z (w',e)).1 ≤ t):=by
    intro t w e w'
    have h:=hInv t w e
    constructor
    · rintro ⟨⟨h1,hG₀⟩,h2⟩
      obtain ⟨h3,h4⟩:=h.mp ⟨h1,h2⟩
      refine ⟨⟨h3,?_⟩,h4⟩
      change (Z (reconstruct t (history t w),e)).2∈G
      rw [hVal t w e h1 h2]
      exact hG₀
    · rintro ⟨⟨h3,hG₁⟩,h4⟩
      obtain ⟨h1,h2⟩:=h.mpr ⟨h3,h4⟩
      refine ⟨⟨h1,?_⟩,h2⟩
      change (Z (w,e)).2∈G
      rw [←hVal t w e h1 h2]
      exact hG₁
  rw [he]
  exact actualHitKernel_CDF_past ℱ history hHist reconstruct hR ν A' hA' Z hZ
    hInv' (fun t w e h1 h2=>hVal t w e h1.1 h2)

def renewalTailPhysicalGroupedHitKernel {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C)(m:ℕ)(z:SpaceTime 1)(L:Spatial 1→ℝ)
    {G:Set ℝ}(hG:MeasurableSet G):Kernel (RenewalFamily (n+1)) (ℝ×ℝ):=
  (renewalTailPhysicalHitKernel hB ha hC m z L).restrict (MeasurableSet.univ.prod hG)

instance {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a){C:Set (Spatial 1)}(hC:IsClosed C)
    (m:ℕ)(z:SpaceTime 1)(L:Spatial 1→ℝ){G:Set ℝ}(hG:MeasurableSet G):
    IsFiniteKernel (renewalTailPhysicalGroupedHitKernel (n:=n) hB ha hC m z L hG):=by
  unfold renewalTailPhysicalGroupedHitKernel
  infer_instance

theorem renewalTailPhysicalGroupedHitKernel_CDF_past {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C)(m:ℕ)(z:SpaceTime 1)
    (L:Spatial 1→ℝ)(hL:Measurable L){G:Set ℝ}(hG:MeasurableSet G):
    let r:Fin (n+1)→ℝ:=fun i=>renewalListScale B a i.val
    let hr:∀i,0<r i:=fun i=>renewalListScale_pos hB ha i.val
    let κ:=renewalTailPhysicalGroupedHitKernel (n:=n) hB ha hC m z L hG
    (∀t,Measurable[renewalFamilyFiltration r hr t] (fun w=>κ.fst w (Iic t)))∧
    (∀q:ℚ,∀t,Measurable[renewalFamilyFiltration r hr t]
      (fun w=>renewalLocationRestricted κ q w (Iic t))):=by
  intro r hr κ
  have hHist:∀t,Measurable[renewalFamilyFiltration r hr t] (renewalFamilyHistory r t):=
    fun t=>measurable_iff_comap_le.mpr le_rfl
  exact actualHitKernel_group_CDF_past (renewalFamilyFiltration r hr) _ hHist _
    (renewalFamilyReconstruct_measurable r) (wienerMeasure 1) _
    (renewalTailHitSuccess_measurable hB ha hC m z) _ (renewalTailHitRecord_measurable hB ha hC m z L hL)
    (fun t w p=>(renewalTailHit_record_reconstruct hB ha w hC m z p t).1)
    (fun t w p hFin hTime=>by
      unfold renewalTailHitRecord
      rw [←(renewalTailHit_record_reconstruct hB ha w hC m z p t).2 hFin hTime]) hG

theorem renewalTailPhysicalGroupedHitKernel_time_le {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C)(m:ℕ)(z:SpaceTime 1)(L:Spatial 1→ℝ)
    {G:Set ℝ}(hG:MeasurableSet G)(w:RenewalFamily (n+1)):
    (renewalTailPhysicalGroupedHitKernel hB ha hC m z L hG w).fst≤
      (renewalTailPhysicalHitKernel hB ha hC m z L w).fst:=by
  rw [renewalTailPhysicalGroupedHitKernel,Kernel.restrict_apply]
  exact Measure.map_mono Measure.restrict_le_self measurable_fst

theorem renewalTailPhysicalGroupedHitKernel_closed_support {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C)(m:ℕ)(z:SpaceTime 1)(L:Spatial 1→ℝ)(hL:Measurable L)
    {G:Set ℝ}(hG:MeasurableSet G)(w:RenewalFamily (n+1)):
    ∀ᵐt∂(renewalTailPhysicalGroupedHitKernel hB ha hC m z L hG w).fst,
      ∀j:Fin (n+1),m ≤ j.val→
        ¬renewalActualOpenAt (t/renewalListScale B a j.val) (w j):=
  (Measure.absolutelyContinuous_of_le (renewalTailPhysicalGroupedHitKernel_time_le hB ha hC m z L hG w)).ae_le
    (renewalTailPhysicalHitKernel_closed_support hB ha hC m z L hL w)

theorem renewalTailPhysicalGroupedHitKernel_group_support {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C)(m:ℕ)(z:SpaceTime 1)(L:Spatial 1→ℝ)
    {G:Set ℝ}(hG:MeasurableSet G)(w:RenewalFamily (n+1)):
    renewalTailPhysicalGroupedHitKernel hB ha hC m z L hG w (univ×ˢ Gᶜ)=0:=by
  rw [renewalTailPhysicalGroupedHitKernel,Kernel.restrict_apply' _ _ _ (MeasurableSet.univ.prod hG.compl)]
  rw [show (univ×ˢ Gᶜ:Set (ℝ×ℝ))∩(univ×ˢ G)=∅ from by ext x;simp,measure_empty]

end Caloric.Actual
