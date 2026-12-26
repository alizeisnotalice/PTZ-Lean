import R157.MaskTupleColumns
namespace R157
open Set Filter MeasureTheory Finset UnitAddTorus
open scoped ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 1400000
variable {d m:ℕ}{A:Aut (d+1)}

/-- Every actual column budget lifts to the true physical generators;
the chosen finite scale cutoff is exactly preserved. -/
theorem actual_physical_tuple_mask_budget (R:ReferenceMultiwavelet A m)
    (f:Fin m→FreqL2 (d+1))(P:TorusMaskData (d+1) m)
    (hf:∀β,FinitePositiveDetail R P.l (f β))(hMe:∀j,Measurable (P.b j)):
    ∀β,ENNReal.ofReal ‖physicalMaskGenerator R P β-f β‖≤
      ∑j∈Finset.Icc 0 P.l,eLpNorm (P.b j-tupleMask (fun β=>referenceChart R (f β)) j) 2 (torusVol (d+1)):=by
  intro β
  let g:=fun β=>referenceChart R (f β)
  let a:=tupleMask g
  let b:=P.b
  let diff:=fun j u=>(b j u-a j u) (channelBasis m β)
  have hDMe:∀j,Measurable (diff j):=fun j=>
    (ContinuousLinearMap.apply ℂ (VChannel m) (channelBasis m β)).continuous.measurable.comp
      ((hMe j).sub (tupleMask_measurable g j))
  have hRep:∀ᵐz∂torusChartVolume (d+1),∀j∈Finset.Icc 0 P.l,
      vectorChartSliceRep (g β) j z.2=g β ((j:ℤ),z.2):=
    (Filter.eventually_all_finset _).2 (fun j _=>
      Measure.quasiMeasurePreserving_snd.ae (vectorChartSliceRep_ae (g β) j))
  have hSupport:=physicalFiniteDetail_chart_support R P.l (f β) (hf β)
  have hGen:=maskGeneratorChart_ae P β
  have hAe:(fun z=>maskGeneratorChart P β z-g β z)=ᵐ[torusChartVolume (d+1)]
      (∑j∈Finset.Icc 0 P.l,chartLevelLift (j:ℤ) (diff j)):=by
    filter_upwards [hRep,hSupport,hGen] with z hRep hSupport hGen
    simp only [Finset.sum_apply]
    rw [hGen]
    by_cases hz:finiteDetailBand P.l z.1
    · have hZ:0≤z.1∧z.1≤(P.l:ℤ):=hz
      have hN:(z.1.toNat:ℤ)=z.1:=Int.toNat_of_nonneg hz.1
      have hj:z.1.toNat∈Finset.Icc 0 P.l:=Finset.mem_Icc.mpr ⟨Nat.zero_le _,by omega⟩
      rw [if_pos hZ,Finset.sum_eq_single z.1.toNat]
      · rw [chartLevelLift,if_pos hN.symm]
        change P.b z.1.toNat z.2 (channelBasis m β)-g β z=
          (P.b z.1.toNat z.2-tupleMask g z.1.toNat z.2) (channelBasis m β)
        rw [ContinuousLinearMap.sub_apply,tupleMask_column,hRep _ hj,hN]
      · intro j hj' hne
        unfold chartLevelLift
        rw [if_neg]
        intro H;apply hne;omega
      · exact fun h=>False.elim (h hj)
    · have hz':¬(0≤z.1∧z.1≤(P.l:ℤ)):=hz
      have hZ:g β z=0:=hSupport hz
      rw [if_neg hz',hZ,sub_zero,Finset.sum_eq_zero]
      intro j hj
      unfold chartLevelLift
      rw [if_neg]
      intro he
      apply hz
      have H:=Finset.mem_Icc.mp hj
      unfold finiteDetailBand
      omega
  have hChart:referenceChart R (physicalMaskGenerator R P β)=maskGeneratorChart P β:=
    (referenceChart R).apply_symm_apply _
  rw [←(referenceChart R).norm_map,map_sub,hChart,Lp.norm_def]
  have hFin:eLpNorm (maskGeneratorChart P β-g β) 2 (torusChartVolume (d+1))≠⊤:=
    Lp.eLpNorm_ne_top _
  rw [ENNReal.ofReal_toReal hFin]
  have hAe':(maskGeneratorChart P β-g β)=ᵐ[torusChartVolume (d+1)]
      (∑j∈Finset.Icc 0 P.l,chartLevelLift (j:ℤ) (diff j)):=
    (Lp.coeFn_sub _ _).trans hAe
  rw [eLpNorm_congr_ae hAe']
  refine (eLpNorm_sum_le (by norm_num:1≤(2:ℝ≥0∞))).trans ?_
  apply Finset.sum_le_sum
  intro j hj
  rw [chartLevelLift_eLpNorm _ (hDMe j)]
  exact mask_column_eLpNorm_le (tupleMask_measurable g j) (hMe j) β
end
end R157
