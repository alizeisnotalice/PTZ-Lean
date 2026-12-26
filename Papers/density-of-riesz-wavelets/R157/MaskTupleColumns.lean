import R157.PositiveDetailChartSupport
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.Analysis.Normed.Operator.Bilinear
namespace R157
open Set Filter MeasureTheory Finset UnitAddTorus
open scoped ENNReal Topology BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000
variable {d m:ℕ}
abbrev ChannelEnd (m:ℕ):=VChannel m→L[ℂ]VChannel m

/-- Literal vector-valued torus slice at any integer scale. Counting
measure ensures every individual slice, not only almost every scale,
is an actual L² class. -/
lemma vectorChart_slice_memLp (f:VectorTorusChart d m)(j:ℤ):
    MemLp (fun u:Torus d=>f (j,u)) 2 (torusVol d):=by
  have hf:=Lp.memLp f
  have hI:Integrable (fun z:TorusChart d=>‖f z‖^2) (torusChartVolume d):=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hEach:∀j:ℤ,Integrable (fun w:Torus d=>‖f (j,w)‖^2) (torusVol d):=
    Measure.ae_count_iff.mp hI.prod_right_ae
  have hMe:∀j:ℤ,AEStronglyMeasurable (fun w:Torus d=>f (j,w)) (torusVol d):=
    Measure.ae_count_iff.mp hf.aestronglyMeasurable.prodMk_left
  exact (memLp_two_iff_integrable_sq_norm (hMe j)).2 (hEach j)
def vectorChartSlice (f:VectorTorusChart d m)(j:ℤ):Lp (VChannel m) 2 (torusVol d):=
  (vectorChart_slice_memLp f j).toLp _
def vectorChartSliceRep (f:VectorTorusChart d m)(j:ℤ):Torus d→VChannel m:=
  (Lp.aestronglyMeasurable (vectorChartSlice f j)).mk (vectorChartSlice f j)
lemma vectorChartSliceRep_measurable (f:VectorTorusChart d m)(j:ℤ):Measurable (vectorChartSliceRep f j):=
  (Lp.aestronglyMeasurable (vectorChartSlice f j)).measurable_mk
lemma vectorChartSliceRep_ae (f:VectorTorusChart d m)(j:ℤ):
    vectorChartSliceRep f j=ᵐ[torusVol d] (fun u=>f (j,u)):=
  (Lp.aestronglyMeasurable (vectorChartSlice f j)).ae_eq_mk.symm.trans (vectorChart_slice_memLp f j).coeFn_toLp
lemma vectorChartSliceRep_memLp (f:VectorTorusChart d m)(j:ℤ):
    MemLp (vectorChartSliceRep f j) 2 (torusVol d):=
  (vectorChart_slice_memLp f j).ae_eq (vectorChartSliceRep_ae f j).symm

def rankOneColumn (β:Fin m):VChannel m→L[ℂ]ChannelEnd m:=
  ContinuousLinearMap.smulRightL ℂ (VChannel m) (VChannel m) (innerSL ℂ (channelBasis m β))
lemma rankOneColumn_apply (β:Fin m)(v x:VChannel m):
    rankOneColumn β v x=x β•v:=by
  simp [rankOneColumn,ContinuousLinearMap.smulRightL_apply_apply,innerSL_apply_apply,channelBasis_inner]

/-- Actual matrix-valued mask reconstructed from all the physical
tuple's chart columns. It is a finite sum of honest rank-one operators. -/
def tupleMask (f:Fin m→VectorTorusChart d m)(j:ℕ)(u:Torus d):ChannelEnd m:=
  ∑β:Fin m,rankOneColumn β (vectorChartSliceRep (f β) j u)
lemma tupleMask_column (f:Fin m→VectorTorusChart d m)(j:ℕ)(u:Torus d)(β:Fin m):
    tupleMask f j u (channelBasis m β)=vectorChartSliceRep (f β) j u:=by
  classical
  rw [tupleMask,ContinuousLinearMap.sum_apply]
  simp only [rankOneColumn_apply,channelBasis_coords]
  rw [Finset.sum_eq_single β]
  · rw [if_pos rfl,one_smul]
  · intro α hα hne
    rw [if_neg hne,zero_smul]
  · simp
lemma tupleMask_measurable (f:Fin m→VectorTorusChart d m)(j:ℕ):Measurable (tupleMask f j):=
  Finset.measurable_sum _ (fun β _=>(rankOneColumn β).continuous.measurable.comp (vectorChartSliceRep_measurable (f β) j))
lemma tupleMask_memLp (f:Fin m→VectorTorusChart d m)(j:ℕ):
    MemLp (tupleMask f j) 2 (torusVol d):=by
  let F:Fin m→Torus d→ChannelEnd m:=fun β=> (rankOneColumn β) ∘ vectorChartSliceRep (f β) j
  have hF:∀β:Fin m,MemLp (F β) 2 (torusVol d):=by
    intro β
    exact (rankOneColumn β).comp_memLp' (vectorChartSliceRep_memLp (f β) j)
  change MemLp (fun u:Torus d=>∑β:Fin m,F β u) 2 (torusVol d)
  exact memLp_finsetSum (f:=F) Finset.univ (fun β _=>hF β)

/-- Actual L² norm of a single-scale lift equals the genuine torus
L² norm; this is exact counting×Haar disintegration. -/
def chartLevelLift (j:ℤ)(g:Torus d→VChannel m)(z:TorusChart d):VChannel m:=
  if z.1=j then g z.2 else 0
lemma chartLevelLift_measurable (j:ℤ){g:Torus d→VChannel m}(hg:Measurable g):
    Measurable (chartLevelLift j g):=
  Measurable.ite (measurable_fst (measurableSet_singleton _)) (hg.comp measurable_snd) measurable_const
lemma chartLevelLift_eLpNorm (j:ℤ){g:Torus d→VChannel m}(hg:Measurable g):
    eLpNorm (chartLevelLift j g) 2 (torusChartVolume d)=eLpNorm g 2 (torusVol d):=by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp)
      (chartLevelLift_measurable j hg).aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp) hg.aestronglyMeasurable]
  congr 1
  rw [torusChartVolume,lintegral_prod _ ((chartLevelLift_measurable j hg).eNorm.pow_const _).aemeasurable,lintegral_count]
  rw [tsum_eq_single j]
  · simp [chartLevelLift]
  · intro k hk
    simp [chartLevelLift,hk]
lemma chartLevelLift_memLp (j:ℤ){g:Torus d→VChannel m}(hg:Measurable g)(hL:MemLp g 2 (torusVol d)):
    MemLp (chartLevelLift j g) 2 (torusChartVolume d):=by
  rw [memLp_iff,chartLevelLift_eLpNorm j hg]
  exact hL

/-- Column error costs no more than the actual operator-valued L² error. -/
lemma mask_column_eLpNorm_le {a b:Torus d→ChannelEnd m}(ha:Measurable a)(hb:Measurable b)(β:Fin m):
    eLpNorm (fun u=>(b u-a u) (channelBasis m β)) 2 (torusVol d)≤eLpNorm (b-a) 2 (torusVol d):=by
  have hM:‖channelBasis m β‖=1:=((EuclideanSpace.basisFun (Fin m) ℂ).orthonormal).norm_eq_one β
  have hMe:Measurable (fun u=>(b u-a u) (channelBasis m β)):=
    (ContinuousLinearMap.apply ℂ (VChannel m) (channelBasis m β)).continuous.measurable.comp (hb.sub ha)
  apply eLpNorm_mono_ae hMe.aestronglyMeasurable
  filter_upwards [] with u
  have H:‖(b u-a u) (channelBasis m β)‖≤‖b u-a u‖*‖channelBasis m β‖:=
    (b u-a u).le_opNorm _
  rw [hM,mul_one] at H
  exact H

end
end R157
