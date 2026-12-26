import R157.PhysicalPositiveTruncation
namespace R157
open Set Filter MeasureTheory Function Finset
open scoped ENNReal Topology BigOperators lp InnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000
variable {d m:ℕ}

def finiteDetailBand (l:ℕ)(j:ℤ):Prop:=0≤j∧j≤(l:ℤ)
instance finiteDetailBandDecidable (l:ℕ)(j:ℤ):Decidable (finiteDetailBand l j):=
  inferInstanceAs (Decidable (0≤j∧j≤(l:ℤ)))
def chartBandMask (l:ℕ)(z:TorusChart d):VChannel m→L[ℂ]VChannel m:=
  if finiteDetailBand l z.1 then ContinuousLinearMap.id ℂ (VChannel m) else 0
lemma chartBandMask_meas (l:ℕ):
    AEStronglyMeasurable (chartBandMask (d:=d) (m:=m) l) (torusChartVolume d):=by
  apply Measurable.aestronglyMeasurable
  apply measurable_from_prod_countable_right
  intro j
  by_cases hj:finiteDetailBand l j <;> simpa [chartBandMask,hj] using measurable_const
lemma chartBandMask_bound (l:ℕ):
    ∀ᵐz∂torusChartVolume d,‖chartBandMask (m:=m) l z‖≤1:=Eventually.of_forall (fun z=>by
  unfold chartBandMask
  split_ifs
  · exact ContinuousLinearMap.norm_id_le
  · simp)
def chartBandProjection (l:ℕ):VectorTorusChart d m→L[ℂ]VectorTorusChart d m:=
  vectorMaskOp (chartBandMask l) (chartBandMask_meas l) zero_le_one (chartBandMask_bound l)
lemma chartBandProjection_ae (l:ℕ)(f:VectorTorusChart d m):
    chartBandProjection l f=ᵐ[torusChartVolume d] fun z=>if finiteDetailBand l z.1 then f z else 0:=by
  refine (vectorMaskOp_ae (chartBandMask l) (chartBandMask_meas l) zero_le_one (chartBandMask_bound l) f).trans ?_
  filter_upwards [] with z
  unfold chartBandMask
  split_ifs <;> simp
lemma chartBandProjection_atom (l:ℕ)(v:MultiIndex d m):
    chartBandProjection l (channelAtom d m v)=if finiteDetailBand l v.1.1 then channelAtom d m v else 0:=by
  classical
  apply Lp.ext
  by_cases hv:finiteDetailBand l v.1.1
  · rw [if_pos hv]
    filter_upwards [chartBandProjection_ae l (channelAtom d m v),channelAtom_ae d m v] with z h1 h2
    rw [h1,h2]
    by_cases hz:z.1=v.1.1
    · rw [if_pos (hz.symm ▸ hv)]
    · simp [torusChartAtomFun,hz]
  · rw [if_neg hv]
    filter_upwards [chartBandProjection_ae l (channelAtom d m v),channelAtom_ae d m v,
      Lp.coeFn_zero (μ:=torusChartVolume d) (p:=2) (E:=VChannel m)] with z h1 h2 h3
    rw [h1,h2,h3]
    by_cases hz:z.1=v.1.1
    · rw [if_neg (fun H=>hv (hz ▸ H))];rfl
    · simp [torusChartAtomFun,hz]

/-- Actual finite detail coefficient support is equivalent to physical
support of the chart in precisely those scale fibers. -/
theorem chartFiniteCoeff_projection_fix (l:ℕ)(f:VectorTorusChart d m)
    (hf:∀v:MultiIndex d m,¬finiteDetailBand l v.1.1→(vectorTorusChartBasis d m).repr f v=0):
    chartBandProjection l f=f:=by
  let b:=vectorTorusChartBasis d m
  have hS:=b.hasSum_repr f
  have hP:HasSum (fun v=>b.repr f v•chartBandProjection l (channelAtom d m v)) (chartBandProjection l f):=by
    simpa only [map_smul,b,vectorTorusChartBasis,HilbertBasis.coe_mkOfOrthogonalEqBot] using hS.mapL (chartBandProjection l)
  have hQ:∀v:MultiIndex d m,b.repr f v•chartBandProjection l (channelAtom d m v)=b.repr f v•b v:=by
    intro v
    rw [chartBandProjection_atom]
    by_cases hv:finiteDetailBand l v.1.1
    · rw [if_pos hv]
      simp only [b,vectorTorusChartBasis,HilbertBasis.coe_mkOfOrthogonalEqBot]
    · rw [if_neg hv,hf v hv,zero_smul,zero_smul]
  exact (hP.congr_fun (fun v=>(hQ v).symm)).unique hS

theorem chartFiniteCoeff_support (l:ℕ)(f:VectorTorusChart d m)
    (hf:∀v:MultiIndex d m,¬finiteDetailBand l v.1.1→(vectorTorusChartBasis d m).repr f v=0):
    ∀ᵐz∂torusChartVolume d,¬finiteDetailBand l z.1→f z=0:=by
  have h:=chartBandProjection_ae l f
  rw [chartFiniteCoeff_projection_fix l f hf] at h
  filter_upwards [h] with z hz hOut
  exact hz.trans (if_neg hOut)

variable {A:Aut (d+1)}
theorem physicalFiniteDetail_chart_support (R:ReferenceMultiwavelet A m)(l:ℕ)(f:FreqL2 (d+1))
    (hf:FinitePositiveDetail R l f):
    ∀ᵐz∂torusChartVolume (d+1),¬finiteDetailBand l z.1 → referenceChart R f z=0:=by
  apply chartFiniteCoeff_support
  intro v hv
  rw [referenceChart_repr R f]
  exact hf v hv
end
end R157
