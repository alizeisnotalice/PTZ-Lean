import R157.RealReferenceChart
import R157.ActualPositiveDetailDensity
namespace R157
open Set Filter MeasureTheory Function Finset
open scoped Topology ENNReal ComplexConjugate lp
noncomputable section
set_option maxHeartbeats 1200000
variable {d m:ℕ}{A:Aut (d+1)}

lemma real_chart_slice_symmetry (f:VectorTorusChart d m)
    (h:chartConjugation d m f=f)(j:ℤ):
    ∀ᵐu∂torusVol d,f (j,-u)=channelConj m (f (j,u)):=by
  have H:=chartConjugation_ae f
  rw [h] at H
  have hS:∀ᵐu∂torusVol d,f (j,u)=channelConj m (f (j,-u)):=by
    have hP:∀ᵐz∂(Measure.count.prod (torusVol d)),f z=channelConj m (f (z.1,-z.2)):=H
    exact Measure.ae_count_iff.mp (Measure.ae_ae_of_ae_prod hP) j
  filter_upwards [hS] with u hu
  have hu':=congrArg (channelConj m) hu
  rw [show channelConj m (channelConj m (f (j,-u)))=f (j,-u) from channelConjFun_involutive _] at hu'
  exact hu'.symm

lemma real_chart_sliceRep_symmetry (f:VectorTorusChart d m)
    (h:chartConjugation d m f=f)(j:ℤ):
    ∀ᵐu∂torusVol d,vectorChartSliceRep f j (-u)=channelConj m (vectorChartSliceRep f j u):=by
  have H:=vectorChartSliceRep_ae f j
  have H':∀ᵐu∂torusVol d,vectorChartSliceRep f j (-u)=f (j,-u):=
    (torus_neg_preserving d).quasiMeasurePreserving.ae H
  filter_upwards [H,H',real_chart_slice_symmetry f h j] with u h1 h2 h3
  rw [h2,h3,h1]

lemma equal_channel_columns (B D:ChannelEnd m)(h:∀β,B (channelBasis m β)=D (channelBasis m β)):B=D:=by
  apply ContinuousLinearMap.ext
  intro v
  have H:∑β:Fin m,v β•channelBasis m β=v:=(EuclideanSpace.basisFun (Fin m) ℂ).sum_repr _
  rw [←H,map_sum,map_sum]
  simp_rw [map_smul,h]

/-- From the true physical real tuple and real reference, every
operator-valued chart mask is a.e. conjugate-equivariant under
torus reflection. This does not change the underlying L² classes. -/
theorem actual_real_tupleMask_symmetry (R:ReferenceMultiwavelet A m)
    (hR:∀β,realLp (R.psi β))(f:Fin m→FreqL2 (d+1))(hf:∀β,realLp (f β))(j:ℕ):
    ∀ᵐu∂torusVol (d+1),tupleMask (fun β=>referenceChart R (f β)) j (-u)=
      channelEndConj m (tupleMask (fun β=>referenceChart R (f β)) j u):=by
  let g:=fun β=>referenceChart R (f β)
  have hg:∀β,chartConjugation (d+1) m (g β)=g β:=fun β=>
    (actual_realReference_chart_real_iff R hR (f β)).1 (hf β)
  have hAll:∀ᵐu∂torusVol (d+1),∀β,vectorChartSliceRep (g β) j (-u)=
      channelConj m (vectorChartSliceRep (g β) j u):=
    Filter.eventually_all.2 (fun β=>real_chart_sliceRep_symmetry (g β) (hg β) j)
  filter_upwards [hAll] with u hu
  apply equal_channel_columns
  intro β
  rw [tupleMask_column]
  change vectorChartSliceRep (g β) j (-u)=conjugatedChannelEnd (tupleMask g j u) (channelBasis m β)
  rw [conjugatedChannelEnd_apply,channelConj_basis,tupleMask_column]
  exact hu β

/-- A true reflection-invariant mask tuple generates real physical
vectors relative to any real orthonormal reference. -/
theorem actual_symmetric_maskGenerator_real (R:ReferenceMultiwavelet A m)
    (hR:∀β,realLp (R.psi β))(P:TorusMaskData (d+1) m)
    (hP:∀j u,P.b j (-u)=channelEndConj m (P.b j u))(β:Fin m):
    realLp (physicalMaskGenerator R P β):=by
  apply (actual_realReference_chart_real_iff R hR _).2
  unfold physicalMaskGenerator
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply Lp.ext
  have h1:=maskGeneratorChart_ae P β
  have h2:∀ᵐz∂torusChartVolume (d+1),
      maskGeneratorChart P β (chartReflect (d+1) z)=
      (if 0 ≤ z.1 ∧ z.1 ≤ (P.l:ℤ) then P.b z.1.toNat (-z.2) (channelBasis m β) else 0):=
    (chartReflect_preserving (d+1)).quasiMeasurePreserving.ae h1
  filter_upwards [chartConjugation_ae (maskGeneratorChart P β),h1,h2] with z hC hA hB
  rw [hC,hB,hA]
  by_cases hz:0 ≤ z.1 ∧ z.1 ≤ (P.l:ℤ)
  · rw [if_pos hz,if_pos hz,hP]
    change channelConjFun (channelConjFun (P.b z.1.toNat z.2
      (channelConj m (channelBasis m β))))=_
    rw [channelConj_basis,channelConjFun_involutive]
  · simp [hz]
end
end R157
