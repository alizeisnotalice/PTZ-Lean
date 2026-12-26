import R157.ChannelConjugation
import R157.TorusOrbitErasure
import R157.RealAffineSymmetry
namespace R157
open Set Filter MeasureTheory UnitAddTorus
open scoped ENNReal Topology ComplexConjugate lp
noncomputable section
set_option maxHeartbeats 1200000
variable {d m:ℕ}{A:Aut (d+1)}

def chartReflect (d:ℕ)(z:TorusChart d):TorusChart d:=(z.1,-z.2)
lemma chartReflect_preserving (d:ℕ):
    MeasurePreserving (chartReflect d) (torusChartVolume d) (torusChartVolume d):=
  (MeasurePreserving.id Measure.count).prod (torus_neg_preserving d)

def chartConjugation (d m:ℕ):VectorTorusChart d m→L[ℝ]VectorTorusChart d m:=
  ((channelConj m).toContinuousLinearMap.compLpL (p:=2) (μ:=torusChartVolume d)).comp
    (Lp.compMeasurePreservingₗᵢ ℝ (chartReflect d) (chartReflect_preserving d)).toContinuousLinearMap
lemma chartConjugation_ae (f:VectorTorusChart d m):
    chartConjugation d m f=ᵐ[torusChartVolume d] fun z=>channelConj m (f (chartReflect d z)):=by
  let g:=Lp.compMeasurePreservingₗᵢ ℝ (chartReflect d) (chartReflect_preserving d) f
  have hG:g=ᵐ[torusChartVolume d] fun z=>f (chartReflect d z):=Lp.coeFn_compMeasurePreserving f _
  have hC:∀ᵐ z∂torusChartVolume d,chartConjugation d m f z=channelConj m (g z):=
    ((channelConj m).toContinuousLinearMap).coeFn_compLp g
  filter_upwards [hG,hC] with z hz hCz
  rw [hCz,hz]
lemma chartConjugation_complex_smul (z:ℂ)(f:VectorTorusChart d m):
    chartConjugation d m (z•f)=conj z•chartConjugation d m f:=by
  apply Lp.ext
  have hScalar:∀ᵐx∂torusChartVolume d,(z•f) (chartReflect d x)=z•f (chartReflect d x):=
    (chartReflect_preserving d).quasiMeasurePreserving.ae (Lp.coeFn_smul z f)
  filter_upwards [chartConjugation_ae (z•f),chartConjugation_ae f,
    Lp.coeFn_smul (conj z) (chartConjugation d m f),hScalar] with x h1 h2 h3 h4
  rw [h1,h3,Pi.smul_apply,h2,h4]
  exact channelConjFun_complex_smul z _

lemma mFourier_neg_argument (k:ZVec d)(u:Torus d):mFourier k (-u)=conj (mFourier k u):=by
  rw [←mFourier_neg]
  simp only [mFourier,ContinuousMap.coe_mk,Pi.neg_apply,fourier_apply,smul_neg,neg_smul]

lemma chartConjugation_atom (v:MultiIndex d m):
    chartConjugation d m (channelAtom d m v)=channelAtom d m v:=by
  apply Lp.ext
  have hRef:∀ᵐz∂torusChartVolume d,channelAtom d m v (chartReflect d z)=
      torusChartAtomFun d v.1 (chartReflect d z)•channelBasis m v.2:=
    (chartReflect_preserving d).quasiMeasurePreserving.ae (channelAtom_ae d m v)
  filter_upwards [chartConjugation_ae (channelAtom d m v),channelAtom_ae d m v,hRef] with z h1 h2 h3
  rw [h1,h2,h3,show channelConj m
    (torusChartAtomFun d v.1 (chartReflect d z)•channelBasis m v.2)=
      conj (torusChartAtomFun d v.1 (chartReflect d z))•channelConj m (channelBasis m v.2) from
      channelConjFun_complex_smul _ _,channelConj_basis]
  unfold torusChartAtomFun chartReflect
  by_cases hz:z.1=v.1.1
  · simp [hz,mFourier_neg_argument]
  · simp [hz]

/-- For real physical reference wavelets, physical conjugation is
exactly chart reflection-conjugation. The equality is derived by the
actual complete Hilbert expansion on both sides. -/
theorem actual_realReference_chart_conjugation (R:ReferenceMultiwavelet A m)
    (hR:∀β,realLp (R.psi β))(f:FreqL2 (d+1)):
    referenceChart R (conjugationLp f)=chartConjugation (d+1) m (referenceChart R f):=by
  let C:FreqL2 (d+1)→L[ℝ]VectorTorusChart (d+1) m:=
    (referenceChart R).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
  let L:=C.comp conjugationLp
  let U:FreqL2 (d+1)→L[ℝ]VectorTorusChart (d+1) m:=(chartConjugation (d+1) m).comp C
  have hLeft:HasSum (fun v=>L (R.basis.repr f v•R.basis v)) (L f):=(R.basis.hasSum_repr f).mapL L
  have hRight:HasSum (fun v=>U (R.basis.repr f v•R.basis v)) (U f):=(R.basis.hasSum_repr f).mapL U
  have hEq:∀v:MultiIndex (d+1) m,L (R.basis.repr f v•R.basis v)=U (R.basis.repr f v•R.basis v):=by
    intro v
    have hReal:realLp (R.basis v):=by rw [R.atom];exact actualSpatialAffine_real A _ _ (hR _)
    change referenceChart R (conjugationLp (R.basis.repr f v•R.basis v))=
      chartConjugation (d+1) m (referenceChart R (R.basis.repr f v•R.basis v))
    rw [conjugationLp_complex_smul,show conjugationLp (R.basis v)=R.basis v from hReal,
      map_smul,map_smul,chartConjugation_complex_smul,referenceChart_atom,chartConjugation_atom]
  exact hLeft.unique (hRight.congr_fun hEq)

lemma actual_realReference_chart_real_iff (R:ReferenceMultiwavelet A m)
    (hR:∀β,realLp (R.psi β))(f:FreqL2 (d+1)):
    realLp f ↔ chartConjugation (d+1) m (referenceChart R f)=referenceChart R f:=by
  unfold realLp
  rw [←actual_realReference_chart_conjugation R hR]
  exact (referenceChart R).injective.eq_iff.symm
end
end R157
