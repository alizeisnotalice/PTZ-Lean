import R157.FullMaskGeneratorChart
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import R157.AffineIntegerComposition
namespace R157
open Set Filter MeasureTheory Function Finset UnitAddTorus
open scoped ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 1300000
variable {d m:ℕ}
def chartIntShift (i:ℤ)(z:TorusChart d):TorusChart d:=(z.1-i,z.2)
lemma chartIntShift_preserving (i:ℤ):
    MeasurePreserving (chartIntShift (d:=d) i) (torusChartVolume d) (torusChartVolume d):=
  (intShift_count_preserving i).prod (MeasurePreserving.id (torusVol d))

/-- Exact modulation on nonnegative-level charts; phase one is merely
a harmless extension to negative levels, which are never used in the
source's positive-level transfer. -/
def chartIntegerPhase (M:Matrix (Fin d) (Fin d) ℤ)(i:ℤ)(k:ZVec d)(z:TorusChart d):ℂ:=
  if i≤z.1 then mFourier ((integerFreq M)^[(z.1-i).toNat] k) z.2 else 1
lemma chartIntegerPhase_measurable (M:Matrix (Fin d) (Fin d) ℤ)(i:ℤ)(k:ZVec d):
    Measurable (chartIntegerPhase M i k):=by
  apply measurable_from_prod_countable_right
  intro j
  by_cases h:i≤j
  · simpa [chartIntegerPhase,h] using (mFourier ((integerFreq M)^[(j-i).toNat] k)).continuous.measurable
  · simp [chartIntegerPhase,h]
lemma chartIntegerPhase_norm (M:Matrix (Fin d) (Fin d) ℤ)(i:ℤ)(k:ZVec d)(z:TorusChart d):
    ‖chartIntegerPhase M i k z‖=1:=by
  unfold chartIntegerPhase
  split_ifs
  · simp [mFourier,fourier_apply,norm_prod,Circle.norm_coe]
  · simp

def chartIntegerMul (M:Matrix (Fin d) (Fin d) ℤ)(i:ℤ)(k:ZVec d)(z:TorusChart d):VChannel m→L[ℂ]VChannel m:=
  chartIntegerPhase M i k z•ContinuousLinearMap.id ℂ (VChannel m)
lemma chartIntegerMul_meas (M:Matrix (Fin d) (Fin d) ℤ)(i:ℤ)(k:ZVec d):
    AEStronglyMeasurable (chartIntegerMul (m:=m) M i k) (torusChartVolume d):=
  ((chartIntegerPhase_measurable M i k).smul measurable_const).aestronglyMeasurable
lemma chartIntegerMul_bound (M:Matrix (Fin d) (Fin d) ℤ)(i:ℤ)(k:ZVec d):
    ∀ᵐz∂torusChartVolume d,‖chartIntegerMul (m:=m) M i k z‖≤1:=
  Eventually.of_forall (fun z=>by
    unfold chartIntegerMul
    rw [norm_smul,chartIntegerPhase_norm,one_mul]
    exact ContinuousLinearMap.norm_id_le)
def chartIntegerAff (M:Matrix (Fin d) (Fin d) ℤ)(i:ℤ)(k:ZVec d):
    VectorTorusChart d m→L[ℂ]VectorTorusChart d m:=
  (vectorMaskOp (chartIntegerMul M i k) (chartIntegerMul_meas M i k) zero_le_one
    (chartIntegerMul_bound M i k)).comp
    (Lp.compMeasurePreservingₗᵢ ℂ (chartIntShift i) (chartIntShift_preserving i)).toContinuousLinearMap
lemma chartIntegerAff_ae (M:Matrix (Fin d) (Fin d) ℤ)(i:ℤ)(k:ZVec d)(f:VectorTorusChart d m):
    chartIntegerAff M i k f=ᵐ[torusChartVolume d] fun z=>chartIntegerPhase M i k z•f (chartIntShift i z):=by
  let S:VectorTorusChart d m→ₗᵢ[ℂ]VectorTorusChart d m:=Lp.compMeasurePreservingₗᵢ ℂ (chartIntShift i) (chartIntShift_preserving (d:=d) i)
  have hS:S f=ᵐ[torusChartVolume d] fun z=>f (chartIntShift i z):=Lp.coeFn_compMeasurePreserving f _
  exact (vectorMaskOp_ae (chartIntegerMul M i k) (chartIntegerMul_meas M i k) zero_le_one
    (chartIntegerMul_bound M i k) (S f)).trans (hS.mono (fun z hz=>by
      change chartIntegerMul M i k z (S f z)=_
      unfold chartIntegerMul
      rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,hz]))

/-- Exact chart scale-translation group action on every chart atom
with nonnegative detail level. -/
theorem chartIntegerAff_atom (M:Matrix (Fin d) (Fin d) ℤ)(i:ℤ)(k n:ZVec d)(j:ℕ)(α:Fin m):
    chartIntegerAff M i k (channelAtom d m ((j,n),α))=
      channelAtom d m ((i+(j:ℤ),((integerFreq M)^[j]) k+n),α):=by
  apply Lp.ext
  have hA:=chartIntegerAff_ae M i k (channelAtom d m ((j,n),α))
  have hB:= (chartIntShift_preserving (d:=d) i).quasiMeasurePreserving.ae_eq_comp
    (channelAtom_ae d m ((j,n),α))
  have hC:=channelAtom_ae d m ((i+(j:ℤ),((integerFreq M)^[j]) k+n),α)
  filter_upwards [hA,hB,hC] with z hA hB hC
  simp only [Function.comp_apply] at hB
  rw [hA,hB,hC]
  unfold torusChartAtomFun chartIntShift
  by_cases hz:z.1=i+(j:ℤ)
  · have hZ:z.1-i=(j:ℤ):=by omega
    have hi:i≤z.1:=by omega
    simp only [hZ,ite_true,if_pos rfl,if_pos hz,chartIntegerPhase,if_pos hi,Int.toNat_natCast,smul_smul,mFourier_add]
  · have hZ:z.1-i≠(j:ℤ):=by omega
    simp [hZ,hz]

/-- Direct chart receiver for the finite generator and all input atoms.
The equality follows from the unique active scale on each fibre. -/
theorem chartIntegerAff_mask_generator (M:Matrix (Fin d) (Fin d) ℤ)
    (P:TorusMaskData d m)(hIter:∀j k u,mFourier k ((P.τ^[j]) u)=mFourier ((integerFreq M)^[j] k) u)
    (i:ℤ)(k:ZVec d)(β:Fin m):
    chartIntegerAff M i k (maskGeneratorChart P β)=actualFullMaskOp P (channelAtom d m ((i,k),β)):=by
  apply Lp.ext
  have hA:=chartIntegerAff_ae M i k (maskGeneratorChart P β)
  have hB:=(chartIntShift_preserving (d:=d) i).quasiMeasurePreserving.ae_eq_comp (maskGeneratorChart_ae P β)
  have hC:=mask_atom_ae P ((i,k),β)
  filter_upwards [hA,hB,hC] with z h1 h2 h3
  simp only [Function.comp_apply] at h2
  let F:VectorTorusChart d m:=actualFullMaskOp P (channelAtom d m ((i,k),β))
  change F z = _ at h3
  change chartIntegerAff M i k (maskGeneratorChart P β) z = F z
  rw [h1,h2,h3]
  let n:=z.1-i
  by_cases hn:0≤n∧n≤(P.l:ℤ)
  · have hI:(n.toNat:ℤ)=n:=Int.toNat_of_nonneg hn.1
    have hN:n.toNat∈Finset.Icc 0 P.l:=by apply Finset.mem_Icc.mpr;omega
    have hE:z.1=i+(n.toNat:ℤ):=by omega
    have hPos:i≤z.1:=by omega
    change _•(if 0≤n∧n≤(P.l:ℤ) then P.b n.toNat z.2 (channelBasis m β) else 0)=_
    rw [if_pos hn,Finset.sum_eq_single n.toNat]
    · rw [if_pos hE,hIter,chartIntegerPhase,if_pos hPos]
    · intro j hj hne
      rw [if_neg]
      intro H
      apply hne
      omega
    · exact fun h=>False.elim (h hN)
  · change _•(if 0≤n∧n≤(P.l:ℤ) then P.b n.toNat z.2 (channelBasis m β) else 0)=_
    rw [if_neg hn,smul_zero,Finset.sum_eq_zero]
    intro j hj
    rw [if_neg]
    intro he
    apply hn
    have H:=Finset.mem_Icc.mp hj
    omega
end
end R157
