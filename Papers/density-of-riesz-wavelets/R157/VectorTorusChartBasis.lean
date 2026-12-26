import R157.TorusChartBasis
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
namespace R157
open Set Filter Real Finset MeasureTheory UnitAddTorus
open scoped ENNReal Topology BigOperators InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000
abbrev VChannel (m:ℕ):=EuclideanSpace ℂ (Fin m)
abbrev VectorTorusChart (d m:ℕ):=Lp (VChannel m) 2 (torusChartVolume d)
abbrev MultiIndex (d m:ℕ):=TorusChartIndex d×Fin m

def channelBasis (m:ℕ)(α:Fin m):VChannel m:=EuclideanSpace.basisFun (Fin m) ℂ α
lemma channelBasis_inner (m:ℕ)(α:Fin m)(v:VChannel m):inner ℂ (channelBasis m α) v=v α:=
  EuclideanSpace.basisFun_inner (Fin m) ℂ v α
lemma channelBasis_coords (m:ℕ)(α β:Fin m):channelBasis m β α=if α=β then 1 else 0:=by
  classical
  rw [←channelBasis_inner]
  exact (orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin m) ℂ).orthonormal) α β
def scalarToChannel (m:ℕ)(α:Fin m):ℂ→L[ℂ]VChannel m:=
  (ContinuousLinearMap.id ℂ ℂ).smulRight (channelBasis m α)
lemma scalarToChannel_apply (m:ℕ)(α:Fin m)(z:ℂ):scalarToChannel m α z=z•channelBasis m α:=rfl
def channelAtom (d m:ℕ)(k:MultiIndex d m):VectorTorusChart d m:=
  (scalarToChannel m k.2).compLp (torusChartAtom d k.1)
lemma channelAtom_ae (d m:ℕ)(k:MultiIndex d m):
    channelAtom d m k=ᵐ[torusChartVolume d]
      fun z=>torusChartAtomFun d k.1 z•channelBasis m k.2:=by
  exact ((scalarToChannel m k.2).coeFn_compLp' (torusChartAtom d k.1)).trans
    ((torusChartAtom_ae d k.1).mono fun x hx=>by change scalarToChannel m k.2 (torusChartAtom d k.1 x)=torusChartAtomFun d k.1 x•channelBasis m k.2;rw [hx,scalarToChannel_apply])
def chartChannelCoord (d m:ℕ)(f:VectorTorusChart d m)(α:Fin m):TorusChartL2 d:=
  (innerSL ℂ (channelBasis m α)).compLp f
lemma chartChannelCoord_ae (d m:ℕ)(f:VectorTorusChart d m)(α:Fin m):
    chartChannelCoord d m f α=ᵐ[torusChartVolume d] fun z=>f z α:=by
  exact ((innerSL ℂ (channelBasis m α)).coeFn_compLp f).mono
    (fun x hx=>by change ((innerSL ℂ (channelBasis m α)).compLp f) x=f x α;rw [hx,innerSL_apply_apply,channelBasis_inner])

lemma channelAtom_inner (d m:ℕ)(k:MultiIndex d m)(f:VectorTorusChart d m):
    inner ℂ (channelAtom d m k) f=inner ℂ (torusChartAtom d k.1) (chartChannelCoord d m f k.2):=by
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [channelAtom_ae d m k,torusChartAtom_ae d k.1,chartChannelCoord_ae d m f k.2] with x h1 h2 h3
  rw [h1,h2,h3,inner_smul_left,channelBasis_inner]
  simp [RCLike.inner_apply,mul_comm]

lemma chartChannelCoord_atom (d m:ℕ)(k:MultiIndex d m)(α:Fin m):
    chartChannelCoord d m (channelAtom d m k) α=if α=k.2 then torusChartAtom d k.1 else 0:=by
  classical
  apply Lp.ext
  by_cases h:α=k.2
  · rw [if_pos h]
    filter_upwards [chartChannelCoord_ae d m (channelAtom d m k) α,channelAtom_ae d m k,torusChartAtom_ae d k.1] with x h1 h2 h3
    rw [h1,h2,h3,PiLp.smul_apply,channelBasis_coords,if_pos h,smul_eq_mul,mul_one]
  · rw [if_neg h]
    filter_upwards [chartChannelCoord_ae d m (channelAtom d m k) α,channelAtom_ae d m k,
      Lp.coeFn_zero (μ:=torusChartVolume d) (p:=2) (E:=ℂ)] with x h1 h2 h3
    rw [h1,h2, h3,PiLp.smul_apply,channelBasis_coords,if_neg h,smul_zero]
    rfl

theorem channelAtom_orthonormal (d m:ℕ):Orthonormal ℂ (channelAtom d m):=by
  classical
  rw [orthonormal_iff_ite]
  intro k l
  rw [channelAtom_inner,chartChannelCoord_atom]
  by_cases h:k.2=l.2
  · rw [if_pos h,orthonormal_iff_ite.mp (torusChartAtom_orthonormal d)]
    simp [Prod.ext_iff,h]
  · rw [if_neg h,inner_zero_right,if_neg (fun he=>h (congrArg Prod.snd he))]
lemma channelAtom_complete (d m:ℕ):(Submodule.span ℂ (Set.range (channelAtom d m)))ᗮ=⊥:=by
  apply le_antisymm _ bot_le
  intro f hf
  have hAll:∀α:Fin m,chartChannelCoord d m f α=0:=by
    intro α
    apply (torusChartBasis d).repr.injective
    ext k
    rw [HilbertBasis.repr_apply_apply,map_zero,lp.coeFn_zero,Pi.zero_apply]
    simp only [torusChartBasis,HilbertBasis.coe_mkOfOrthogonalEqBot]
    rw [←channelAtom_inner d m (k,α)]
    exact (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span (Set.mem_range_self _))
  have hAE:∀α:Fin m,(fun x=>f x α)=ᵐ[torusChartVolume d] 0:=by
    intro α
    have H:=chartChannelCoord_ae d m f α
    rw [hAll α] at H
    exact H.symm.trans (Lp.coeFn_zero ℂ 2 (torusChartVolume d))
  have hAllAE:∀ᵐx∂torusChartVolume d,∀α:Fin m,f x α=0:=
    ae_all_iff.mpr hAE
  change f=0
  apply Lp.ext
  filter_upwards [hAllAE,Lp.coeFn_zero (μ:=torusChartVolume d) (p:=2) (E:=VChannel m)] with x h1 h2
  rw [h2]
  apply WithLp.ofLp_injective
  funext α
  exact h1 α
def vectorTorusChartBasis (d m:ℕ):HilbertBasis (MultiIndex d m) ℂ (VectorTorusChart d m):=
  HilbertBasis.mkOfOrthogonalEqBot (channelAtom_orthonormal d m) (channelAtom_complete d m)
end
end R157
