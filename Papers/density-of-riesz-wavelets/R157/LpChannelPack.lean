import R157.LpIndexEquiv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.InfiniteSum.Real
namespace R157
open Set Filter
open scoped Topology ENNReal lp
noncomputable section
set_option maxHeartbeats 1000000
variable {I:Type*}{m:ℕ}
abbrev ChannelVector (m:ℕ):=EuclideanSpace ℂ (Fin m)

lemma lp_scalar_square_summable (f:ℓ²(I,ℂ)):Summable (fun i=>‖f i‖^2):=by
  simpa [ENNReal.toReal_natCast,Real.rpow_natCast] using (lp.memℓp f).summable (by norm_num:0<(2:ℝ≥0∞).toReal)
lemma lp_vector_square_summable (f:ℓ²(I,ChannelVector m)):Summable (fun i=>‖f i‖^2):=by
  simpa [ENNReal.toReal_natCast,Real.rpow_natCast] using (lp.memℓp f).summable (by norm_num:0<(2:ℝ≥0∞).toReal)
lemma lp_square_norm {E:Type*}[NormedAddCommGroup E](f:ℓ²(I,E)):
    ‖f‖^2=∑' i,‖f i‖^2:=by
  simpa [ENNReal.toReal_natCast,Real.rpow_natCast] using lp.norm_rpow_eq_tsum (p:=2) (by norm_num) f

def packChannelFun (f:ℓ²(I×Fin m,ℂ))(i:I):ChannelVector m:=
  WithLp.toLp 2 (fun α=>f (i,α))
lemma packChannelFun_apply (f:ℓ²(I×Fin m,ℂ))(i:I)(α:Fin m):
    packChannelFun f i α=f (i,α):=rfl
lemma packChannel_norm_sq (f:ℓ²(I×Fin m,ℂ))(i:I):
    ‖packChannelFun f i‖^2=∑α:Fin m,‖f (i,α)‖^2:=by
  rw [EuclideanSpace.norm_sq_eq]
  rfl
lemma packChannel_mem (f:ℓ²(I×Fin m,ℂ)):Memℓp (packChannelFun f) 2:=by
  have H:Summable (fun i:I=>∑'α:Fin m,‖f (i,α)‖^2):=
    ((summable_prod_of_nonneg (fun i:I×Fin m=>sq_nonneg (‖f i‖))).1 (lp_scalar_square_summable f)).2
  have H':Summable (fun i:I=>‖packChannelFun f i‖^2):=by
    simp only [tsum_fintype] at H
    simpa only [packChannel_norm_sq] using H
  exact memℓp_gen (by simpa [ENNReal.toReal_natCast,Real.rpow_natCast] using H')
def unpackChannelFun (f:ℓ²(I,ChannelVector m))(i:I×Fin m):ℂ:=f i.1 i.2
lemma unpackChannel_mem (f:ℓ²(I,ChannelVector m)):Memℓp (unpackChannelFun f) 2:=by
  have H:Summable (fun i:I×Fin m=>‖unpackChannelFun f i‖^2):=by
    apply (summable_prod_of_nonneg (fun i=>sq_nonneg (‖unpackChannelFun f i‖))).2
    constructor
    · intro i;exact (hasSum_fintype _).summable
    · simp only [unpackChannelFun,tsum_fintype,←EuclideanSpace.norm_sq_eq]
      exact lp_vector_square_summable f
  exact memℓp_gen (by simpa [ENNReal.toReal_natCast,Real.rpow_natCast] using H)

/-- Honest scalar/product-index ℓ² to vector channel ℓ² isometric
equivalence; countable chain disintegration does not assume a norm
formula or discard the zero-translation chain. -/
def lpChannelPack (I:Type*)(m:ℕ):ℓ²(I×Fin m,ℂ)≃ₗᵢ[ℂ]ℓ²(I,ChannelVector m) where
  toFun f:=⟨packChannelFun f,packChannel_mem f⟩
  invFun f:=⟨unpackChannelFun f,unpackChannel_mem f⟩
  left_inv f:=by apply lp.ext;funext i;rcases i with ⟨i,α⟩;rfl
  right_inv f:=by apply lp.ext;funext i;apply WithLp.ofLp_injective;funext α;rfl
  map_add' f g:=by apply lp.ext;funext i;apply WithLp.ofLp_injective;funext α;rfl
  map_smul' c f:=by apply lp.ext;funext i;apply WithLp.ofLp_injective;funext α;rfl
  norm_map' f:=by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have h1:‖(⟨packChannelFun f,packChannel_mem f⟩:ℓ²(I,ChannelVector m))‖^2=
        ∑'i:I,‖packChannelFun f i‖^2:=lp_square_norm _
    change ‖(⟨packChannelFun f,packChannel_mem f⟩:ℓ²(I,ChannelVector m))‖^2=‖f‖^2
    rw [h1,lp_square_norm f]
    simp only [packChannel_norm_sq]
    have H: (∑'i:I×Fin m,‖f i‖^2)=(∑'i:I,∑'α:Fin m,‖f (i,α)‖^2):=
      (lp_scalar_square_summable f).tsum_prod' (fun i=> (hasSum_fintype _).summable)
    simpa only [tsum_fintype] using H.symm

lemma lpChannelPack_apply (f:ℓ²(I×Fin m,ℂ))(i:I)(α:Fin m):
    lpChannelPack I m f i α=f (i,α):=rfl
lemma lpChannelPack_symm_apply (f:ℓ²(I,ChannelVector m))(i:I)(α:Fin m):
    (lpChannelPack I m).symm f (i,α)=f i α:=rfl

end
end R157
