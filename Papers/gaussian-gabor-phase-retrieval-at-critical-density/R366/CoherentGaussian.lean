import R366.BargmannActual
namespace R366
open Set Filter Complex MeasureTheory
open scoped Classical Topology ENNReal ComplexConjugate
noncomputable section
set_option maxHeartbeats 500000

def coherentGaussian (w:ℂ):SignalL2:=(momentKernel_memLp 0 w).toLp (momentKernel 0 w)
lemma coherentGaussian_ae (w:ℂ):coherentGaussian w=ᵐ[volume] momentKernel 0 w:=(momentKernel_memLp 0 w).coeFn_toLp

def coherentScale (w:ℂ):ℂ:=(1/2:ℂ)^(1/2:ℂ)*cexp (Real.pi*w^2/2)
lemma coherentScale_ne_zero (w:ℂ):coherentScale w≠0:=
  mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))) (Complex.exp_ne_zero _)

def normalizedCoherent (w:ℂ):SignalL2:=(coherentScale w)⁻¹ • coherentGaussian w

theorem coherentGaussian_transform (w z:ℂ):
    actualBargmann (coherentGaussian w) z=coherentScale w*cexp (Real.pi*w*z) := by
  have hI:gaussianMoment (coherentGaussian w) 0 z=∫ t:ℝ,cexp (-(2*Real.pi:ℂ)*(t:ℂ)^2+(2*Real.pi*(z+w))*t+0):=by
    unfold gaussianMoment
    apply integral_congr_ae
    filter_upwards [coherentGaussian_ae w] with t ht
    rw [ht]
    simp only [momentKernel,pow_zero,one_mul,add_zero,←Complex.exp_add]
    congr 1;ring
  rw [actualBargmann,hI,integral_cexp_quadratic (b:=-(2*Real.pi:ℂ)) (by norm_num [mul_re];positivity)]
  have h1:(Real.pi:ℂ)/(- -(2*Real.pi:ℂ))=(1/2:ℂ):=by field_simp [Real.pi_ne_zero];ring
  rw [h1]
  have hE:(-(Real.pi:ℂ)*z^2/2)+(0-(2*Real.pi*(z+w))^2/(4*(-(2*Real.pi:ℂ))))=
      Real.pi*w^2/2+Real.pi*w*z:=by field_simp [Real.pi_ne_zero];ring
  unfold coherentScale
  have H:=congrArg Complex.exp hE
  simp only [Complex.exp_add] at H ⊢
  linear_combination ((1/2:ℂ)^(1/2:ℂ))*H

theorem normalizedCoherent_transform (w z:ℂ):
    actualBargmann (normalizedCoherent w) z=cexp (Real.pi*w*z):=by
  rw [normalizedCoherent,bargmann_smul,coherentGaussian_transform,←mul_assoc,inv_mul_cancel₀ (coherentScale_ne_zero w),one_mul]

lemma coherentGaussian_inner (z:ℂ)(f:SignalL2):
    inner ℂ (coherentGaussian (conj z)) f=gaussianMoment f 0 z:=by
  rw [MeasureTheory.L2.inner_def,gaussianMoment]
  apply integral_congr_ae
  filter_upwards [coherentGaussian_ae (conj z)] with t ht
  rw[ht,RCLike.inner_apply]
  simp [momentKernel,←Complex.exp_conj,map_mul,map_pow,map_neg,Complex.conj_ofReal,map_ofNat,mul_comm]

theorem normalizedCoherent_dense : Dense ((Submodule.span ℂ (range normalizedCoherent)):Set SignalL2):=by
  let V:=Submodule.span ℂ (range normalizedCoherent)
  have hOrth:Vᗮ=⊥:=by
    apply le_antisymm ?_ bot_le
    intro f hf
    change f=0
    apply actualBargmann_zero_injective
    intro z
    have H:inner ℂ (normalizedCoherent (conj z)) f=0:=
      Submodule.inner_right_of_mem_orthogonal ((show normalizedCoherent (conj z)∈V from Submodule.subset_span (Set.mem_range_self _))) hf
    rw [normalizedCoherent,inner_smul_left,coherentGaussian_inner] at H
    have hC:conj ((coherentScale (conj z))⁻¹)≠0:=by simpa using inv_ne_zero (coherentScale_ne_zero (conj z))
    unfold actualBargmann
    rw[(mul_eq_zero.mp H).resolve_left hC,mul_zero]
  have hTop:V.topologicalClosure=⊤:=by rw [←Submodule.orthogonal_orthogonal_eq_closure,hOrth,Submodule.bot_orthogonal_eq_top]
  rw[dense_iff_closure_eq]
  change (V.topologicalClosure:Set SignalL2)=univ
  rw[hTop];rfl

/-- Multiplication by any entire exponential is realized on every signal
in the dense span of actual coherent Gaussian vectors. -/
theorem coherent_span_exponential {f:SignalL2}(hf:f∈Submodule.span ℂ (range normalizedCoherent))(L:ℂ):
    ∃g:SignalL2,∀z,actualBargmann g z=cexp (L*z)*actualBargmann f z:=by
  induction hf using Submodule.span_induction with
  | mem x hx=>
    obtain ⟨w,rfl⟩:=hx
    refine ⟨normalizedCoherent (w+L/Real.pi),fun z=>?_⟩
    rw [normalizedCoherent_transform,normalizedCoherent_transform,←Complex.exp_add]
    congr 1
    field_simp [Real.pi_ne_zero]
    ring
  | zero=>exact ⟨0,fun z=>by rw[bargmann_zero,mul_zero]⟩
  | add x y hx hy hX hY=>
    obtain ⟨g,hg⟩:=hX
    obtain ⟨g',hg'⟩:=hY
    refine ⟨g+g',fun z=>?_⟩
    rw[bargmann_add,hg,hg',bargmann_add,mul_add]
  | smul c x hx hX=>
    obtain ⟨g,hg⟩:=hX
    refine ⟨c•g,fun z=>?_⟩
    rw[bargmann_smul,hg,bargmann_smul]
    ring

end
end R366
