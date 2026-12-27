import PlanarFourier.OSTPacketPhysical
namespace PlanarFourier.OST
open MeasureTheory Set Complex
open scoped Classical SchwartzMap FourierTransform ENNReal RealInnerProductSpace
noncomputable section

lemma real_fourier_bilinear {f g:ℝ→ℂ}(hf:Integrable f)(hg:Integrable g):
    (∫ξ,𝓕 f ξ*g ξ)=∫x,f x*𝓕 g x:=by
  have he:(innerₗ ℝ).flip=innerₗ ℝ:=by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    exact real_inner_comm x y
  have h:=VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L:=innerₗ ℝ) Real.continuous_fourierChar continuous_inner hf hg
  simpa [Real.fourierIntegral,he,smul_eq_mul] using h

lemma real_fourier_conj_inverse (g:ℝ→ℂ)(x:ℝ):
    𝓕 (fun ξ=>star (g ξ)) x=star (𝓕⁻ g x):=by
  rw [Real.fourierIntegral_eq',Real.fourierIntegralInv_eq']
  change (∫ξ,Complex.exp (↑(-2*Real.pi*⟪ξ,x⟫)*Complex.I)•star (g ξ))=
    (starRingEnd ℂ) (∫ξ,Complex.exp (↑(2*Real.pi*⟪ξ,x⟫)*Complex.I)•g ξ)
  rw [←integral_conj]
  congr 1
  funext ξ
  simp [smul_eq_mul,←Complex.exp_conj,Complex.conj_I,map_ofNat]

lemma real_inverse_inner (s t:𝓢(ℝ,ℂ)):
    inner ℂ (((SchwartzMap.fourierTransformCLE ℂ).symm s).toLp 2 volume)
      (((SchwartzMap.fourierTransformCLE ℂ).symm t).toLp 2 volume)=
    inner ℂ (s.toLp 2 volume) (t.toLp 2 volume):=by
  let S:= (SchwartzMap.fourierTransformCLE ℂ).symm s
  let T:= (SchwartzMap.fourierTransformCLE ℂ).symm t
  rw [L2.inner_def,L2.inner_def]
  have h1:(fun x=>inner ℂ (S.toLp 2 volume x) (T.toLp 2 volume x))=ᵐ[volume] fun x=>T x*star (S x):=by
    filter_upwards [SchwartzMap.coeFn_toLp S 2 volume,SchwartzMap.coeFn_toLp T 2 volume] with x hx hy
    rw [hx,hy,RCLike.inner_apply] <;> rfl
  have h2:(fun x=>inner ℂ (s.toLp 2 volume x) (t.toLp 2 volume x))=ᵐ[volume] fun x=>t x*star (s x):=by
    filter_upwards [SchwartzMap.coeFn_toLp s 2 volume,SchwartzMap.coeFn_toLp t 2 volume] with x hx hy
    rw [hx,hy,RCLike.inner_apply] <;> rfl
  change (∫ x,inner ℂ (S.toLp 2 volume x) (T.toLp 2 volume x))=_
  rw [integral_congr_ae h1,integral_congr_ae h2]
  have hconj:Integrable (fun x=>star (s x)):=s.integrable.norm.mono' s.continuous.star.aestronglyMeasurable (by filter_upwards;simp)
  have H:=real_fourier_bilinear T.integrable hconj
  have hf:𝓕 (⇑T)=t:=by
    change ⇑(SchwartzMap.fourierTransformCLE ℂ T)=_
    rw [show SchwartzMap.fourierTransformCLE ℂ T=t from (SchwartzMap.fourierTransformCLE ℂ).apply_symm_apply t]
  rw [hf] at H
  simp_rw [real_fourier_conj_inverse] at H
  have hS:(⇑S:ℝ→ℂ)=𝓕⁻ (⇑s):=by rw [show S=(SchwartzMap.fourierTransformCLE ℂ).symm s from rfl,SchwartzMap.fourierTransformCLE_symm_apply]
  rw [←hS] at H
  exact H.symm
lemma real_inverse_orthogonal {s t:𝓢(ℝ,ℂ)} {A B:Set ℝ}
    (hd:Disjoint A B)(hs:∀x∉A,s x=0)(ht:∀x∉B,t x=0):
    inner ℂ (((SchwartzMap.fourierTransformCLE ℂ).symm s).toLp 2 volume)
      (((SchwartzMap.fourierTransformCLE ℂ).symm t).toLp 2 volume)=0:=by
  rw [real_inverse_inner,L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [SchwartzMap.coeFn_toLp s 2 volume,SchwartzMap.coeFn_toLp t 2 volume] with x hx hy
  rw [hx,hy]
  by_cases h:x∈A
  · rw [ht x (fun h'=>Set.disjoint_left.mp hd h h'),inner_zero_right];rfl
  · rw [hs x h,inner_zero_left];rfl
end
end PlanarFourier.OST
