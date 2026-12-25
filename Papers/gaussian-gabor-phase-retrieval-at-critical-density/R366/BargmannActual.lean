import R366.GaussianMoment
namespace R366
open Set Filter Complex MeasureTheory
open scoped Classical Topology ENNReal ComplexConjugate
noncomputable section
set_option maxHeartbeats 650000

lemma one_gamma_positive:0<(1:ℂ).re:=by simp

/-- Unnormalized actual Bargmann transform. The Gaussian scalar
normalization is immaterial for phase retrieval and is restored in the
final paper statement. -/
def actualBargmann (f:SignalL2)(z:ℂ):ℂ:=
    cexp (-Real.pi*z^2/2)*gaussianMoment f 0 z

lemma actualBargmann_entire (f:SignalL2):Differentiable ℂ (actualBargmann f):=by
  unfold actualBargmann
  exact (by fun_prop : Differentiable ℂ (fun z:ℂ=>cexp (-Real.pi*z^2/2))).mul (gaussianMoment_entire f 0)

/-- The true Bargmann sample identity, including every real time and
frequency center of the actual Gaussian atom. -/
theorem bargmann_sample_factor (f:SignalL2)(z:ℂ):
    actualBargmann f z=
    cexp (-Real.pi*z^2/2+Real.pi*(z.re:ℂ)^2)*
      inner ℂ (realGaborAtom 1 one_gamma_positive z.re (-z.im)) f:=by
  have H:inner ℂ (realGaborAtom 1 one_gamma_positive z.re (-z.im)) f=
    cexp (-Real.pi*(z.re:ℂ)^2)*gaussianMoment f 0 z:=by
    rw [MeasureTheory.L2.inner_def,gaussianMoment,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [realGaborAtom_ae 1 one_gamma_positive z.re (-z.im)] with t ht
    rw [ht,RCLike.inner_apply]
    unfold realGaborFunction momentKernel
    simp only [pow_zero,one_mul,mul_one,←Complex.exp_conj,map_mul,map_pow,map_sub,map_neg,map_one,
      Complex.conj_ofReal,Complex.conj_I,map_ofNat,Complex.ofReal_neg]
    have he:conj (2*Real.pi*I*((-z.im:ℝ):ℂ)*t)+
        conj (-Real.pi*(1:ℂ)*((t:ℂ)-z.re)^2)=
        -Real.pi*(z.re:ℂ)^2+(-Real.pi*(t:ℂ)^2+2*Real.pi*(t:ℂ)*z):=by
      simp only [map_mul,map_pow,map_sub,map_neg,map_one,Complex.conj_ofReal,Complex.conj_I,map_ofNat,Complex.ofReal_neg]
      rw [←Complex.re_add_im z]
      simp only [add_re,add_im,mul_re,mul_im,ofReal_re,ofReal_im,I_re,I_im,zero_mul,zero_add,mul_zero,add_zero,mul_one]
      ring
    have E:=congrArg (fun a:ℂ=>a*f t) (congrArg Complex.exp he)
    simp only [Complex.exp_add,map_mul,map_pow,map_sub,map_neg,map_one,Complex.conj_ofReal,Complex.conj_I,map_ofNat,Complex.ofReal_neg,one_mul,mul_one,mul_neg,neg_mul,neg_neg] at E ⊢
    convert E using 1 <;> ring
  rw [H,←mul_assoc,←Complex.exp_add,show (-Real.pi*z^2/2+Real.pi*(z.re:ℂ)^2)+(-Real.pi*(z.re:ℂ)^2)= -Real.pi*z^2/2 by ring]
  rfl

lemma bargmann_sample_magnitude (f:SignalL2)(z:ℂ):
    ‖actualBargmann f z‖*Real.exp (-Real.pi/2*‖z‖^2)=
      ‖inner ℂ (realGaborAtom 1 one_gamma_positive z.re (-z.im)) f‖:=by
  rw [bargmann_sample_factor,norm_mul,Complex.norm_exp,mul_comm (Real.exp _),mul_assoc,←Real.exp_add]
  have he:(-Real.pi*z^2/2+Real.pi*(z.re:ℂ)^2).re+-Real.pi/2*‖z‖^2=0:=by
    rw [Complex.sq_norm]
    norm_num [pow_two,mul_re,mul_im,div_re,Complex.normSq_apply]
    ring
  rw [he,Real.exp_zero,mul_one]

lemma bargmann_add (f g:SignalL2)(z:ℂ):actualBargmann (f+g) z=actualBargmann f z+actualBargmann g z:=by
  simp only [bargmann_sample_factor,inner_add_right,mul_add]
lemma bargmann_smul (ω:ℂ)(f:SignalL2)(z:ℂ):actualBargmann (ω•f) z=ω*actualBargmann f z:=by
  simp only [bargmann_sample_factor,inner_smul_right]
  ring
lemma bargmann_zero (z:ℂ):actualBargmann 0 z=0:=by simp [bargmann_sample_factor]
lemma bargmann_sub (f g:SignalL2)(z:ℂ):actualBargmann (f-g) z=actualBargmann f z-actualBargmann g z:=by
  simp only [bargmann_sample_factor,inner_sub_right,mul_sub]

lemma actualBargmann_zero_injective (f:SignalL2)(h:∀z,actualBargmann f z=0):f=0:=by
  obtain ⟨hc,hn,h0,hnz,hD⟩:=critical_integer_chirped_gaussian (C:=1) (γ:=1) one_ne_zero one_gamma_positive
  have hS:∀ k,‖actualGaborSample 1 one_gamma_positive f k‖=‖actualGaborSample 1 one_gamma_positive 0 k‖:=by
    intro k
    unfold actualGaborSample
    rw[inner_zero_right,norm_zero,←real_int_atom]
    let z:ℂ:=(-k.2:ℤ)-I*(k.1:ℤ)
    have Hz:=bargmann_sample_magnitude f z
    rw [h z,norm_zero,zero_mul] at Hz
    simpa [z,sub_re,sub_im,mul_re,mul_im] using Hz.symm
  obtain ⟨ω,hω,H⟩:=h0 f hS
  simpa using H

theorem actualBargmann_injective:Function.Injective actualBargmann:=by
  intro f g h
  apply sub_eq_zero.mp
  apply actualBargmann_zero_injective
  intro z
  rw[bargmann_sub,congrFun h,sub_self]

lemma gaussian_atom_norm_all (C:ℂ){γ:ℂ}(hg:0<γ.re)(m n:ℝ):
    ‖realGaborAtom C hg m n‖=‖realGaborAtom C hg 0 0‖:=by
  unfold realGaborAtom
  rw [Lp.norm_toLp,Lp.norm_toLp]
  have hE:eLpNorm (realGaborFunction C γ m n) 2 volume =
        eLpNorm (fun t=>realGaborFunction C γ 0 0 (t-m)) 2 volume :=by
    apply eLpNorm_congr_norm_ae
    exact Eventually.of_forall (fun t=>by rw[realGaborFunction_norm,realGaborFunction_norm,sub_zero])
  rw [hE]
  exact congrArg ENNReal.toReal (by
    rw [show (fun t:ℝ=>realGaborFunction C γ 0 0 (t-m))=realGaborFunction C γ 0 0 ∘ (fun t:ℝ=>t+ -m) from rfl]
    exact eLpNorm_comp_measurePreserving (realGaborFunction_continuous C γ 0 0).aestronglyMeasurable (measurePreserving_add_right volume (-m)))

lemma bargmann_growth_bound (f:SignalL2)(z:ℂ):
    ‖actualBargmann f z‖≤(‖realGaborAtom 1 one_gamma_positive 0 0‖*‖f‖)*Real.exp (Real.pi/2*‖z‖^2):=by
  have H:=bargmann_sample_magnitude f z
  have H1:=norm_inner_le_norm (𝕜:=ℂ) (realGaborAtom 1 one_gamma_positive z.re (-z.im)) f
  rw [gaussian_atom_norm_all] at H1
  rw [←H] at H1
  have HH:=mul_le_mul_of_nonneg_right H1 (Real.exp_pos (Real.pi/2*‖z‖^2)).le
  rw [mul_assoc,←Real.exp_add,show -Real.pi/2*‖z‖^2+Real.pi/2*‖z‖^2=0 by ring,Real.exp_zero,mul_one] at HH
  exact HH

end
end R366
