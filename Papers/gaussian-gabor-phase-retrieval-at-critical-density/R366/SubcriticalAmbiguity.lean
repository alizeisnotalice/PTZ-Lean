import R366.SubcriticalActual
namespace R366
open Set Filter Complex MeasureTheory
open scoped Classical Topology ENNReal ComplexConjugate
noncomputable section
set_option maxHeartbeats 650000

def latticeExponentialParameter (p τ:ℂ):ℂ:=(Real.pi/τ.im:ℝ)/p

lemma latticeExponentialParameter_ne_zero {p τ:ℂ}(hp:p≠0)(hτ:0<τ.im):
    latticeExponentialParameter p τ≠0:=
    div_ne_zero (Complex.ofReal_ne_zero.mpr (div_ne_zero Real.pi_ne_zero hτ.ne')) hp

lemma latticeExponent_real {p τ:ℂ}(hp:p≠0)(hτ:0<τ.im)(k:Z2):
    (cexp (latticeExponentialParameter p τ*(p*latticePoint τ k))).im=0:=by
  have he:latticeExponentialParameter p τ*(p*latticePoint τ k)=
      ((Real.pi/τ.im:ℝ):ℂ)*latticePoint τ k:=by unfold latticeExponentialParameter;field_simp [hp,Complex.ofReal_ne_zero.mpr hτ.ne'] <;> ring
  rw [he,Complex.exp_im]
  have hi:(((Real.pi/τ.im:ℝ):ℂ)*latticePoint τ k).im=(k.2:ℝ)*Real.pi:=by
    unfold latticePoint
    simp [mul_im,add_im]
    field_simp [ne_of_gt hτ]
    ring
  rw [hi,Real.sin_int_mul_pi,mul_zero]

lemma norm_opposite_imaginary {w:ℂ}(hw:w.im=0)(ε:ℝ):
    ‖1-I*(ε:ℂ)*w‖=‖1+I*(ε:ℂ)*w‖:=by
  have he:conj w=w:=Complex.conj_eq_iff_im.mpr hw
  have H:conj (1-I*(ε:ℂ)*w)=1+I*(ε:ℂ)*w:=by simp [he] <;> ring
  rw [←H,Complex.norm_conj]

lemma coherent_pair_not_phase {f g:SignalL2}{L:ℂ}(hL:L≠0)(hf:f≠0)
    (hg:∀z,actualBargmann g z=cexp (L*z)*actualBargmann f z)
    {ε:ℝ}(hε:ε≠0):
    ¬PhaseEquiv (f+(I*(ε:ℂ))•g) (f+(-I*(ε:ℂ))•g):=by
  rintro ⟨ω,hω,heq⟩
  have hB:∀z,(1-I*(ε:ℂ)*cexp (L*z))*actualBargmann f z=
      ω*(1+I*(ε:ℂ)*cexp (L*z))*actualBargmann f z:=by
    intro z
    have H:=congrArg (fun x=>actualBargmann x z) heq
    simp only [bargmann_add,bargmann_smul,hg] at H
    linear_combination H
  have hfB:∃z,actualBargmann f z≠0:=by
    by_contra! h
    exact hf (actualBargmann_zero_injective f h)
  obtain ⟨z,hz⟩:=hfB
  have hNear:∀ᶠ w in 𝓝 z,actualBargmann f w≠0:=(actualBargmann_entire f).continuous.continuousAt.eventually_ne hz
  have he: (fun z:ℂ=>1-I*(ε:ℂ)*cexp (L*z)) =ᶠ[𝓝 z]
      fun z=>ω*(1+I*(ε:ℂ)*cexp (L*z)):=by
    filter_upwards [hNear] with w hw
    exact mul_right_cancel₀ hw (hB w)
  have hF:Differentiable ℂ (fun z:ℂ=>1-I*(ε:ℂ)*cexp (L*z)):=by fun_prop
  have hG:Differentiable ℂ (fun z:ℂ=>ω*(1+I*(ε:ℂ)*cexp (L*z))):=by fun_prop
  have hEq:∀w:ℂ,1-I*(ε:ℂ)*cexp (L*w)=ω*(1+I*(ε:ℂ)*cexp (L*w)):=
    congrFun (AnalyticOnNhd.eq_of_eventuallyEq (fun w _=>hF.analyticAt w) (fun w _=>hG.analyticAt w) he)
  have H0:=hEq 0
  rw[mul_zero,Complex.exp_zero,mul_one] at H0
  have H1:=hEq (1/L)
  rw[show L*(1/L)=1 by field_simp] at H1
  have hE:cexp (1:ℂ)≠1:=by
    rw [←Complex.ofReal_one,←Complex.ofReal_exp]
    exact Complex.ofReal_injective.ne (by linarith [Real.exp_lt_exp.mpr (show (0:ℝ)<1 by norm_num),Real.exp_zero])
  have hFactor:(1+ω)*(I*(ε:ℂ))*(cexp 1-1)=0:=by linear_combination H0-H1
  have hI:I*(ε:ℂ)≠0:=mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr hε)
  have hW:1+ω=0:=
    (mul_eq_zero.mp ((mul_eq_zero.mp hFactor).resolve_right (sub_ne_zero.mpr hE))).resolve_right hI
  have hw:ω= -1:=by linear_combination hW
  rw[hw] at H0
  have Hbad:(2:ℂ)=0:=by linear_combination H0
  norm_num at Hbad

/-- Each nonzero coherent-span signal admits arbitrarily small actual
ambiguous perturbations, on every full-rank planar lattice. -/
theorem coherent_span_ambiguous_perturbation {p τ:ℂ}(hp:p≠0)(hτ:0<τ.im)
    {f:SignalL2}(hf:f≠0)(hSpan:f∈Submodule.span ℂ (range normalizedCoherent)):
    ∃g:SignalL2,∀ε:ℝ,ε≠0→(f+(I*(ε:ℂ))•g)∉uniquenessSet (complexLatticeSamples p τ):=by
  let L:=latticeExponentialParameter p τ
  obtain ⟨g,hg⟩:=coherent_span_exponential hSpan L
  refine ⟨g,fun ε hε H=>?_⟩
  let fplus:=f+(I*(ε:ℂ))•g
  let fminus:=f+(-I*(ε:ℂ))•g
  have hMag:∀k,‖complexLatticeSamples p τ fminus k‖=‖complexLatticeSamples p τ fplus k‖:=by
    intro k
    rw[latticeSample_magnitude,latticeSample_magnitude]
    unfold weightedValue latticeEntire
    let z:=p*latticePoint τ k
    change ‖actualBargmann fminus z‖*_=‖actualBargmann fplus z‖*_
    have h1:actualBargmann fminus z=(1-I*(ε:ℂ)*cexp (L*z))*actualBargmann f z:=by
      unfold fminus
      rw[bargmann_add,bargmann_smul,hg]
      ring
    have h2:actualBargmann fplus z=(1+I*(ε:ℂ)*cexp (L*z))*actualBargmann f z:=by
      unfold fplus
      rw[bargmann_add,bargmann_smul,hg]
      ring
    rw[h1,h2,norm_mul,norm_mul,norm_opposite_imaginary (latticeExponent_real hp hτ k) ε]
  exact coherent_pair_not_phase (latticeExponentialParameter_ne_zero hp hτ) hf hg hε (H fminus hMag)

theorem complexLattice_ambiguous_dense {p τ:ℂ}(hp:p≠0)(hτ:0<τ.im):
    Dense (uniquenessSet (complexLatticeSamples p τ))ᶜ:=by
  let V:=Submodule.span ℂ (range normalizedCoherent)
  let K:=closure (uniquenessSet (complexLatticeSamples p τ))ᶜ
  have hNonzero:∀f∈V,f≠0→f∈K:=by
    intro f hf hf0
    obtain ⟨g,hg⟩:=coherent_span_ambiguous_perturbation hp hτ hf0 hf
    let fn(n:ℕ):SignalL2:=f+(I*((1/(n+1:ℝ):ℝ):ℂ))•g
    have hE:∀n, fn n∈(uniquenessSet (complexLatticeSamples p τ))ᶜ:=by
      intro n
      exact hg (1/(n+1:ℝ)) (one_div_ne_zero (by positivity))
    have hLim:Tendsto fn atTop (𝓝 f):=by
      have H:Tendsto (fun n:ℕ=>((1/(n+1:ℝ):ℝ):ℂ)) atTop (𝓝 0):=by
        exact Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
      have H':Tendsto (fun n:ℕ=>I*((1/(n+1:ℝ):ℝ):ℂ)) atTop (𝓝 0):=by simpa using H.const_mul I
      simpa [fn] using (H'.smul_const g).const_add f
    exact mem_closure_of_tendsto hLim (Eventually.of_forall hE)
  have h0:(0:SignalL2)∈K:=by
    let f:=normalizedCoherent 0
    have hf:f∈V:=Submodule.subset_span ⟨0,rfl⟩
    have hf0:f≠0:=by
      intro h
      have H:=normalizedCoherent_transform 0 0
      change actualBargmann f 0=_ at H
      rw[h,bargmann_zero,mul_zero,Complex.exp_zero] at H
      exact zero_ne_one H
    let fn(n:ℕ):SignalL2:=((1/(n+1:ℝ):ℝ):ℂ)•f
    have hV:∀n,fn n∈V:=fun n=>Submodule.smul_mem V _ hf
    have hn:∀n,fn n≠0:=by
      intro n
      exact smul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) hf0
    have hLim:Tendsto fn atTop (𝓝 0):=by
      have H:Tendsto (fun n:ℕ=>((1/(n+1:ℝ):ℝ):ℂ)) atTop (𝓝 0):=by
        exact Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [fn] using H.smul_const f
    exact isClosed_closure.mem_of_tendsto hLim (Eventually.of_forall (fun n=>hNonzero (fn n) (hV n) (hn n)))
  have hSub:(V:Set SignalL2)⊆K:=fun f hf=> by
    by_cases h:f=0
    · rwa [h]
    · exact hNonzero f hf h
  rw [dense_iff_closure_eq]
  exact eq_univ_of_univ_subset (by
    have hh:=closure_minimal hSub isClosed_closure
    rw [normalizedCoherent_dense.closure_eq] at hh
    exact hh)

theorem complexLattice_subcritical_full {p τ:ℂ}(hp:p≠0)(hτ:0<τ.im)(hA:latticeGaussGrowth p<latticeWeight τ):
    Dense (uniquenessSet (complexLatticeSamples p τ)) ∧ IsGδ (uniquenessSet (complexLatticeSamples p τ)) ∧
       Dense (uniquenessSet (complexLatticeSamples p τ))ᶜ ∧ IsMeagre (uniquenessSet (complexLatticeSamples p τ))ᶜ :=by
  obtain ⟨hd,hG⟩:=complexLattice_unique_dense_Gdelta hp hτ hA
  refine ⟨hd,hG,complexLattice_ambiguous_dense hp hτ,?_⟩
  change (uniquenessSet (complexLatticeSamples p τ))ᶜᶜ∈residual SignalL2
  rw [compl_compl]
  exact residual_of_dense_Gδ hG hd

end
end R366
