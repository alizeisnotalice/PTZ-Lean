import R366.RealGaussianAtom
import R366.StrictDensity
import R366.UnitMultiplier
namespace R366
open Set Filter Complex MeasureTheory
open scoped BigOperators Classical Topology ENNReal ComplexConjugate
noncomputable section
set_option maxHeartbeats 1500000

lemma realGabor_modulation_norm (C:ℂ){γ:ℂ}(hg:0<γ.re)(n:ℝ):
    ‖realGaborAtom C hg 0 n‖=‖realGaborAtom C hg 0 0‖ := by
  let w(t:ℝ):ℂ:=cexp (2*Real.pi*I*n*t)
  have hw:Measurable w:=by dsimp[w];fun_prop
  have hw1:∀t,‖w t‖=1:=by intro t;dsimp[w];rw[Complex.norm_exp];simp[mul_re,mul_im]
  have he:realGaborAtom C hg 0 n=unitMulIso hw hw1 (realGaborAtom C hg 0 0):=by
    apply Lp.ext
    filter_upwards [realGaborAtom_ae C hg 0 n,realGaborAtom_ae C hg 0 0,unitMulIso_ae hw hw1 (realGaborAtom C hg 0 0)] with t h1 h2 h3
    rw [h1,h3,h2]
    simp [w,realGaborFunction,mul_assoc]
  rw [he,LinearIsometryEquiv.norm_map]

lemma gamma_alpha_positive {α γ:ℂ}(h:γ.re<α.re):0<(α-conj γ).re:=by simp;linarith

/-- Exact cross-Gaussian scalar product for the constructive sparse
lattice null signal. The exponent is evaluated by the actual Gaussian integral. -/
theorem gaussian_cross_integral (C:ℂ){γ:ℂ}(hg:0<γ.re){α:ℂ}(hα:γ.re<α.re)
    (x y ν:ℝ):
    inner ℂ (realGaborAtom C hg x y)
      (realGaborAtom 1 (gamma_alpha_positive hα) 0 ν)=
    conj C*((1/(α:ℂ))^(1/2:ℂ))*cexp (-Real.pi*conj γ*(x:ℂ)^2+
      Real.pi/α*(conj γ*x+I*((ν:ℂ)-y))^2) := by
  have hα0:0<α.re:=hg.trans hα
  have ha:α≠0:=by intro h;rw [h,zero_re] at hα0;linarith
  let b:ℂ:= -Real.pi*α
  let c:ℂ:=2*Real.pi*(conj γ*x+I*((ν:ℂ)-y))
  let d:ℂ:= -Real.pi*conj γ*(x:ℂ)^2
  have hb:b.re<0:=by simp[b,mul_re];positivity
  rw [MeasureTheory.L2.inner_def]
  have he:(∫ t:ℝ, inner ℂ (realGaborAtom C hg x y t) (realGaborAtom 1 (gamma_alpha_positive hα) 0 ν t))=
      conj C*(∫ t:ℝ,cexp (b*(t:ℂ)^2+c*t+d)):=by
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [realGaborAtom_ae C hg x y,realGaborAtom_ae 1 (gamma_alpha_positive hα) 0 ν] with t h1 h2
    rw [h1,h2,RCLike.inner_apply]
    unfold realGaborFunction
    simp only [←Complex.exp_conj,map_mul,map_sub,map_pow,Complex.conj_I,Complex.conj_ofReal,map_neg,map_one,mul_one,Complex.ofReal_zero,sub_zero]
    have hE:conj C*cexp (b*(t:ℂ)^2+c*t+d)=
      conj C*(cexp (-(2*Real.pi*I*y*t))*cexp (-Real.pi*conj γ*((t:ℂ)-x)^2)*
        cexp (2*Real.pi*I*ν*t)*cexp (-Real.pi*(α-conj γ)*(t:ℂ)^2)):=by
      rw [←Complex.exp_add,←Complex.exp_add,←Complex.exp_add]
      congr 2
      dsimp[b,c,d]
      ring
    rw [hE]
    norm_num only [map_ofNat]
    ring
  rw [he,integral_cexp_quadratic hb c d]
  have hb0:b≠0:=by intro h;rw[h,zero_re] at hb;linarith
  have he1:(Real.pi:ℂ)/(-b)=1/(α:ℂ):=by
    dsimp[b];field_simp [Real.pi_ne_zero,ha] <;> ring
  have he2:d-c^2/(4*b)= -Real.pi*conj γ*(x:ℂ)^2+
      Real.pi/α*(conj γ*x+I*((ν:ℂ)-y))^2:=by
    dsimp[b,c,d];field_simp [Real.pi_ne_zero,ha] <;> ring
  rw [he1,he2]
  ring

def nullTau (γ:ℂ):ℂ:=I/(conj γ)
lemma nullTau_positive {γ:ℂ}(hg:0<γ.re):0<(nullTau γ).im:=by
  unfold nullTau
  rw [div_eq_mul_inv]
  simp [mul_im,Complex.inv_re,Complex.normSq_pos.mpr (show conj γ≠0 by intro H;have hr:=congrArg Complex.re H;simp at hr;linarith)]
  exact div_pos hg (Complex.normSq_pos.mpr (by intro H;have hr:=congrArg Complex.re H;simp at hr;linarith))

def nullAlpha (γ:ℂ)(L:ℝ):ℂ := (L:ℂ)*conj γ
lemma nullAlpha_re (γ:ℂ)(L:ℝ):(nullAlpha γ L).re=L*γ.re:=by simp [nullAlpha,mul_re]
lemma nullAlpha_gt {γ:ℂ}(hg:0<γ.re){L:ℝ}(hL:1<L):γ.re<(nullAlpha γ L).re:=by rw[nullAlpha_re];nlinarith [mul_pos hg (sub_pos.mpr hL)]

def nullCoeff (γ:ℂ)(L s:ℝ)(k:ℤ):ℂ :=
  thetaTerm ((1-(L:ℂ)/(s:ℂ)^2)*nullTau γ) ((1+nullTau γ)/2) k

lemma nullCoeff_summable {γ:ℂ}(hg:0<γ.re){L s:ℝ}(hs:0<s)(hL:L<s^2):
    Summable (nullCoeff γ L s) := by
  unfold nullCoeff
  apply theta_summable
  have he:1-(L:ℂ)/(s:ℂ)^2=((1-L/s^2:ℝ):ℂ):=by push_cast;rfl
  rw [he,Complex.mul_im]
  simp only [ofReal_re,ofReal_im,zero_mul,add_zero,mul_zero,zero_add]
  exact mul_pos (sub_pos.mpr ((div_lt_iff₀ (sq_pos_of_pos hs)).mpr (by simpa using hL))) (nullTau_positive hg)

def nullGaussianSignal {γ:ℂ}(hg:0<γ.re){L:ℝ}(hL:1<L)(s:ℝ):SignalL2 :=
  ∑' k:ℤ,(nullCoeff γ L s k) • realGaborAtom 1 (gamma_alpha_positive (nullAlpha_gt hg hL)) 0 (L/s*(k:ℝ))

lemma nullGaussianSignal_summable {γ:ℂ}(hg:0<γ.re){L:ℝ}(hL:1<L){s:ℝ}(hs:0<s)(hLs:L<s^2):
    Summable (fun k:ℤ=>nullCoeff γ L s k • realGaborAtom 1 (gamma_alpha_positive (nullAlpha_gt hg hL)) 0 (L/s*(k:ℝ))) := by
  apply Summable.of_norm
  apply ((nullCoeff_summable hg hs hLs).norm.mul_right (‖realGaborAtom 1 (gamma_alpha_positive (nullAlpha_gt hg hL)) 0 0‖)).congr
  intro k
  rw [norm_smul]
  exact congrArg (fun x:ℝ => ‖nullCoeff γ L s k‖*x) (realGabor_modulation_norm 1 (gamma_alpha_positive (nullAlpha_gt hg hL)) (L/s*(k:ℝ))).symm

/-- True sparse-square samples of the explicit L² signal are a Gaussian
factor times the shifted classical theta function. -/
theorem nullGaussianSignal_samples (C:ℂ){γ:ℂ}(hg:0<γ.re){L s:ℝ}
    (hs:0<s)(hL:1<L)(hLs:L<s^2)(x y:ℝ):
    inner ℂ (realGaborAtom C hg x y) (nullGaussianSignal hg hL s)=
    conj C*((1/nullAlpha γ L)^(1/2:ℂ))*
    cexp (-Real.pi*conj γ*(x:ℂ)^2+Real.pi/nullAlpha γ L*(conj γ*x-I*y)^2)*
    theta (nullTau γ) ((1+nullTau γ)/2+(x:ℂ)/s-(y:ℂ)/s*nullTau γ) := by
  let a:=realGaborAtom C hg x y
  have hS:=nullGaussianSignal_summable hg hL hs hLs
  change innerSL ℂ a (∑' k:ℤ,nullCoeff γ L s k • realGaborAtom 1 (gamma_alpha_positive (nullAlpha_gt hg hL)) 0 (L/s*(k:ℝ)))=_
  rw [(innerSL ℂ a).map_tsum hS]
  simp_rw [map_smul,smul_eq_mul,innerSL_apply,a,gaussian_cross_integral C hg (nullAlpha_gt hg hL)]
  unfold theta
  rw [←tsum_mul_left]
  apply tsum_congr
  intro k
  unfold nullCoeff thetaTerm
  have hE:Real.pi*I*((1-(L:ℂ)/(s:ℂ)^2)*nullTau γ)*(k:ℂ)^2+
      2*Real.pi*I*k*((1+nullTau γ)/2) +
      (-Real.pi*conj γ*(x:ℂ)^2+Real.pi/nullAlpha γ L*(conj γ*x+I*(((L/s*(k:ℝ):ℝ):ℂ)-y))^2)=
      (-Real.pi*conj γ*(x:ℂ)^2+Real.pi/nullAlpha γ L*(conj γ*x-I*y)^2)+
      (Real.pi*I*(nullTau γ)*(k:ℂ)^2+2*Real.pi*I*k*((1+nullTau γ)/2+(x:ℂ)/s-(y:ℂ)/s*nullTau γ)) := by
    have hLc:(L:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (ne_of_gt (by linarith : 0<L))
    have hgc:conj γ≠0:=by intro H;have hr:=congrArg Complex.re H;simp at hr;linarith
    have hsc:(s:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hs.ne'
    dsimp[nullTau,nullAlpha]
    push_cast
    field_simp [hLc,hgc,hsc]
    ring_nf
    simp only [Complex.I_sq]
    field_simp [hLc,hgc,hsc]
    ring
  convert congrArg (fun z:ℂ=>conj C*((1/nullAlpha γ L)^(1/2:ℂ))*cexp z) hE using 1 <;> simp only [Complex.exp_add] <;> ring

theorem actual_supercritical_square_null {C γ:ℂ}(hC:C≠0)(hg:0<γ.re){s:ℝ}(hs:1<s):
    ∃ u:SignalL2,u≠0 ∧ ∀ m n:ℤ,
      inner ℂ (realGaborAtom C hg (s*m) (s*n)) u=0:=by
  let L:ℝ:=(1+s^2)/2
  have hs0:0<s:=by linarith
  have hSq:1<s^2:=by nlinarith
  have hL:1<L:=by dsimp[L];linarith
  have hLs:L<s^2:=by dsimp[L];linarith
  let u:=nullGaussianSignal hg hL s
  refine ⟨u,?_,?_⟩
  · intro hu
    have H:=nullGaussianSignal_samples C hg hs0 hL hLs (-s/2) (s/2)
    change inner ℂ (realGaborAtom C hg (-s/2) (s/2)) u=_ at H
    rw [hu,inner_zero_right] at H
    have hArg:(1+nullTau γ)/2+(((-s/2:ℝ):ℂ))/s-(((s/2:ℝ):ℂ))/s*(nullTau γ)=0:=by
      push_cast;field_simp [ne_of_gt hs0];ring
    rw [hArg] at H
    have ht:theta (nullTau γ) 0≠0:=by
      intro h
      obtain ⟨m,n,hn⟩:=(theta_zero_iff (nullTau_positive hg)).mp h
      have HH:=congrArg Complex.im hn
      simp [add_im,div_im,mul_im,mul_re] at HH
      have E:((n:ℝ)+1/2)*(nullTau γ).im=0:=by nlinarith
      have hN:(n:ℝ)=-1/2:=by
        rcases mul_eq_zero.mp E with h|h
        · linarith
        · linarith [nullTau_positive hg]
      exact (by omega : ¬ (2*n= -1)) (by exact_mod_cast (show (2:ℝ)*(n:ℝ)= -1 by linarith))
    have hAlpha: nullAlpha γ L≠0:=by intro H;have hr:=congrArg Complex.re H;rw[zero_re,nullAlpha_re] at hr;nlinarith [mul_pos hg (show 0<L by linarith)]
    have hconst:conj C*((1/nullAlpha γ L)^(1/2:ℂ))≠0:=by
      apply mul_ne_zero (by simpa using hC)
      exact Complex.cpow_ne_zero_iff.mpr (Or.inl (one_div_ne_zero hAlpha))
    exact (mul_ne_zero (mul_ne_zero hconst (Complex.exp_ne_zero _)) ht) H.symm
  · intro m n
    change inner ℂ (realGaborAtom C hg (s*m) (s*n)) (nullGaussianSignal hg hL s)=0
    rw [nullGaussianSignal_samples C hg hs0 hL hLs]
    have hZ:theta (nullTau γ) ((1+nullTau γ)/2+((s*(m:ℝ):ℝ):ℂ)/s-
        ((s*(n:ℝ):ℝ):ℂ)/s*(nullTau γ))=0:=by
      apply (theta_zero_iff (nullTau_positive hg)).mpr
      refine ⟨m,-n,?_⟩
      push_cast
      field_simp [ne_of_gt hs0] <;> ring
    rw [hZ,mul_zero]

end
end R366
