import R366.ThetaZeros
namespace R366
open Set Filter Complex Metric
open scoped Classical Topology BigOperators ComplexConjugate
noncomputable section
set_option maxHeartbeats 500000

def latticeWeight (τ:ℂ):ℝ:=Real.pi/(2*τ.im)
def latticeSigma (τ w:ℂ):ℂ:=
  Complex.exp ((latticeWeight τ:ℂ)*w^2+Real.pi*I*w)*theta τ (w+(1+τ)/2)
def sigmaGauge (τ w:ℂ):ℝ:=
  ‖latticeSigma τ w‖*Real.exp (-latticeWeight τ*‖w‖^2)

lemma latticeSigma_entire {τ:ℂ}(hτ:0<τ.im):Differentiable ℂ (latticeSigma τ):=by
  unfold latticeSigma
  exact (by fun_prop : Differentiable ℂ (fun w:ℂ=>cexp ((latticeWeight τ:ℂ)*w^2+Real.pi*I*w))).mul
    ((theta_entire τ hτ).comp (by fun_prop))

lemma latticeSigma_zero_iff {τ w:ℂ}(hτ:0<τ.im):
    latticeSigma τ w=0 ↔ ∃m n:ℤ,w=(m:ℂ)+(n:ℂ)*τ:=by
  unfold latticeSigma
  rw [mul_eq_zero,or_iff_right (Complex.exp_ne_zero _),theta_zero_iff hτ]
  constructor
  · rintro ⟨m,n,h⟩;exact ⟨m,n,by linear_combination h⟩
  · rintro ⟨m,n,rfl⟩;exact ⟨m,n,by ring⟩

lemma latticeSigma_simple {τ w:ℂ}(hτ:0<τ.im)(hw:latticeSigma τ w=0):
    deriv (latticeSigma τ) w≠0 := by
  let E(z:ℂ):ℂ:=cexp ((latticeWeight τ:ℂ)*z^2+Real.pi*I*z)
  let F(z:ℂ):ℂ:=theta τ (z+(1+τ)/2)
  have hF:F w=0:=(mul_eq_zero.mp hw).resolve_left (Complex.exp_ne_zero _)
  have hE:Differentiable ℂ E:=by dsimp[E];fun_prop
  have hFd:HasDerivAt F (deriv (theta τ) (w+(1+τ)/2)) w:=by
    simpa [F] using ((theta_entire τ hτ (w+(1+τ)/2)).hasDerivAt.comp w ((hasDerivAt_id w).add_const ((1+τ)/2)))
  have HD:=((hE w).hasDerivAt.mul hFd).deriv
  change deriv (latticeSigma τ) w=_ at HD
  rw [HD,hF,mul_zero,zero_add]
  exact mul_ne_zero (Complex.exp_ne_zero _) (theta_simple_zero hτ hF)

lemma sigmaGauge_continuous {τ:ℂ}(hτ:0<τ.im):Continuous (sigmaGauge τ):=by
  unfold sigmaGauge
  exact (latticeSigma_entire hτ).continuous.norm.mul (by fun_prop)

lemma sigmaGauge_formula (τ w:ℂ):
    sigmaGauge τ w=‖theta τ (w+(1+τ)/2)‖*
      Real.exp (-2*latticeWeight τ*w.im^2-Real.pi*w.im) := by
  rw [sigmaGauge,latticeSigma,norm_mul,Complex.norm_exp,mul_comm (Real.exp _),mul_assoc,←Real.exp_add]
  congr 2
  rw [Complex.sq_norm]
  simp [pow_two,mul_re,mul_im,Complex.normSq_apply]
  ring

lemma sigmaGauge_add_one (τ w:ℂ):
    sigmaGauge τ (w+1)=sigmaGauge τ w:=by
  rw [sigmaGauge_formula,sigmaGauge_formula,show w+1+(1+τ)/2=w+(1+τ)/2+1 by ring,theta_add_one]
  simp

lemma sigmaGauge_add_tau {τ:ℂ}(hτ:0<τ.im)(w:ℂ):
    sigmaGauge τ (w+τ)=sigmaGauge τ w:=by
  rw [sigmaGauge_formula,sigmaGauge_formula,show w+τ+(1+τ)/2=w+(1+τ)/2+τ by ring,theta_add_tau,norm_mul,Complex.norm_exp]
  rw [mul_comm (Real.exp _),mul_assoc,←Real.exp_add]
  congr 2
  simp [add_im,mul_re,mul_im,div_im,latticeWeight]
  field_simp [ne_of_gt hτ]
  ring

lemma real_int_period {f:ℂ→ℝ}{a:ℂ}(h:∀z,f (z+a)=f z)(z:ℂ)(n:ℤ):
    f (z+(n:ℂ)*a)=f z:=by
  induction n using Int.induction_on with
  | hz=>simp
  | hp n ih =>
    push_cast at ih ⊢
    rw [show z+((n:ℂ)+1)*a=z+(n:ℂ)*a+a by ring,h,ih]
  | hn n ih =>
    push_cast at ih ⊢
    have H:=h (z+(-(n:ℂ)-1)*a)
    rw [show z+(-(n:ℂ)-1)*a+a=z+ -(n:ℂ)*a by ring,ih] at H
    exact H.symm

lemma sigmaGauge_period {τ:ℂ}(hτ:0<τ.im)(w:ℂ)(m n:ℤ):
    sigmaGauge τ (w+(m:ℂ)+(n:ℂ)*τ)=sigmaGauge τ w:=by
  rw [real_int_period (sigmaGauge_add_tau hτ),←mul_one (m:ℂ),real_int_period (sigmaGauge_add_one τ)]

def latticeCell (τ:ℂ):Set ℂ:=(fun p:ℝ×ℝ => (p.1:ℂ)+p.2*τ) ''
  (Icc (-1/2:ℝ) (1/2) ×ˢ Icc (-1/2:ℝ) (1/2))
lemma latticeCell_compact (τ:ℂ):IsCompact (latticeCell τ):=
  (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
lemma latticeCell_zero_unique {τ z:ℂ}(hτ:0<τ.im)(hz:z∈latticeCell τ)(hZ:latticeSigma τ z=0):z=0:=by
  obtain ⟨p,hp,rfl⟩:=hz
  obtain ⟨m,n,H⟩:=(latticeSigma_zero_iff hτ).mp hZ
  have hi:=congrArg Complex.im H
  simp [add_im,mul_im] at hi
  have hn:p.2=(n:ℝ):=hi.resolve_right hτ.ne'
  have hnr:(-1/2:ℝ)≤(n:ℝ) ∧ (n:ℝ)≤1/2:=hn ▸ hp.2
  have hn0:n=0:=by
    have h1 : (-1:ℤ) < n :=by exact_mod_cast (show (-1:ℝ)<n by linarith)
    have h2 : n < (1:ℤ) :=by exact_mod_cast (show (n:ℝ)<1 by linarith)
    omega
  have hre:=congrArg Complex.re H
  simp [hn,hn0,add_re,mul_re] at hre
  have hmr:(-1/2:ℝ)≤(m:ℝ) ∧ (m:ℝ)≤1/2:=hre ▸ hp.1
  have hm0:m=0:=by
    have h1 : (-1:ℤ) < m :=by exact_mod_cast (show (-1:ℝ) < (m:ℝ) by linarith)
    have h2 : m < (1:ℤ) :=by exact_mod_cast (show (m:ℝ)<1 by linarith)
    omega
  simp [hn,hn0,hre,hm0]

lemma latticeCell_reduce {τ:ℂ}(hτ:0<τ.im)(w:ℂ):
    ∃p∈latticeCell τ,∃m n:ℤ,w=p+(m:ℂ)+(n:ℂ)*τ := by
  let y:=w.im/τ.im
  let x:=w.re-y*τ.re
  let m:ℤ:=⌊x+1/2⌋
  let n:ℤ:=⌊y+1/2⌋
  let p:ℝ×ℝ:=(x-m,y-n)
  refine ⟨(p.1:ℂ)+p.2*τ,⟨p,?_,rfl⟩,m,n,?_⟩
  · change (x-(m:ℝ)∈Icc (-1/2:ℝ) (1/2))∧(y-(n:ℝ)∈Icc (-1/2:ℝ) (1/2))
    have hm1:(m:ℝ)≤x+1/2:=Int.floor_le _
    have hm2:x+1/2<(m:ℝ)+1:=Int.lt_floor_add_one _
    have hn1:(n:ℝ)≤y+1/2:=Int.floor_le _
    have hn2:y+1/2<(n:ℝ)+1:=Int.lt_floor_add_one _
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  · apply Complex.ext
    · dsimp[p,x,y]
      simp [add_re,mul_re];ring
    · dsimp[p,x,y]
      simp [add_im,mul_im];field_simp [ne_of_gt hτ];ring

/-- For any entire function vanishing on the lattice the quotient by the
simple-zero canonical sigma function extends holomorphically everywhere. -/
def sigmaRatio (τ:ℂ)(F:ℂ→ℂ)(w:ℂ):ℂ:=
    if latticeSigma τ w=0 then deriv F w/deriv (latticeSigma τ) w else F w/latticeSigma τ w

theorem sigmaRatio_entire {τ:ℂ}(hτ:0<τ.im){F:ℂ→ℂ}(hF:Differentiable ℂ F)
    (hZero:∀m n:ℤ,F ((m:ℂ)+(n:ℂ)*τ)=0):Differentiable ℂ (sigmaRatio τ F):=by
  intro w
  by_cases hz:latticeSigma τ w=0
  · obtain ⟨m,n,rfl⟩:=(latticeSigma_zero_iff hτ).mp hz
    obtain ⟨f,hf,hfEq⟩:=analytic_factor_linear (hF.analyticAt _) (hZero m n)
    obtain ⟨g,hg,hgEq⟩:=analytic_factor_linear ((latticeSigma_entire hτ).analyticAt _) hz
    have hg0:g ((m:ℂ)+(n:ℂ)*τ)≠0:=by rw [←analytic_factor_deriv hg hgEq];exact latticeSigma_simple hτ hz
    have he: sigmaRatio τ F=ᶠ[𝓝 ((m:ℂ)+(n:ℂ)*τ)] fun z=>f z/g z:=by
      filter_upwards [hfEq,hgEq,hg.continuousAt.eventually_ne hg0] with z h1 h2 h3
      by_cases h:z=(m:ℂ)+(n:ℂ)*τ
      · subst z;rw [sigmaRatio,if_pos hz,analytic_factor_deriv hf hfEq,analytic_factor_deriv hg hgEq]
      · have hn: z-((m:ℂ)+(n:ℂ)*τ)≠0:=sub_ne_zero.mpr h
        have hz':latticeSigma τ z≠0:=by rw[h2];exact mul_ne_zero hn h3
        rw [sigmaRatio,if_neg hz',h1,h2]
        exact mul_div_mul_left _ _ hn
    exact he.differentiableAt_iff.mpr (hf.differentiableAt.div hg.differentiableAt hg0)
  · have hN:∀ᶠ z in 𝓝 w,latticeSigma τ z≠0:=(latticeSigma_entire hτ w).continuousAt.eventually_ne hz
    have he:sigmaRatio τ F=ᶠ[𝓝 w] fun z=>F z/latticeSigma τ z:=by
      filter_upwards [hN] with z hz;exact if_neg hz
    exact he.differentiableAt_iff.mpr ((hF w).div (latticeSigma_entire hτ w) hz)

end
end R366
