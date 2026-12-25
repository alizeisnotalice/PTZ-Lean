import R493.FrequencyLocalization
import R493.WeightMass
namespace R493
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical RealInnerProductSpace SchwartzMap Topology
noncomputable section
set_option maxHeartbeats 2200000

/-- Completed actual L² Fourier transform equals the ordinary integral
for every integrable L² input, not only Schwartz. -/
theorem fupForward_ae {d : ℕ} {h : DVec d→ℂ} (hI : Integrable h) (h2 : MemLp h 2 volume) :
    (𝓕 h)=ᵐ[volume] actualFourierL2 d (h2.toLp h) := by
  let f := h2.toLp h
  let F := actualFourierL2 d f
  have hcont : Continuous (𝓕 h) :=
    VectorFourier.fourierIntegral_continuous (L:=innerₗ (DVec d))
      Real.continuous_fourierChar continuous_inner hI
  apply ae_eq_of_integral_contDiff_smul_eq hcont.locallyIntegrable ((Lp.memLp F).locallyIntegrable (by norm_num))
  intro g hD hS
  let G := fupCompactSchwartz (fun x=>(g x:ℂ)) (Complex.ofRealCLM.contDiff.comp hD)
    (HasCompactSupport.of_support_subset_isCompact hS.isCompact (by
      intro x hx; apply subset_closure; intro hh; exact hx (by simp [hh])))
  have hG : ∀ x,G x=(g x:ℂ) := fun _=>rfl
  have H1 := actual_fourier_bilinear hI G.integrable
  have H2 := actualFourierL2_bilinear f G
  have heq : (∫ x,f x*𝓕 (⇑G) x)=∫ x,h x*𝓕 (⇑G) x := by
    apply integral_congr_ae
    filter_upwards [h2.coeFn_toLp] with x hx
    change f x=h x at hx
    rw [hx]
  rw [heq] at H2
  have he : (∫ x,𝓕 h x*G x)=(∫ x,F x*G x) := H1.trans H2.symm
  simpa only [hG,Complex.real_smul,mul_comm] using he

def angularFactor {d : ℕ} (a e x : DVec d) : ℂ :=
  ((-2*Real.pi*inner ℝ (x-a) e:ℝ):ℂ)*Complex.I

def momentInput {d : ℕ} (h : DVec d→ℂ) (a e : DVec d) (k : ℕ) (x : DVec d) : ℂ :=
  angularFactor a e x ^ k*h x

lemma angularFactor_norm {d : ℕ} (a e x : DVec d) :
    ‖angularFactor a e x‖=2*Real.pi*|inner ℝ (x-a) e| := by
  unfold angularFactor
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one,abs_mul,abs_mul,
    abs_of_pos Real.pi_pos,abs_of_nonpos (by norm_num : -2≤(0:ℝ))]
  ring

lemma momentInput_bound {d : ℕ} {h : DVec d→ℂ} (a e : DVec d) (R : ℝ) (hR : 0 ≤ R)
    (hs : ∀ᵐ x ∂volume, h x≠0 → |inner ℝ (x-a) e| ≤ R) (k : ℕ) :
    ∀ᵐ x ∂volume,‖momentInput h a e k x‖ ≤ (2*Real.pi*R)^k*‖h x‖ := by
  filter_upwards [hs] with x hx
  by_cases hz : h x=0
  · simp [momentInput,hz]
  · have hb := hx hz
    unfold momentInput
    rw [norm_mul,norm_pow,angularFactor_norm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hb (by positivity)) k) (norm_nonneg _)

lemma momentInput_measurable {d : ℕ} {h : DVec d→ℂ} (hm : AEStronglyMeasurable h volume)
    (a e : DVec d) (k : ℕ) :
    AEStronglyMeasurable (momentInput h a e k) volume := by
  unfold momentInput angularFactor
  exact (by fun_prop : Continuous (fun x : DVec d=>(((↑(-2*Real.pi*inner ℝ (x-a) e):ℂ)*Complex.I)^k))).aestronglyMeasurable.mul hm

lemma momentInput_integrable {d : ℕ} {h : DVec d→ℂ} (hI : Integrable h) (a e : DVec d)
    (R : ℝ) (hR : 0 ≤ R) (hs : ∀ᵐ x ∂volume,h x≠0→|inner ℝ (x-a) e| ≤ R) (k : ℕ) :
    Integrable (momentInput h a e k) volume :=
  (hI.norm.const_mul ((2*Real.pi*R)^k)).mono' (momentInput_measurable hI.aestronglyMeasurable a e k)
    (momentInput_bound a e R hR hs k)

lemma momentInput_memLp {d : ℕ} {h : DVec d→ℂ} (h2 : MemLp h 2 volume) (a e : DVec d)
    (R : ℝ) (hR : 0 ≤ R) (hs : ∀ᵐ x ∂volume,h x≠0→|inner ℝ (x-a) e| ≤ R) (k : ℕ) :
    MemLp (momentInput h a e k) 2 volume :=
  h2.of_le_mul (momentInput_measurable h2.aestronglyMeasurable a e k) (momentInput_bound a e R hR hs k)

/-- The centered Fourier phase removes only a spatial shift; its modulus
is exactly the ordinary Fourier modulus. -/
def centeredFourier {d : ℕ} (h : DVec d→ℂ) (a ξ : DVec d) : ℂ :=
  Complex.exp ((2*Real.pi*inner ℝ a ξ:ℝ)*Complex.I)*𝓕 h ξ

lemma centeredFourier_eq_integral {d : ℕ} (h : DVec d→ℂ) (a ξ : DVec d) :
    centeredFourier h a ξ=∫ x,Complex.exp ((-2*Real.pi*inner ℝ (x-a) ξ:ℝ)*Complex.I)*h x := by
  unfold centeredFourier
  rw [Real.fourierIntegral_eq',←integral_const_mul]
  congr 1
  funext x
  rw [smul_eq_mul,←mul_assoc,←Complex.exp_add,inner_sub_left]
  congr 2
  push_cast
  ring

lemma centeredFourier_norm {d : ℕ} (h : DVec d→ℂ) (a ξ : DVec d) :
    ‖centeredFourier h a ξ‖=‖𝓕 h ξ‖ := by
  unfold centeredFourier
  rw [norm_mul,expPhase_norm,one_mul]

lemma centeredFourier_continuous {d : ℕ} (h : DVec d→ℂ) (a : DVec d) (hI : Integrable h) :
    Continuous (centeredFourier h a) := by
  unfold centeredFourier
  exact (by fun_prop : Continuous (fun ξ : DVec d=>Complex.exp ((2*Real.pi*inner ℝ a ξ:ℝ)*Complex.I))).mul
    (VectorFourier.fourierIntegral_continuous (L:=innerₗ (DVec d))
      Real.continuous_fourierChar continuous_inner hI)

lemma centeredFourier_normSq_integral {d : ℕ} (h : DVec d→ℂ) (a : DVec d)
    (hI : Integrable h) (h2 : MemLp h 2 volume) :
    Integrable (fun ξ=>‖centeredFourier h a ξ‖^2) volume ∧
      (∫ ξ,‖centeredFourier h a ξ‖^2) = ∫ x,‖h x‖^2 := by
  let f := h2.toLp h
  let g := actualFourierL2 d f
  have hAE : (fun ξ=>‖centeredFourier h a ξ‖^2)=ᵐ[volume] fun ξ=>‖g ξ‖^2 := by
    filter_upwards [fupForward_ae hI h2] with ξ hξ
    rw [centeredFourier_norm,hξ]
  refine ⟨(normSq_integrable g).congr hAE.symm,?_⟩
  rw [integral_congr_ae hAE,normSq_integral_eq]
  change ‖actualFourierL2 d f‖^2=_
  rw [(actualFourierL2 d).norm_map,←normSq_integral_eq f]
  apply integral_congr_ae
  filter_upwards [h2.coeFn_toLp] with x hx
  change f x=h x at hx
  rw [hx]

/-- Derivative in any actual unit direction, proven by dominated
differentiation of compact-slab Fourier integrals. -/
theorem centeredFourier_fiber_deriv {d : ℕ} {h : DVec d→ℂ}
    (hI : Integrable h) (a e base : DVec d) (R : ℝ) (hR : 0 ≤ R)
    (hs : ∀ᵐ x ∂volume,h x≠0→|inner ℝ (x-a) e| ≤ R) (k : ℕ) (τ : ℝ) :
    HasDerivAt (fun t=>centeredFourier (momentInput h a e k) a (base+t•e))
      (centeredFourier (momentInput h a e (k+1)) a (base+τ•e)) τ := by
  let F (t : ℝ) (x : DVec d) :=
    Complex.exp ((-2*Real.pi*inner ℝ (x-a) (base+t•e):ℝ)*Complex.I)*momentInput h a e k x
  let F' (t : ℝ) (x : DVec d) :=
    Complex.exp ((-2*Real.pi*inner ℝ (x-a) (base+t•e):ℝ)*Complex.I)*momentInput h a e (k+1) x
  have hphase (t : ℝ) (x : DVec d) :
      ‖Complex.exp ((-2*Real.pi*inner ℝ (x-a) (base+t•e):ℝ)*Complex.I)‖=1 := by rw [Complex.norm_exp]; simp
  have hFmeas : ∀ t,AEStronglyMeasurable (F t) volume := fun t=>
    (by fun_prop : Continuous (fun x : DVec d=>Complex.exp ((-2*Real.pi*inner ℝ (x-a) (base+t•e):ℝ)*Complex.I))).aestronglyMeasurable.mul
        (momentInput_measurable hI.aestronglyMeasurable a e k)
  have hFI : Integrable (F τ) volume := by
    apply (momentInput_integrable hI a e R hR hs k).norm.mono' (hFmeas τ)
    filter_upwards with x
    change ‖Complex.exp ((-2*Real.pi*inner ℝ (x-a) (base+τ•e):ℝ)*Complex.I)*momentInput h a e k x‖ ≤ _
    rw [norm_mul,hphase,one_mul]
  have hF'meas : AEStronglyMeasurable (F' τ) volume :=
    (by fun_prop : Continuous (fun x : DVec d=>Complex.exp ((-2*Real.pi*inner ℝ (x-a) (base+τ•e):ℝ)*Complex.I))).aestronglyMeasurable.mul
        (momentInput_measurable hI.aestronglyMeasurable a e (k+1))
  have hbound : ∀ᵐ x ∂volume,∀ t ∈ Metric.ball τ 1,‖F' t x‖ ≤ ‖momentInput h a e (k+1) x‖ := by
    filter_upwards with x
    intro t ht
    dsimp only [F']
    rw [norm_mul,hphase,one_mul]
  have hdiff : ∀ᵐ x ∂volume,∀ t ∈ Metric.ball τ 1,HasDerivAt (F · x) (F' t x) t := by
    filter_upwards with x
    intro t ht
    let A := ((-2*Real.pi*inner ℝ (x-a) base:ℝ):ℂ)*Complex.I
    let B := angularFactor a e x
    have hE (v : ℝ) : ((-2*Real.pi*inner ℝ (x-a) (base+v•e):ℝ):ℂ)*Complex.I=A+(v:ℂ)*B := by
      unfold A B angularFactor
      rw [inner_add_right,real_inner_smul_right]
      push_cast
      ring
    have hlin : HasDerivAt (fun v : ℝ=>A+(v:ℂ)*B) B t := by
      have hc : HasDerivAt (fun v : ℝ=>(v:ℂ)) (1:ℂ) t := by
        simpa using Complex.ofRealCLM.hasDerivAt (x:=t)
      simpa using (hc.mul_const B).const_add A
    have hh := (Complex.hasDerivAt_exp _).comp t hlin
    have hprod := hh.mul_const (momentInput h a e k x)
    have hfun : (F · x)=fun v : ℝ=>Complex.exp (A+(v:ℂ)*B)*momentInput h a e k x := by
      funext v; unfold F; rw [hE]
    rw [hfun]
    convert hprod using 1
    unfold F' momentInput
    rw [hE,pow_succ]
    dsimp [B]
    ring
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (by norm_num : 0 < (1:ℝ))
    (Eventually.of_forall hFmeas) hFI hF'meas hbound (momentInput_integrable hI a e R hR hs (k+1)).norm hdiff
  convert hd.2 using 1 <;> simp only [centeredFourier_eq_integral,F,F']

end
end R493
