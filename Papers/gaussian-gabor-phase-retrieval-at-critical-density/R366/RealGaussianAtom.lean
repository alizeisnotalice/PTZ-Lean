import R366.GaussianZakActual
namespace R366
open Set Filter Complex MeasureTheory
open scoped Classical BigOperators Topology ENNReal Interval ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000
attribute [local instance] Real.fact_zero_lt_one
local instance realAtomMS : MeasureSpace UnitAddCircle := ⟨torusHaar⟩
local instance realAtomHaar : Measure.IsAddHaarMeasure (volume:Measure UnitAddCircle):=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance realAtomProb : IsProbabilityMeasure (volume:Measure UnitAddCircle):=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def realGaborFunction (C γ:ℂ)(m n x:ℝ):ℂ :=
   Complex.exp (2*Real.pi*I*(n:ℂ)*x)*C*Complex.exp (-Real.pi*γ*((x:ℂ)-m)^2)

lemma realGaborFunction_continuous (C γ:ℂ)(m n:ℝ):Continuous (realGaborFunction C γ m n):=by unfold realGaborFunction;fun_prop

lemma realGaborFunction_norm (C γ:ℂ)(m n x:ℝ):
    ‖realGaborFunction C γ m n x‖=‖C‖*Real.exp (-Real.pi*γ.re*(x-m)^2):=by
  rw [realGaborFunction,norm_mul,norm_mul,Complex.norm_exp,Complex.norm_exp]
  simp [mul_re,mul_im,sub_re,sub_im,pow_two]

lemma realGaborFunction_memLp (C:ℂ){γ:ℂ}(hγ:0<γ.re)(m n:ℝ):
    MemLp (realGaborFunction C γ m n) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm (realGaborFunction_continuous C γ m n).aestronglyMeasurable).mpr
  have h:0<2*Real.pi*γ.re:=by positivity
  have hi:=integrable_exp_neg_mul_sq h
  have H:=((measurePreserving_add_right volume (-m)).integrable_comp hi.aestronglyMeasurable).mpr hi
  have he:(fun x:ℝ=>‖realGaborFunction C γ m n x‖^2)=
      fun x:ℝ=>‖C‖^2*Real.exp (-(2*Real.pi*γ.re)*(x+ -m)^2):=by
    funext x
    rw [realGaborFunction_norm,mul_pow,←Real.exp_nat_mul]
    congr 2
    push_cast;ring
  rw [he]
  exact H.const_mul _

def realGaborAtom (C:ℂ){γ:ℂ}(hγ:0<γ.re)(m n:ℝ):SignalL2:=
   (realGaborFunction_memLp C hγ m n).toLp (realGaborFunction C γ m n)

lemma realGaborAtom_ae (C:ℂ){γ:ℂ}(hγ:0<γ.re)(m n:ℝ):
    realGaborAtom C hγ m n=ᵐ[volume] realGaborFunction C γ m n:=MemLp.coeFn_toLp _

lemma realGaussFiber_summable (C:ℂ){γ:ℂ}(hγ:0<γ.re)(m n:ℝ):
    ∃ b:ℤ→ℝ,(∀ k,0≤b k) ∧ Summable b ∧ ∀ k:ℤ,∀ x∈Ioc (0:ℝ) 1,‖realGaborFunction C γ m n (x-k)‖≤b k := by
  let a:=Real.pi*γ.re
  have ha:0<a:=by dsimp[a];positivity
  let B(k:ℤ):ℝ:=‖C‖*Real.exp (a*(1+|m|)^2)*Real.exp (-a*(k:ℝ)^2/2)
  have hS:Summable (fun k:ℤ=>Real.exp (-a*(k:ℝ)^2/2)) := by
    have hA:0<a/(8*Real.pi^2):=by positivity
    apply (heatTerm_summable hA).congr
    intro k;congr 1
    field_simp [Real.pi_ne_zero]
    ring
  refine ⟨B,fun _=>by dsimp[B];positivity,hS.mul_left _,?_⟩
  intro k x hx
  unfold B
  rw [mul_assoc,←Real.exp_add,realGaborFunction_norm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  have haEq:-Real.pi*γ.re= -a:=by dsimp[a];ring
  rw [haEq]
  change -a*(x-(k:ℝ)-m)^2≤a*(1+|m|)^2+-a*(k:ℝ)^2/2
  have hx2:|x-m|≤1+|m|:=by
    calc |x-m|≤|x|+|m|:=abs_sub _ _
         _≤_:=by rw [abs_of_nonneg hx.1.le];linarith [hx.2]
  have hSq:(x-m)^2≤(1+|m|)^2:=by rw [←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) hx2 2
  have hQ:(k:ℝ)^2/2-(1+|m|)^2≤(x-(k:ℝ)-m)^2:=by
    nlinarith [sq_nonneg ((k:ℝ)-2*(x-m))]
  nlinarith [mul_le_mul_of_nonneg_left hQ ha.le]

/-- Globally defined Gaussian Zak theta factor is literally the sum of
translated real Gaussian terms. -/
lemma real_gaussian_zak_series (C γ:ℂ)(x y:ℝ):
    (∑' k:ℤ,C*Complex.exp (-Real.pi*γ*((x:ℂ)-k)^2)*Complex.exp (2*Real.pi*I*k*y))=gaussianZak C γ x y:=by
  exact gaussian_series_eq C γ x y

/-- Actual Zak series for arbitrary real, not just integer, Gabor atoms. -/
theorem real_gabor_zakSeries_eq (C γ:ℂ)(m n:ℝ)(z:Torus2):
    zakSeriesFunction (realGaborFunction C γ m n) z=
      Complex.exp (2*Real.pi*I*(n:ℂ)*intRep 0 (z 0))*
      gaussianZak C γ (intRep 0 (z 0)-m) (intRep 0 (z 1)-n) := by
  let x:=intRep 0 (z 0)
  let y:=intRep 0 (z 1)
  have hy:(y:UnitAddCircle)=z 1:=intRep_coe _ _
  unfold zakSeriesFunction zakSeriesTerm realGaborFunction
  simp only [Complex.ofReal_sub,Complex.ofReal_intCast]
  change (∑' k:ℤ,Complex.exp (2*Real.pi*I*(n:ℂ)*((x:ℂ)-(k:ℂ)))*C*
    Complex.exp (-Real.pi*γ*((x:ℂ)-(k:ℂ)-(m:ℂ))^2)*fourier k (z 1))=_
  have hTerm:∀ k:ℤ,Complex.exp (2*Real.pi*I*(n:ℂ)*((x:ℂ)-(k:ℂ)))*C*
      Complex.exp (-Real.pi*γ*((x:ℂ)-(k:ℂ)-(m:ℂ))^2)*fourier k (z 1)=
    Complex.exp (2*Real.pi*I*(n:ℂ)*x)*(C*Complex.exp (-Real.pi*γ*((((x-m:ℝ):ℂ))-k)^2)*
      Complex.exp (2*Real.pi*I*k*((y-n:ℝ):ℂ))) := by
    intro k
    rw [←hy,fourier_coe_apply]
    norm_num only [Complex.ofReal_one,div_one]
    push_cast
    rw [show 2*Real.pi*I*(n:ℂ)*((x:ℂ)-(k:ℂ))=2*Real.pi*I*n*x+(-2*Real.pi*I*n*k) by ring,
      Complex.exp_add]
    rw [show 2*Real.pi*I*(k:ℂ)*((y:ℂ)-n)= -2*Real.pi*I*n*k+2*Real.pi*I*k*y by ring,
      Complex.exp_add]
    ring_nf
  rw [tsum_congr hTerm,tsum_mul_left,real_gaussian_zak_series]

theorem actualZak_real_gabor_ae (C:ℂ){γ:ℂ}(hγ:0<γ.re)(m n:ℝ):
    actualZak (realGaborAtom C hγ m n)=ᵐ[volume] fun z:Torus2=>
      Complex.exp (2*Real.pi*I*(n:ℂ)*intRep 0 (z 0))*
      gaussianZak C γ (intRep 0 (z 0)-m) (intRep 0 (z 1)-n) := by
  obtain ⟨b,hb,hS,hB⟩:=realGaussFiber_summable C hγ m n
  have H:=actualZak_of_summable_fibers (realGaborFunction C γ m n)
      (realGaborFunction_continuous C γ m n).measurable (realGaborFunction_memLp C hγ m n) hb hS hB
  change actualZak (realGaborAtom C hγ m n)=_ at H
  rw [H]
  filter_upwards [(zakSeries_memLp (realGaborFunction_continuous C γ m n).measurable hb hS hB).coeFn_toLp] with z hz
  exact hz.trans (real_gabor_zakSeries_eq C γ m n z)

end
end R366
