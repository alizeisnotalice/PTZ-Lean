import R366.ZakSeries
namespace R366
open Set Filter Complex MeasureTheory
open scoped Classical BigOperators Topology ENNReal Interval ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000
attribute [local instance] Real.fact_zero_lt_one
local instance gaussianActualMS : MeasureSpace UnitAddCircle := ⟨torusHaar⟩
local instance gaussianActualHaar : Measure.IsAddHaarMeasure (volume:Measure UnitAddCircle):=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance gaussianActualProb : IsProbabilityMeasure (volume:Measure UnitAddCircle):=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def gaborFunction (C γ:ℂ)(m n:ℤ)(x:ℝ):ℂ :=
   Complex.exp (2*Real.pi*I*n*x)*C*Complex.exp (-Real.pi*γ*(x-m)^2)

lemma gaborFunction_continuous (C γ:ℂ)(m n:ℤ):Continuous (gaborFunction C γ m n):=by unfold gaborFunction;fun_prop

lemma gaborFunction_norm (C γ:ℂ)(m n:ℤ)(x:ℝ):
    ‖gaborFunction C γ m n x‖=‖C‖*Real.exp (-Real.pi*γ.re*(x-(m:ℝ))^2):=by
  rw [gaborFunction,norm_mul,norm_mul,Complex.norm_exp,Complex.norm_exp]
  simp [mul_re,mul_im,sub_re,sub_im,pow_two]

lemma gaborFunction_memLp (C:ℂ){γ:ℂ}(hγ:0<γ.re)(m n:ℤ):
    MemLp (gaborFunction C γ m n) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm (gaborFunction_continuous C γ m n).aestronglyMeasurable).mpr
  have h:0<2*Real.pi*γ.re:=by positivity
  have hi:=integrable_exp_neg_mul_sq h
  have H:=((measurePreserving_add_right volume (-(m:ℝ))).integrable_comp hi.aestronglyMeasurable).mpr hi
  have he:(fun x:ℝ=>‖gaborFunction C γ m n x‖^2)=
      fun x:ℝ=>‖C‖^2*Real.exp (-(2*Real.pi*γ.re)*(x+-(m:ℝ))^2):=by
    funext x
    rw [gaborFunction_norm,mul_pow,←Real.exp_nat_mul]
    congr 2
    push_cast;ring
  rw [he]
  exact H.const_mul _

def gaborAtom (C:ℂ){γ:ℂ}(hγ:0<γ.re)(m n:ℤ):SignalL2:=
   (gaborFunction_memLp C hγ m n).toLp (gaborFunction C γ m n)

lemma gaborAtom_ae (C:ℂ){γ:ℂ}(hγ:0<γ.re)(m n:ℤ):
    gaborAtom C hγ m n=ᵐ[volume] gaborFunction C γ m n:=MemLp.coeFn_toLp _

lemma gaussFiber_summable (C:ℂ){γ:ℂ}(hγ:0<γ.re)(m n:ℤ):
    ∃ b:ℤ→ℝ,(∀ k,0≤b k) ∧ Summable b ∧ ∀ k:ℤ,∀ x∈Ioc (0:ℝ) 1,‖gaborFunction C γ m n (x-k)‖≤b k := by
  let a:=Real.pi*γ.re
  have ha:0<a:=by dsimp[a];positivity
  let B(k:ℤ):ℝ:=‖C‖*Real.exp a*Real.exp (-a*((k+m:ℤ):ℝ)^2/2)
  have hS:Summable (fun k:ℤ=>Real.exp (-a*(k:ℝ)^2/2)) := by
    have hA:0<a/(8*Real.pi^2):=by positivity
    apply (heatTerm_summable hA).congr
    intro k;congr 1
    field_simp [Real.pi_ne_zero]
    ring
  refine ⟨B,fun _=>by dsimp[B];positivity,?_,?_⟩
  · exact ((Equiv.addRight m).summable_iff.mpr hS).mul_left _
  · intro k x hx
    unfold B
    rw [mul_assoc,←Real.exp_add,gaborFunction_norm]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    have haEq:-Real.pi*γ.re= -a:=by dsimp[a];ring
    rw [haEq]
    change -a*(x-(k:ℝ)-(m:ℝ))^2≤a+-a*((k+m:ℤ):ℝ)^2/2
    push_cast
    have hx2:x^2≤1:=by nlinarith [hx.1,hx.2,mul_nonneg hx.1.le (sub_nonneg.mpr hx.2)]
    have hQ:((k:ℝ)+(m:ℝ))^2/2-1≤(x-(k:ℝ)-(m:ℝ))^2:=by
      nlinarith [sq_nonneg ((k:ℝ)+(m:ℝ)-2*x)]
    nlinarith [mul_le_mul_of_nonneg_left hQ ha.le]

def unshiftedGaussianZak (C γ:ℂ)(z:Torus2):ℂ :=
  gaussianZak C γ (intRep 0 (z 0)) (intRep 0 (z 1))

lemma gaussian_series_term (C γ:ℂ)(x y:ℝ)(k:ℤ):
    C*Complex.exp (-Real.pi*γ*(x-k)^2)*Complex.exp (2*Real.pi*I*k*y)=
      (C*Complex.exp (-Real.pi*γ*(x:ℂ)^2))*thetaTerm (I*γ) (y-I*γ*x) k:=by
  unfold thetaTerm
  calc
    _=C*Complex.exp (-Real.pi*γ*((x:ℂ)-k)^2+2*Real.pi*I*k*y):=by rw [Complex.exp_add];ring
    _=C*Complex.exp (-Real.pi*γ*(x:ℂ)^2+Real.pi*I*(I*γ)*(k:ℂ)^2+2*Real.pi*I*k*((y:ℂ)-I*γ*x)):=by
      congr 2
      ring_nf
      rw [Complex.I_sq]
      ring
    _=_:=by rw [show -Real.pi*γ*(x:ℂ)^2+Real.pi*I*(I*γ)*(k:ℂ)^2+2*Real.pi*I*k*((y:ℂ)-I*γ*x)= -Real.pi*γ*(x:ℂ)^2+(Real.pi*I*(I*γ)*(k:ℂ)^2+2*Real.pi*I*k*((y:ℂ)-I*γ*x)) by ring,Complex.exp_add];ring

lemma gaussian_series_eq (C γ:ℂ)(x y:ℝ):
    (∑' k:ℤ,C*Complex.exp (-Real.pi*γ*(x-k)^2)*Complex.exp (2*Real.pi*I*k*y))=gaussianZak C γ x y:=by
  unfold gaussianZak theta
  rw [←tsum_mul_left]
  exact tsum_congr (gaussian_series_term C γ x y)

lemma gabor_modulation_integer (n k:ℤ)(x:ℝ):
    Complex.exp (2*Real.pi*I*n*(x-k))=Complex.exp (2*Real.pi*I*n*x):=by
  rw [show 2*Real.pi*I*(n:ℂ)*((x:ℂ)-(k:ℂ)) =
      2*Real.pi*I*(n:ℂ)*x + ((-n*k:ℤ):ℂ)*(2*Real.pi*I) by push_cast;ring,
      Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

theorem gabor_zakSeries_identity (C γ:ℂ)(m n:ℤ)(z:Torus2):
    zakSeriesFunction (gaborFunction C γ m n) z=
      UnitAddTorus.mFourier ![n,-m] z*unshiftedGaussianZak C γ z := by
  let x:=intRep 0 (z 0)
  let y:=intRep 0 (z 1)
  have hx:(x:UnitAddCircle)=z 0:=intRep_coe _ _
  have hy:(y:UnitAddCircle)=z 1:=intRep_coe _ _
  unfold zakSeriesFunction zakSeriesTerm gaborFunction unshiftedGaussianZak
  simp only [Complex.ofReal_sub,Complex.ofReal_intCast]
  change (∑' k:ℤ,Complex.exp (2*Real.pi*I*(n:ℂ)*((x:ℂ)-(k:ℂ)))*C*
    Complex.exp (-Real.pi*γ*((x:ℂ)-(k:ℂ)-(m:ℂ))^2)*fourier k (z 1))=_
  have hTerm:∀ k:ℤ,Complex.exp (2*Real.pi*I*(n:ℂ)*((x:ℂ)-(k:ℂ)))*C*
      Complex.exp (-Real.pi*γ*((x:ℂ)-(k:ℂ)-(m:ℂ))^2)*fourier k (z 1)=
    (fourier n (z 0)*fourier (-m) (z 1))*(C*Complex.exp (-Real.pi*γ*(x-(k+m:ℤ))^2)*fourier (k+m) (z 1)):=by
      intro k
      push_cast
      rw [gabor_modulation_integer,←hx,fourier_coe_apply]
      norm_num only [Complex.ofReal_one,div_one]
      rw [show fourier k (z 1)=fourier (-m) (z 1)*fourier (k+m) (z 1) by
        rw [←fourier_add];congr 1;ring]
      ring
  rw [tsum_congr hTerm,tsum_mul_left]
  have hSum:(∑' k:ℤ,C*Complex.exp (-Real.pi*γ*(x-(k+m:ℤ))^2)*fourier (k+m) (z 1))=
      (∑' k:ℤ,C*Complex.exp (-Real.pi*γ*(x-k)^2)*fourier k (z 1)):=
    (Equiv.addRight m).tsum_eq (fun k:ℤ=>C*Complex.exp (-Real.pi*γ*(x-k)^2)*fourier k (z 1))
  rw [hSum]
  congr 1
  · simp [UnitAddTorus.mFourier,Fin.prod_univ_two]
  · change (∑' k:ℤ,C*Complex.exp (-Real.pi*γ*(x-k)^2)*fourier k (z 1))=gaussianZak C γ x y
    rw [←gaussian_series_eq C γ x y]
    apply tsum_congr
    intro k
    rw [←hy,fourier_coe_apply]
    norm_num only [Complex.ofReal_one,div_one]

/-- Every translated/modulated Gaussian atom is represented by the exact
Zak Gaussian times the prescribed torus character. -/
theorem actualZak_gaborAtom_ae (C:ℂ){γ:ℂ}(hγ:0<γ.re)(m n:ℤ):
    actualZak (gaborAtom C hγ m n)=ᵐ[volume] fun z:Torus2=>
      UnitAddTorus.mFourier ![n,-m] z*unshiftedGaussianZak C γ z := by
  obtain ⟨b,hb,hS,hB⟩:=gaussFiber_summable C hγ m n
  have H:=actualZak_of_summable_fibers (gaborFunction C γ m n) (gaborFunction_continuous C γ m n).measurable
      (gaborFunction_memLp C hγ m n) hb hS hB
  change actualZak (gaborAtom C hγ m n)=_ at H
  rw [H]
  filter_upwards [(zakSeries_memLp (gaborFunction_continuous C γ m n).measurable hb hS hB).coeFn_toLp] with z hz
  exact hz.trans (gabor_zakSeries_identity C γ m n z)

end
end R366
