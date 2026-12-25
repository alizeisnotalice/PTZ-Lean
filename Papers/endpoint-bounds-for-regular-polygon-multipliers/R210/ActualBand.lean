import R210.ActualSpectralSupport
import R210.ActualRotatingSymbols
namespace R210.Actual
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal Classical FourierTransform RealInnerProductSpace Pointwise
noncomputable section
set_option maxHeartbeats 2000000

/-- A genuine integrable bounded frequency function, not an abstract Hilbert
transform model. These functions include all Fourier-Schwartz data and
bounded compact-frequency cutoffs of it. -/
structure Spectrum where
  fn:Plane→ℂ
  meas:Measurable fn
  int:Integrable fn
  bound:∃ C:ℝ,∀ x,‖fn x‖≤C
instance : CoeFun Spectrum (fun _=>Plane→ℂ):=⟨Spectrum.fn⟩

lemma Spectrum.mem2 (s:Spectrum):MemLp s.fn 2 volume:=by
  obtain ⟨C,hC⟩:=s.bound
  rw [memLp_two_iff_integrable_sq_norm s.meas.aestronglyMeasurable]
  apply (s.int.norm.const_mul C).mono' (s.meas.norm.pow_const 2).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),pow_two]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

def Spectrum.inverse (s:Spectrum):Plane→ℂ:=𝓕⁻ s.fn
def Spectrum.l2 (s:Spectrum):L2:=F.symm (s.mem2.toLp s.fn)
def Spectrum.product (s t:Spectrum):Spectrum:=⟨R248.Actual.convolution s.fn t.fn,by
    exact ((s.meas.comp measurable_snd).mul (t.meas.comp (by fun_prop:Measurable (fun z:Plane×Plane=>z.1-z.2)))).stronglyMeasurable.integral_prod_right'.measurable,
  R248.Actual.convolution_integrable s.int s.meas t.int t.meas,by
    obtain ⟨C,hC⟩:=s.bound
    exact ⟨C*∫ y,‖t y‖,R248.Actual.convolution_bound_of_kernel hC t.int⟩⟩

def Spectrum.apply (m:Symbol) (s:Spectrum):Spectrum:=⟨fun x=>m x*s x,m.meas.mul s.meas,s.int.bdd_mul m.meas.aestronglyMeasurable m.bounded,by
    obtain ⟨C,hC⟩:=m.bounded;obtain ⟨D,hD⟩:=s.bound
    exact ⟨C*D,fun x=>by rw [norm_mul];exact mul_le_mul (hC x) (hD x) (norm_nonneg _) ((norm_nonneg _).trans (hC x))⟩⟩

def Spectrum.reflectConj (s:Spectrum):Spectrum:=⟨fun x=>star (s (-x)),
    continuous_star.measurable.comp (s.meas.comp measurable_neg),by
      have H:=s.int.comp_neg
      exact H.norm.mono' (by exact (continuous_star.measurable.comp (s.meas.comp measurable_neg)).aestronglyMeasurable) (by filter_upwards; simp),by
      obtain ⟨C,hC⟩:=s.bound;exact ⟨C,fun x=>by simpa using hC (-x)⟩⟩

lemma Spectrum.inverse_continuous (s:Spectrum):Continuous s.inverse:=R493.fupInverse_continuous s.int
lemma Spectrum.inverse_ae (s:Spectrum):s.inverse=ᵐ[volume] s.l2:=R493.fupInverse_ae s.int s.mem2
lemma Spectrum.inverse_mem2 (s:Spectrum):MemLp s.inverse 2 volume:=(Lp.memLp s.l2).ae_eq s.inverse_ae.symm
lemma Spectrum.inverse_bound (s:Spectrum) (x:Plane):‖s.inverse x‖≤∫ ξ,‖s ξ‖:=by
  unfold Spectrum.inverse
  rw [Real.fourierIntegralInv_eq']
  apply norm_integral_le_of_norm_le s.int.norm
  filter_upwards with ξ
  simp [norm_smul,Complex.norm_exp]
lemma Spectrum.inverse_mem4 (s:Spectrum):MemLp s.inverse 4 volume:=bandlimited_Lp4 s.inverse_mem2 s.inverse_bound

lemma Spectrum.T_eq (m:Symbol) (s:Spectrum):T m s.l2=(s.apply m).l2:=by
  apply F.injective
  rw [T_fourier]
  rw [show F s.l2=s.mem2.toLp s.fn from F.apply_symm_apply _]
  change frequency m (s.mem2.toLp s.fn)=F (F.symm _)
  rw [F.apply_symm_apply]
  apply Lp.ext
  filter_upwards [frequency_ae m (s.mem2.toLp s.fn),s.mem2.coeFn_toLp,(s.apply m).mem2.coeFn_toLp] with x h1 h2 h3
  rw [h1,h2,h3];rfl

lemma Spectrum.inverse_product (s t:Spectrum) (x:Plane):(s.product t).inverse x=s.inverse x*t.inverse x:=
  inverse_convolution s.int s.meas t.int t.meas x

lemma Spectrum.inverse_reflectConj (s:Spectrum) (x:Plane):s.reflectConj.inverse x=star (s.inverse x):=
  (actual_inv_conj s.fn x).symm

lemma Spectrum.inverse_eq_ae (s t:Spectrum) (h:s.fn=ᵐ[volume] t.fn):s.inverse=t.inverse:=by
  funext x
  rw [Spectrum.inverse,Spectrum.inverse,Real.fourierIntegralInv_eq',Real.fourierIntegralInv_eq']
  apply integral_congr_ae
  filter_upwards [h] with ξ hh;rw [hh]

lemma Spectrum.product_support {s t:Spectrum} {A B:Set Plane}
    (ha:∀ x,x∉A→s x=0) (hb:∀ x,x∉B→t x=0):
    ∀ x,x∉A+B→s.product t x=0:=by
  intro x hx
  change (∫ y,s y*t (x-y))=0
  have H:∀ y,s y*t (x-y)=0:=by
    intro y
    by_cases hy:y∈A
    · have hz:x-y∉B:=by
        intro hz
        apply hx
        exact ⟨y,hy,x-y,hz,by change y+(x-y)=x;rw [sub_eq_add_neg,add_comm x (-y),←add_assoc,add_neg_cancel,zero_add]⟩
      rw [hb _ hz,mul_zero]
    · rw [ha _ hy,zero_mul]
  simp [H]

lemma Spectrum.apply_support (m:Symbol) (s:Spectrum) {A:Set Plane}
    (h:∀ x,x∉A→m x=0):∀ x,x∉A→s.apply m x=0:=by
  intro x hx
  change m x*s x=0
  rw [h x hx,zero_mul]

lemma Spectrum.reflect_support (s:Spectrum) {A:Set Plane}
    (h:∀ x,x∉A→s x=0):∀ x,x ∉ -A→s.reflectConj x=0:=by
  intro x hx
  change star (s (-x))=0
  rw [h _ (by simpa using hx),star_zero]

end
end R210.Actual
