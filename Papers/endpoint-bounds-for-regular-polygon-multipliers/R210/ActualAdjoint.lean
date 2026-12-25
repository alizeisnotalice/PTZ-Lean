import R210.ActualBand
namespace R210.Actual
open MeasureTheory Set Filter Complex
open scoped ENNReal Classical ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000

def Symbol.conj (m:Symbol):Symbol:=⟨fun x=>star (m x),continuous_star.measurable.comp m.meas,
  by obtain ⟨C,hC⟩:=m.bounded;exact ⟨C,fun x=>by simpa using hC x⟩⟩

theorem actual_adjoint (m:Symbol) (f g:L2):
    inner ℂ (T m f) g=inner ℂ f (T m.conj g):=by
  rw [←F.inner_map_map (T m f) g,←F.inner_map_map f (T m.conj g),T_fourier,T_fourier,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [frequency_ae m (F f),frequency_ae m.conj (F g)] with ξ h1 h2
  rw [h1,h2,RCLike.inner_apply,RCLike.inner_apply]
  change (F g ξ)*star (m ξ*F f ξ)=star (m ξ)*F g ξ*star (F f ξ)
  rw [star_mul];ring

lemma Spectrum.T_fixed (m:Symbol) (s:Spectrum) (h:∀ ξ,m ξ*s ξ=s ξ):T m s.l2=s.l2:=by
  rw [Spectrum.T_eq]
  apply F.injective
  rw [show F (s.apply m).l2=(s.apply m).mem2.toLp _ from F.apply_symm_apply _,
      show F s.l2=s.mem2.toLp _ from F.apply_symm_apply _]
  apply Lp.ext
  filter_upwards [(s.apply m).mem2.coeFn_toLp,s.mem2.coeFn_toLp] with x h1 h2
  rw [h1,h2]
  exact h x

lemma Spectrum.T_fixed_support (m:Symbol) (s:Spectrum) {E:Set Plane}
    (hs:∀ ξ,ξ∉E→s ξ=0) (hm:∀ ξ∈E,m ξ=1):T m s.l2=s.l2:=by
  apply Spectrum.T_fixed
  intro ξ
  by_cases h:ξ∈E
  · rw [hm _ h,one_mul]
  · rw [hs _ h,mul_zero]

lemma Symbol.conj_real_eq (m:Symbol) (h:∀ ξ,star (m ξ)=m ξ):m.conj=m:=by
  cases m with
  | mk fn meas bounded =>
    have he:(fun x=>star (fn x))=fn:=funext h
    unfold Symbol.conj
    congr 1

lemma T_real_self_adjoint (m:Symbol) (h:∀ ξ,star (m ξ)=m ξ) (f g:L2):
    inner ℂ (T m f) g=inner ℂ f (T m g):=by rw [actual_adjoint,Symbol.conj_real_eq m h]

lemma T_symbol_neg (m n:Symbol) (h:∀ ξ,n ξ= -m ξ) (f:L2):T n f= -T m f:=by
  apply F.injective
  rw [map_neg,T_fourier,T_fourier]
  apply Lp.ext
  filter_upwards [frequency_ae n (F f),frequency_ae m (F f),Lp.coeFn_neg (frequency m (F f))] with ξ h1 h2 h3
  rw [h1,h3,Pi.neg_apply,h2,h ξ,neg_mul]

lemma T_imag_skew_adjoint (m:Symbol) (h:∀ ξ,star (m ξ)= -m ξ) (f g:L2):
    inner ℂ (T m f) g= -inner ℂ f (T m g):=by
  rw [actual_adjoint,T_symbol_neg m m.conj (fun ξ=>h ξ),inner_neg_right]

end
end R210.Actual
