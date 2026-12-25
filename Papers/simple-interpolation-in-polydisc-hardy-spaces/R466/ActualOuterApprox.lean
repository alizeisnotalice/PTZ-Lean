import R466.ActualPoisson
import Mathlib.Analysis.Fourier.AddCircle
namespace R466
open MeasureTheory Set Metric Filter Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000

theorem fourier_nat_as_circlePoint_pow (n:ℕ) (ξ:Torus1):
    fourier (T:=1) (↑n:ℤ) ξ=(circlePoint ξ)^n:=by
  induction n with
  | zero=>simp [fourier_zero]
  | succ n ih=>rw [Nat.cast_succ,fourier_add,ih,fourier_one,pow_succ];rfl

theorem normalized_radial (R:ℝ) (hR:0<R) (ξ:Torus1):
    (↑R:ℂ)*circlePoint ξ/(↑R:ℂ)=circlePoint ξ:=
  mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hR.ne')

/-- Every complex trigonometric polynomial has its real part represented
by the real part of an entire function on an actual radius-R circle. -/
theorem fourier_span_realpart_entire (R:ℝ) (hR:0<R)
    (g:C(Torus1,ℂ)) (hg:g∈Submodule.span ℂ (range (fourier (T:=1)))):
    ∀ c:ℂ,∃ P:ℂ→ℂ,Differentiable ℂ P ∧ ∀ ξ:Torus1,(P ((↑R:ℂ)*circlePoint ξ)).re=(c*g ξ).re :=by
  induction hg using Submodule.span_induction with
  | mem g hg=>
    obtain ⟨n,rfl⟩:=hg
    intro c
    obtain ⟨m,hm⟩:=Int.eq_nat_or_neg n
    rcases hm with hm|hm
    · refine ⟨fun w=>c*(w/(↑R:ℂ))^m,?_ ,?_⟩
      · exact (differentiable_id.div_const _).pow _ |>.const_mul _
      · intro ξ
        dsimp only
        rw [normalized_radial R hR,hm,fourier_nat_as_circlePoint_pow]
    · refine ⟨fun w=>(starRingEnd ℂ) c*(w/(↑R:ℂ))^m,?_ ,?_⟩
      · exact (differentiable_id.div_const _).pow _ |>.const_mul _
      · intro ξ
        dsimp only
        rw [normalized_radial R hR,hm,fourier_neg,fourier_nat_as_circlePoint_pow]
        rw [←Complex.conj_re (c*(starRingEnd ℂ) (circlePoint ξ^m)),map_mul,Complex.conj_conj]
  | zero=>
    intro c
    exact ⟨fun _=>0,differentiable_const _,fun ξ=>by simp⟩
  | add f g hf hg ihf ihg=>
    intro c
    obtain ⟨P,hP,hPe⟩:=ihf c
    obtain ⟨Q,hQ,hQe⟩:=ihg c
    refine ⟨fun w=>P w+Q w,hP.add hQ,?_⟩
    intro ξ
    simp only [Complex.add_re,hPe,hQe,ContinuousMap.add_apply,mul_add]
  | smul a g hg ih=>
    intro c
    obtain ⟨P,hP,hPe⟩:=ih (c*a)
    refine ⟨P,hP,?_⟩
    intro ξ
    rw [hPe]
    simp [smul_eq_mul,mul_assoc]

/-- Uniform approximation of any real continuous circular function by
real parts of entire functions, derived from Mathlib's Fourier/Stone-Weierstrass
theorem, with the real-part and negative-frequency step proved above. -/
theorem circle_realpart_approx (R:ℝ) (hR:0<R) (u:Torus1→ℝ) (hu:Continuous u) (ε:ℝ) (hε:0<ε):
    ∃ P:ℂ→ℂ,Differentiable ℂ P∧∀ ξ:Torus1,|(P ((↑R:ℂ)*circlePoint ξ)).re-u ξ|<ε :=by
  let g:C(Torus1,ℂ):=⟨fun ξ=>(↑(u ξ):ℂ),Complex.continuous_ofReal.comp hu⟩
  have hDense:Dense (↑(Submodule.span ℂ (range (fourier (T:=1)))):Set C(Torus1,ℂ)):=by
    rw [dense_iff_closure_eq]
    change ((Submodule.span ℂ (range (fourier (T:=1)))).topologicalClosure :Set C(Torus1,ℂ))=univ
    rw [span_fourier_closure_eq_top]
    rfl
  obtain ⟨h,hh,hgh⟩:=hDense.exists_dist_lt g hε
  obtain ⟨P,hP,hPe⟩:=fourier_span_realpart_entire R hR h hh 1
  refine ⟨P,hP,?_⟩
  intro ξ
  rw [hPe ξ,one_mul]
  have H:|(h ξ).re-u ξ|=|(h ξ-g ξ).re|:=by simp [g,Complex.sub_re]
  rw [H]
  calc
    _≤‖h ξ-g ξ‖:=Complex.abs_re_le_norm _
    _≤‖h-g‖:=ContinuousMap.norm_coe_le_norm (h-g) ξ
    _<ε:=by rw [←dist_eq_norm,dist_comm];exact hgh
end
end R466
