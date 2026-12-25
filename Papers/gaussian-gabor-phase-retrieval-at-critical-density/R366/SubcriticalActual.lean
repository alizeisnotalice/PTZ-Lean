import R366.GaussianPolynomial
import R366.CoherentGaussian
import R366.PolynomialPhase
import R366.WeakUniquenessCategory
namespace R366
open Set Filter Complex MeasureTheory Polynomial
open scoped Classical Topology ENNReal ComplexConjugate
noncomputable section
set_option maxHeartbeats 600000

def complexLatticeAtom (p τ:ℂ)(k:Z2):SignalL2:=
  realGaborAtom 1 one_gamma_positive (p*latticePoint τ k).re (-(p*latticePoint τ k).im)
def complexLatticeSamples (p τ:ℂ):SignalL2→Z2→ℂ:=atomSample (complexLatticeAtom p τ)
def latticeGaussGrowth (p:ℂ):ℝ:=Real.pi/2*‖p‖^2
def latticeEntire (p:ℂ)(f:SignalL2)(w:ℂ):ℂ:=actualBargmann f (p*w)

lemma latticeGaussGrowth_nonneg (p:ℂ):0≤latticeGaussGrowth p:=by unfold latticeGaussGrowth;positivity
lemma latticeEntire_entire (p:ℂ)(f:SignalL2):Differentiable ℂ (latticeEntire p f):=
  (actualBargmann_entire f).comp (by fun_prop)

lemma latticeEntire_growth (p:ℂ)(f:SignalL2):∀ w,‖latticeEntire p f w‖≤
    (‖realGaborAtom 1 one_gamma_positive 0 0‖*‖f‖)*Real.exp (latticeGaussGrowth p*‖w‖^2):=by
  intro w
  have H:=bargmann_growth_bound f (p*w)
  unfold latticeEntire latticeGaussGrowth
  simpa [norm_mul,mul_pow,mul_assoc] using H

lemma latticeEntire_finite (p:ℂ)(f:SignalL2):finiteGrowth (latticeGaussGrowth p) (latticeEntire p f):=by
  refine ⟨‖realGaborAtom 1 one_gamma_positive 0 0‖*‖f‖,?_⟩
  rintro _ ⟨w,rfl⟩
  unfold weightedValue
  calc
    _≤ (‖realGaborAtom 1 one_gamma_positive 0 0‖*‖f‖)*Real.exp (latticeGaussGrowth p*‖w‖^2)*Real.exp (-latticeGaussGrowth p*‖w‖^2):=
      mul_le_mul_of_nonneg_right (latticeEntire_growth p f w) (Real.exp_pos _).le
    _=_:=by rw [mul_assoc,←Real.exp_add,show latticeGaussGrowth p*‖w‖^2+-latticeGaussGrowth p*‖w‖^2=0 by ring,Real.exp_zero,mul_one]

lemma latticeSample_magnitude (p τ:ℂ)(f:SignalL2)(k:Z2):
    ‖complexLatticeSamples p τ f k‖=weightedValue (latticeGaussGrowth p) (latticeEntire p f) (latticePoint τ k):=by
  unfold complexLatticeSamples atomSample complexLatticeAtom weightedValue latticeEntire latticeGaussGrowth
  rw [←bargmann_sample_magnitude f (p*latticePoint τ k),norm_mul,mul_pow]
  ring_nf

lemma latticeEntire_zero_signal {p:ℂ}(hp:p≠0){f:SignalL2}(h:∀w,latticeEntire p f w=0):f=0:=by
  apply actualBargmann_zero_injective
  intro z
  have H:=h (z/p)
  unfold latticeEntire at H
  rw [show p*(z/p)=z by field_simp] at H
  exact H

theorem complexLatticeSamples_injective {p τ:ℂ}(hp:p≠0)(hτ:0<τ.im)(hA:latticeGaussGrowth p<latticeWeight τ):
    Function.Injective (complexLatticeSamples p τ):=by
  intro f g hfg
  apply sub_eq_zero.mp
  apply latticeEntire_zero_signal hp
  apply lattice_growth_uniqueness hτ (latticeEntire_entire p (f-g)) (C:=‖realGaborAtom 1 one_gamma_positive 0 0‖*‖f-g‖)
    (by positivity) hA (latticeEntire_growth p (f-g))
  intro m n
  let k:Z2:=(m,n)
  have h:complexLatticeSamples p τ (f-g) k=0:=by
    unfold complexLatticeSamples atomSample
    rw[inner_sub_right]
    exact sub_eq_zero.mpr (congrFun hfg k)
  have H:=latticeSample_magnitude p τ (f-g) k
  rw[h,norm_zero] at H
  change latticeEntire p (f-g) ((m:ℂ)+(n:ℂ)*τ)=0
  apply norm_eq_zero.mp
  exact (mul_eq_zero.mp H.symm).resolve_right (Real.exp_ne_zero _)

theorem complexLattice_monomial_unique {p τ:ℂ}(hp:p≠0)(hτ:0<τ.im)(hA:latticeGaussGrowth p<latticeWeight τ)
    {f:SignalL2}(hf:f∈Submodule.span ℂ (range gaussianMonomial)):
    f∈uniquenessSet (complexLatticeSamples p τ):=by
  intro g hg
  obtain ⟨P,hP⟩:=span_Bargmann_polynomial hf
  let Q:=P.comp (Polynomial.C p*Polynomial.X)
  have hQE:∀w,latticeEntire p f w=Q.eval w:=by
    intro w; simp [latticeEntire,hP,Q,Polynomial.eval_comp]
  have hN:∀m n:ℤ,‖Q.eval ((m:ℂ)+(n:ℂ)*τ)‖=‖latticeEntire p g ((m:ℂ)+(n:ℂ)*τ)‖:=by
    intro m n
    have H:=hg (m,n)
    rw [latticeSample_magnitude,latticeSample_magnitude] at H
    unfold weightedValue latticePoint at H
    rw [←hQE]
    exact (mul_right_cancel₀ (Real.exp_ne_zero _) H).symm
  obtain ⟨ω,hω,h⟩:=polynomial_entire_lattice_unique hτ (latticeGaussGrowth_nonneg p) hA Q
    (latticeEntire_entire p g) (latticeEntire_finite p g) hN
  refine ⟨ω,hω,actualBargmann_injective ?_⟩
  funext z
  have H:=h (z/p)
  rw[←hQE,latticeEntire,latticeEntire,show p*(z/p)=z by field_simp] at H
  rwa [bargmann_smul]

theorem complexLattice_unique_dense_Gdelta {p τ:ℂ}(hp:p≠0)(hτ:0<τ.im)(hA:latticeGaussGrowth p<latticeWeight τ):
    Dense (uniquenessSet (complexLatticeSamples p τ)) ∧ IsGδ (uniquenessSet (complexLatticeSamples p τ)) :=by
  refine ⟨gaussianMonomial_dense.mono (fun f hf=>complexLattice_monomial_unique hp hτ hA hf),?_⟩
  exact injective_atom_unique_Gdelta (complexLatticeAtom p τ) (complexLatticeSamples_injective hp hτ hA)

end
end R366
