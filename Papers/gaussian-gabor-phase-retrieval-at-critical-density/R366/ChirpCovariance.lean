import R366.RealGaussianAtom
import R366.UnitMultiplier
namespace R366
open Set Filter Complex MeasureTheory
open scoped Classical BigOperators Topology ENNReal ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

def chirpPhase (b t:ℝ):ℂ := Complex.exp (Real.pi*I*b*(t:ℂ)^2)
lemma chirpPhase_measurable (b:ℝ):Measurable (chirpPhase b):=by unfold chirpPhase;fun_prop
lemma chirpPhase_norm (b t:ℝ):‖chirpPhase b t‖=1:=by rw [chirpPhase,Complex.norm_exp];simp [mul_re,mul_im,pow_two]
def chirpIso (b:ℝ):SignalL2 ≃ₗᵢ[ℂ] SignalL2 :=
  unitMulIso (chirpPhase_measurable b) (chirpPhase_norm b)
lemma chirpIso_ae (b:ℝ)(f:SignalL2):chirpIso b f=ᵐ[volume] fun t=>chirpPhase b t*f t :=
  unitMulIso_ae _ _ _

lemma chirp_gamma_re (γ:ℂ)(b:ℝ) : (γ-I*b).re=γ.re:=by simp [mul_re]
lemma phase_neg_chirp_norm (b m:ℝ):‖Complex.exp (-Real.pi*I*b*(m:ℂ)^2)‖=1:=by rw [Complex.norm_exp];simp [mul_re,mul_im,pow_two]

theorem chirp_actual_atom (C:ℂ){γ:ℂ}(hγ:0<γ.re)(m n b:ℝ):
    chirpIso b (realGaborAtom C hγ m n) =
      Complex.exp (-Real.pi*I*b*(m:ℂ)^2) •
        realGaborAtom C (γ:=γ-I*b) (by rwa [chirp_gamma_re]) m (n+b*m) := by
  let ω:=Complex.exp (-Real.pi*I*b*(m:ℂ)^2)
  have hγ':0<(γ-I*b).re:=by rwa [chirp_gamma_re]
  apply Lp.ext
  filter_upwards [chirpIso_ae b (realGaborAtom C hγ m n),realGaborAtom_ae C hγ m n,
    realGaborAtom_ae C hγ' m (n+b*m),Lp.coeFn_smul ω (realGaborAtom C hγ' m (n+b*m))] with t h1 h2 h3 h4
  rw [h1,h2,h4]
  change chirpPhase b t*realGaborFunction C γ m n t= ω*realGaborAtom C hγ' m (n+b*m) t
  rw [h3]
  unfold chirpPhase realGaborFunction ω
  -- exact Gaussian quadratic exponent comparison
  calc
    _=C*Complex.exp (Real.pi*I*b*(t:ℂ)^2+2*Real.pi*I*n*t-Real.pi*γ*((t:ℂ)-m)^2):=by
      simp only [sub_eq_add_neg,Complex.exp_add];ring
    _=C*Complex.exp (-Real.pi*I*b*(m:ℂ)^2+2*Real.pi*I*(n+b*m:ℝ)*t-Real.pi*(γ-I*b)*((t:ℂ)-m)^2):=by
      congr 2;push_cast;ring
    _=_:=by simp only [sub_eq_add_neg,Complex.exp_add];ring

end
end R366
