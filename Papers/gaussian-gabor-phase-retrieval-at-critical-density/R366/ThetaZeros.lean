import R366.ThetaRatio
import R366.ThetaNonzero
namespace R366
open Set Filter Complex
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 2200000

theorem theta_eq_product {τ:ℂ} (hτ:0<τ.im):
    ∃ c:ℂ,c≠0 ∧ ∀ w,theta τ w=c*thetaP τ w := by
  obtain ⟨c,hc⟩:=theta_product_constant hτ
  refine ⟨c,?_,hc⟩
  obtain ⟨w,hw⟩:=theta_not_identically_zero hτ
  intro hz
  apply hw
  rw [hc,hz,zero_mul]

theorem theta_zero_iff {τ w:ℂ} (hτ:0<τ.im):
    theta τ w=0 ↔ ∃ m n:ℤ,w=(1+τ)/2+(m:ℂ)+(n:ℂ)*τ := by
  obtain ⟨c,hc,hEq⟩:=theta_eq_product hτ
  constructor
  · intro H
    rw [hEq] at H
    exact thetaP_zero_to_lattice hτ ((mul_eq_zero.mp H).resolve_left hc)
  · rintro ⟨m,n,rfl⟩
    exact theta_zero_add_int_tau τ _ (theta_zero_add_int τ _ (theta_half_period_eq_zero τ) m) n

theorem theta_simple_zero {τ w:ℂ} (hτ:0<τ.im) (h:theta τ w=0):
    deriv (theta τ) w≠0 := by
  obtain ⟨c,hc,hEq⟩:=theta_eq_product hτ
  have hp:thetaP τ w=0:=by rw [hEq] at h;exact (mul_eq_zero.mp h).resolve_left hc
  rw [show theta τ=fun z=>c*thetaP τ z from funext hEq]
  have hd:=((thetaP_entire hτ w).hasDerivAt.const_mul c).deriv
  rw [hd]
  exact mul_ne_zero hc (thetaP_simple hτ hp)

def zakW (τ z:ℂ):ℂ := z.im-τ*z.re

def zakStar : ℂ := (1:ℂ)/2+I/2

def zakSquare : Set ℂ := {z|z.re∈Icc 0 1 ∧ z.im∈Icc 0 1}

lemma zakStar_coords : zakStar.re=1/2 ∧ zakStar.im=1/2 := by
  constructor <;> norm_num [zakStar,div_re,div_im,Complex.normSq]

lemma zakSquare_compact:IsCompact zakSquare := by
  have hc:IsClosed zakSquare:= (isClosed_Icc.preimage Complex.continuous_re).inter (isClosed_Icc.preimage Complex.continuous_im)
  apply Metric.isCompact_of_isClosed_isBounded hc
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨2,fun z hz=>?_⟩
  change z.re∈Icc 0 1 ∧ z.im∈Icc 0 1 at hz
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (by rw [abs_of_nonneg hz.1.1,abs_of_nonneg hz.2.1];linarith [hz.1.2,hz.2.2])

lemma zakW_continuous (τ:ℂ):Continuous (zakW τ) := by unfold zakW;fun_prop

lemma zakW_star (τ:ℂ):zakW τ zakStar=(1-τ)/2 := by
  unfold zakW
  rcases zakStar_coords with ⟨h1,h2⟩
  rw [h1,h2]
  push_cast
  ring

lemma theta_zakStar_zero (τ:ℂ):theta τ (zakW τ zakStar)=0 := by
  rw [zakW_star]
  have H:=theta_zero_add_int_tau τ ((1+τ)/2) (theta_half_period_eq_zero τ) (-1)
  convert H using 1 <;> push_cast <;> ring

/-- Exactly one zero on the entire closed unit square. -/
theorem theta_zak_zero_iff {τ z:ℂ} (hτ:0<τ.im) (hz:z∈zakSquare):
    theta τ (zakW τ z)=0 ↔ z=zakStar := by
  constructor
  · intro H
    obtain ⟨m,n,hmn⟩:=(theta_zero_iff hτ).mp H
    have hi:=congrArg im hmn
    have hr:=congrArg re hmn
    simp [zakW,sub_im,mul_im,div_im,Complex.normSq] at hi
    simp [zakW,sub_re,mul_re,div_re,Complex.normSq] at hr
    have hi':z.re= -(1/2+(n:ℝ)) := by
      apply mul_left_cancel₀ (ne_of_gt hτ)
      linear_combination -hi
    have hni: (-1:ℤ)=n:=by
      change z.re∈Icc 0 1 ∧ z.im∈Icc 0 1 at hz
      have H1:(n:ℝ)≥ -1.5:=by linarith [hz.1.2]
      have H2:(n:ℝ)≤ -0.5:=by linarith [hz.1.1]
      have H1':(-2:ℤ)<n:=by exact_mod_cast (show (-2:ℝ)<n by linarith)
      have H2':n<0:=by exact_mod_cast (show (n:ℝ)<0 by linarith)
      omega
    rw [←hni] at hi' hr
    norm_num at hi' hr
    have hri:z.im=1/2+(m:ℝ):=by rw [hi'] at hr;linarith
    have hmi:m=0:=by
      change z.re∈Icc 0 1 ∧ z.im∈Icc 0 1 at hz
      have H1:(-1:ℝ) < m:=by linarith [hz.2.1]
      have H2:(m:ℝ)<1:=by linarith [hz.2.2]
      have H1':(-1:ℤ) < m:=by exact_mod_cast H1
      have H2':m < 1:=by exact_mod_cast H2
      omega
    rw [hmi] at hri
    norm_num at hri
    apply Complex.ext
    · exact hi'.trans zakStar_coords.1.symm
    · exact hri.trans zakStar_coords.2.symm
  · rintro rfl;exact theta_zakStar_zero τ

end
end R366
