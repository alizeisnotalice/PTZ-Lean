import R210.ActualRotatingVariation
import R210.ActualSpectralSupport
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex Metric
open scoped ENNReal Classical FourierTransform RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

lemma coord_tac_sq (θ:ℝ) (ξ:Plane):coord θ ξ^2+tac θ ξ^2=‖ξ‖^2:=by
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two]
  simp only [Real.norm_eq_abs,sq_abs]
  unfold coord tac
  nlinarith [Real.cos_sq_add_sin_sq θ]

lemma rotate_compact (β γ:Cutoff) {lam mu:ℝ} (hlam:0 < lam) (hmu:0 < mu) (θ u v:ℝ) (H:Bool):
    CompactFrequency (rotateSymbol β γ lam mu θ u v H):=by
  obtain ⟨Rβ,Bβ,Kβ,hRβ,hBβ0,hKβ0,hBβ,hzβ,hKβ⟩:=cutoff_constants β
  obtain ⟨Rγ,Bγ,Kγ,hRγ,hBγ0,hKγ0,hBγ,hzγ,hKγ⟩:=cutoff_constants γ
  have hRβ0:0≤Rβ:=by linarith
  have hRγ0:0≤Rγ:=by linarith
  refine ⟨Rβ*lam+Rγ*mu,?_⟩
  intro ξ h
  have hξ: Rβ*lam+Rγ*mu<‖ξ‖:=by
    have E:ξ∈closedBall (0:Plane) (Rβ*lam+Rγ*mu)↔‖ξ‖≤Rβ*lam+Rγ*mu:=by simp [Metric.mem_closedBall,dist_zero_right]
    exact lt_of_not_ge (fun hh=>h (E.mpr hh))
  change rotateWave β γ lam mu θ u v H ξ=0
  by_cases hβ:Rβ≤|tac θ ξ/lam|
  · unfold rotateWave wave
    rw [hzβ _ hβ];simp
  by_cases hγ:Rγ≤|coord θ ξ/mu|
  · unfold rotateWave wave
    rw [hzγ _ hγ];simp
  have hb:|tac θ ξ|<Rβ*lam:=by have H:=not_le.mp hβ; rw [abs_div,abs_of_pos hlam,div_lt_iff₀ hlam] at H; exact H
  have hc:|coord θ ξ|<Rγ*mu:=by have H:=not_le.mp hγ; rw [abs_div,abs_of_pos hmu,div_lt_iff₀ hmu] at H; exact H
  have hS:‖ξ‖≤ |tac θ ξ| + |coord θ ξ|:=by
    have Q:=coord_tac_sq θ ξ
    have hnn:0≤|tac θ ξ| + |coord θ ξ|:=by positivity
    have hnn':0≤‖ξ‖:=norm_nonneg _
    nlinarith [sq_abs (tac θ ξ),sq_abs (coord θ ξ),mul_nonneg (abs_nonneg (tac θ ξ)) (abs_nonneg (coord θ ξ))]
  linarith

def shift (lam mu θ u v:ℝ):Plane:=(u/lam)•tangent θ+(v/mu)•normal θ

lemma shift_inner (lam mu θ u v:ℝ) (ξ:Plane):
    inner ℝ ξ (shift lam mu θ u v)=u*(tac θ ξ/lam)+v*(coord θ ξ/mu):=by
  rw [shift,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  have ht:inner ℝ ξ (tangent θ)=tac θ ξ:=(real_inner_comm _ _).trans (tangent_inner θ ξ)
  have hn:inner ℝ ξ (normal θ)=coord θ ξ:=(real_inner_comm _ _).trans (normal_inner θ ξ)
  rw [ht,hn]
  ring

lemma rotate_phase_product (β γ:Cutoff) (lam mu θ u v:ℝ) (H:Bool) (ξ:Plane):
    rotateSymbol β γ lam mu θ u v H ξ=
    Complex.exp ((↑(-2*Real.pi*inner ℝ ξ (shift lam mu θ u v)):ℂ)*Complex.I)*
      rotateSymbol β γ lam mu θ 0 0 H ξ:=by
  change rotateWave β γ lam mu θ u v H ξ=_*rotateWave β γ lam mu θ 0 0 H ξ
  unfold rotateWave wave phase
  simp only [mul_zero,zero_mul,Complex.ofReal_zero,Complex.exp_zero,mul_one]
  rw [shift_inner]
  have E: ((↑(-2*Real.pi*(u*(tac θ ξ/lam)+v*(coord θ ξ/mu))):ℂ)*Complex.I)=
      (↑(-2*Real.pi*u*(tac θ ξ/lam)):ℂ)*Complex.I+(↑(-2*Real.pi*v*(coord θ ξ/mu)):ℂ)*Complex.I:=by push_cast;ring
  rw [E,Complex.exp_add];ring

lemma rotate_translation (β γ:Cutoff) (lam mu θ u v:ℝ) (H:Bool) (f:L2) (x:Plane):
    pointwiseT (rotateSymbol β γ lam mu θ u v H) f x=
      pointwiseT (rotateSymbol β γ lam mu θ 0 0 H) f (x-shift lam mu θ u v):=by
  unfold pointwiseT
  rw [inverse_translate]
  congr 1
  funext ξ
  rw [rotate_phase_product β γ lam mu θ u v H ξ]; ring

def finiteMax (g:ℕ→Plane→ℝ):ℕ→Plane→ℝ
  | 0 => g 0
  | n+1 => fun x=>max (finiteMax g n x) (g (n+1) x)

lemma finiteMax_select (g:ℕ→Plane→ℝ) (M:ℕ) (x:Plane):∃ j≤M,finiteMax g M x=g j x:=by
  induction M with
  | zero=>exact ⟨0,le_rfl,rfl⟩
  | succ M ih=>
    obtain ⟨j,hj,he⟩:=ih
    rw [finiteMax]
    by_cases h:g (M+1) x≤finiteMax g M x
    · exact ⟨j,hj.trans (Nat.le_succ M),(max_eq_left h).trans he⟩
    · exact ⟨M+1,le_rfl,max_eq_right (le_of_not_ge h)⟩

lemma finiteMax_ge (g:ℕ→Plane→ℝ) {M j:ℕ} (hj:j≤M) (x:Plane):g j x≤finiteMax g M x:=by
  induction M with
  | zero=>
    have hj0:j=0:=by omega
    subst j
    exact le_rfl
  | succ M ih=>
    rw [finiteMax]
    by_cases h:j≤M
    · exact (ih h).trans (le_max_left _ _)
    · have he:j=M+1:=by omega
      subst j
      exact le_max_right _ _

lemma finiteMax_continuous (g:ℕ→Plane→ℝ) (hg:∀ j,Continuous (g j)) (M:ℕ):Continuous (finiteMax g M):=by
  induction M with
  | zero=>exact hg 0
  | succ M ih=>exact ih.max (hg (M+1))

def translatedMax (β γ:Cutoff) (lam mu u v:ℝ) (H:Bool) (θ:ℕ→ℝ) (f:L2) (M:ℕ) (x:Plane):ℝ:=
  finiteMax (fun j x=>‖pointwiseT (rotateSymbol β γ lam mu (θ j) 0 0 H) f (x-shift lam mu (θ j) u v)‖) M x

lemma translatedMax_continuous (β γ:Cutoff) {lam mu:ℝ} (hlam:0 < lam) (hmu:0 < mu)
    (u v:ℝ) (H:Bool) (θ:ℕ→ℝ) (f:L2) (M:ℕ):
    Continuous (translatedMax β γ lam mu u v H θ f M):=by
  unfold translatedMax
  apply finiteMax_continuous
  intro j
  exact ((pointwiseT_continuous _ (rotate_compact β γ hlam hmu (θ j) 0 0 H) f).comp
    (continuous_id.sub continuous_const)).norm

/-- Lemma 2.1, first inequality on the actual completed Fourier L² space,
including its genuine spatial translations. The list M+1 is indexed 0,...,M. -/
theorem actual_rotating_max (β γ:Cutoff):
    ∃ C:ℝ,0 < C∧∀ (lam mu u v:ℝ),0 < lam→0 < mu→∀ H (θ:ℕ→ℝ),
    Monotone θ→(∀ j,θ j∈Icc 0 (2*Real.pi))→∀ M (f:L2),
    Integrable (fun x=>translatedMax β γ lam mu u v H θ f M x^2)∧
      (∫ x,translatedMax β γ lam mu u v H θ f M x^2)≤
        (C*(1 + |u| + |v|)*Real.log (2+(M:ℝ))*‖f‖)^2:=by
  obtain ⟨C,hC,h⟩:=actual_rotating_selector β γ
  refine ⟨C,hC,?_⟩
  intro lam mu u v hlam hmu H θ hm hθ M f
  apply h lam mu u v hlam hmu H θ hm hθ M f _ (translatedMax_continuous β γ hlam hmu u v H θ f M).aestronglyMeasurable
  have hAE:∀ᵐ x ∂(volume:Measure Plane),∀ j,
      pointwiseT (rotateSymbol β γ lam mu (θ j) u v H) f x=T (rotateSymbol β γ lam mu (θ j) u v H) f x:=by
    rw [ae_all_iff]
    intro j
    exact pointwiseT_ae _ (rotate_compact β γ hlam hmu (θ j) u v H) f
  filter_upwards [hAE] with x hx
  obtain ⟨j,hj,he⟩:=finiteMax_select (fun j x=>‖pointwiseT (rotateSymbol β γ lam mu (θ j) 0 0 H) f (x-shift lam mu (θ j) u v)‖) M x
  refine ⟨j,hj,?_⟩
  change finiteMax _ M x=_
  rw [he,←rotate_translation,hx j]

end
end R210.Actual
