import R210.ActualRotatingSymbols
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3000000

lemma variation_mul (a b:ℕ→ℂ) {A B:ℝ} (ha:∀ j,‖a j‖≤A) (hb:∀ j,‖b j‖≤B) (n:ℕ):
    variation (fun j=>a j*b j) n≤B*variation a n+A*variation b n:=by
  unfold variation
  rw [mul_sum,mul_sum,←sum_add_distrib]
  exact sum_le_sum (fun j hj=>(norm_prod_diff _ _ _ _).trans
    (add_le_add (by rw [mul_comm];exact mul_le_mul_of_nonneg_right (hb (j+1)) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (ha j) (norm_nonneg _))))

lemma coord_angle_bounds (θ:ℕ→ℝ) (hθ:∀ j,θ j∈Icc 0 (2*Real.pi)) (ξ:Plane) :
    (∀ j,θ j-(frequencyComplex ξ).arg∈Icc (-Real.pi) (4*Real.pi)) ∧
    (∀ j,θ j-(frequencyComplex ξ).arg+Real.pi/2∈Icc (-Real.pi) (4*Real.pi)):=by
  have h1:=Complex.arg_le_pi (frequencyComplex ξ)
  have h2:=Complex.neg_pi_lt_arg (frequencyComplex ξ)
  have hp:=Real.pi_pos
  constructor <;> intro j
  · exact ⟨by linarith [(hθ j).1],by linarith [(hθ j).2]⟩
  · exact ⟨by linarith [(hθ j).1],by linarith [(hθ j).2]⟩

theorem actual_rotate_variation (β γ:Cutoff):
    ∃ C:ℝ,0 < C∧∀ (lam mu u v:ℝ),0 < lam→0 < mu→∀ (H:Bool) (θ:ℕ→ℝ),
      Monotone θ→(∀ j,θ j∈Icc 0 (2*Real.pi))→∀ n ξ,
      ‖rotateWave β γ lam mu (θ 0) u v H ξ‖≤C*(1 + |u| + |v|) ∧
      variation (fun j=>rotateWave β γ lam mu (θ j) u v H ξ) n≤C*(1 + |u| + |v|):=by
  obtain ⟨Rβ,Bβ,Kβ,hRβ,hBβ0,hKβ0,hBβ,hzβ,hKβ⟩:=cutoff_constants β
  obtain ⟨Rγ,Bγ,Kγ,hRγ,hBγ0,hKγ0,hBγ,hzγ,hKγ⟩:=cutoff_constants γ
  let C:=1+11*Bβ*Bγ+10*Rβ*Bγ*(Kβ+2*Real.pi*Bβ)+10*Rγ*Bβ*(Kγ+2*Real.pi*Bγ)
  have hRβ0:0≤Rβ:=by linarith
  have hRγ0:0≤Rγ:=by linarith
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro lam mu u v hlam hmu H θ hθm hθ n ξ
  let a:=fun j=>wave β u (tac (θ j) ξ/lam)
  let b:=fun j=>wave γ v (coord (θ j) ξ/mu)
  let c:=fun j=>if H then R210.hilbertSymbol (coord (θ j) ξ) else 1
  have hab:∀ j,‖a j‖≤Bβ:=fun j=>by rw [show a j=wave β u (tac (θ j) ξ/lam) from rfl,wave_norm];exact hBβ _
  have hbb:∀ j,‖b j‖≤Bγ:=fun j=>by rw [show b j=wave γ v (coord (θ j) ξ/mu) from rfl,wave_norm];exact hBγ _
  have hcb:∀ j,‖c j‖≤1:=by intro j;dsimp [c];split;exact hilbertSymbol_norm_le _;simp
  have hAng:=coord_angle_bounds θ hθ ξ
  have hav:variation a n≤10*Rβ*(Kβ+2*Real.pi * |u| * Bβ):=by
    have X:=wave_cos_variation β hRβ hBβ hzβ hKβ hKβ0 u (‖frequencyComplex ξ‖/lam)
      (by positivity) (fun j=>θ j-(frequencyComplex ξ).arg+Real.pi/2) (by intro i j h;dsimp;linarith [hθm h]) hAng.2 n
    have he:a=(fun j=>wave β u (‖frequencyComplex ξ‖/lam*Real.cos (θ j-(frequencyComplex ξ).arg+Real.pi/2))):=by
      funext j;unfold a;rw [tac_cos,mul_div_right_comm]
    rw [he];exact X
  have hbv:variation b n≤10*Rγ*(Kγ+2*Real.pi * |v| * Bγ):=by
    have X:=wave_cos_variation γ hRγ hBγ hzγ hKγ hKγ0 v (‖frequencyComplex ξ‖/mu)
      (by positivity) (fun j=>θ j-(frequencyComplex ξ).arg) (by intro i j h;dsimp;linarith [hθm h]) hAng.1 n
    have he:b=(fun j=>wave γ v (‖frequencyComplex ξ‖/mu*Real.cos (θ j-(frequencyComplex ξ).arg))):=by
      funext j;unfold b;rw [coord_cos,mul_div_right_comm]
    rw [he];exact X
  have hcv:variation c n≤10:=by
    cases H
    · simp [c,variation]
    · simp only [c,if_pos rfl,coord_cos]
      exact sign_cos_variation _ (norm_nonneg _) _ (by intro i j h;dsimp;linarith [hθm h]) hAng.1 n
  have habv:=variation_mul a b hab hbb n
  have hAB:∀ j,‖a j*b j‖≤Bβ*Bγ:=fun j=>by rw [norm_mul];exact mul_le_mul (hab j) (hbb j) (norm_nonneg _) hBβ0
  have hABcv:=variation_mul (fun j=>a j*b j) c hAB hcb n
  have hh:variation (fun j=>rotateWave β γ lam mu (θ j) u v H ξ) n≤
      Bγ*(10*Rβ*(Kβ+2*Real.pi * |u| * Bβ))+Bβ*(10*Rγ*(Kγ+2*Real.pi * |v| * Bγ))+(Bβ*Bγ)*10:=by
    change variation (fun j=>a j*b j*c j) n≤_
    rw [one_mul] at hABcv
    exact hABcv.trans (add_le_add (habv.trans (add_le_add (mul_le_mul_of_nonneg_left hav hBγ0)
      (mul_le_mul_of_nonneg_left hbv hBβ0))) (mul_le_mul_of_nonneg_left hcv (mul_nonneg hBβ0 hBγ0)))
  let W:=1 + |u| + |v|
  have hW:1≤W:=by dsimp [W];linarith [abs_nonneg u,abs_nonneg v]
  have hW0:0≤W:=by linarith
  have hu:|u|≤W:=by dsimp [W];linarith [abs_nonneg u,abs_nonneg v]
  have hv:|v|≤W:=by dsimp [W];linarith [abs_nonneg u,abs_nonneg v]
  have hβw:Kβ+2*Real.pi * |u| * Bβ≤(Kβ+2*Real.pi*Bβ)*W:=by
    calc
      _ ≤ Kβ*W + (2*Real.pi*Bβ)*W:=add_le_add (by nlinarith) (by
        rw [show 2*Real.pi * |u| * Bβ=2*Real.pi*Bβ * |u| by ring]
        exact mul_le_mul_of_nonneg_left hu (by positivity))
      _= _:=by ring
  have hγw:Kγ+2*Real.pi * |v| * Bγ≤(Kγ+2*Real.pi*Bγ)*W:=by
    calc
      _ ≤ Kγ*W + (2*Real.pi*Bγ)*W:=add_le_add (by nlinarith) (by
        rw [show 2*Real.pi * |v| * Bγ=2*Real.pi*Bγ * |v| by ring]
        exact mul_le_mul_of_nonneg_left hv (by positivity))
      _= _:=by ring
  constructor
  · exact (rotateWave_bound β γ hBβ hBγ lam mu (θ 0) u v H ξ).trans (by
      change Bβ*Bγ≤C*W
      have h0:Bβ*Bγ≤C:=by
        dsimp [C]
        have h1:0≤10*Rβ*Bγ*(Kβ+2*Real.pi*Bβ):=by positivity
        have h2:0≤10*Rγ*Bβ*(Kγ+2*Real.pi*Bγ):=by positivity
        nlinarith [mul_nonneg hBβ0 hBγ0]
      exact h0.trans (by simpa using mul_le_mul_of_nonneg_left hW (show 0≤C by dsimp [C];positivity)))
  · refine hh.trans ?_
    change _≤C*W
    have A:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hβw (show 0≤10*Rβ by positivity)) hBγ0
    have B:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hγw (show 0≤10*Rγ by positivity)) hBβ0
    have D:=mul_le_mul_of_nonneg_left hW (show 0≤10*Bβ*Bγ by positivity)
    dsimp [C]
    nlinarith [mul_nonneg (mul_nonneg hBβ0 hBγ0) hW0]

def rotateSymbol (β γ:Cutoff) (lam mu θ u v:ℝ) (H:Bool):Symbol:=
  ⟨rotateWave β γ lam mu θ u v H,rotateWave_measurable β γ lam mu θ u v H,by
    obtain ⟨Bβ,hβ⟩:=β.compact.exists_bound_of_continuous β.smooth.continuous
    obtain ⟨Bγ,hγ⟩:=γ.compact.exists_bound_of_continuous γ.smooth.continuous
    exact ⟨Bβ*Bγ,rotateWave_bound β γ hβ hγ lam mu θ u v H⟩⟩

/-- Actual rotating/translated localized multipliers L² energy bound for every
finite ordered list in one angular turn. The test g is any actual measurable finite
selector (in particular the finite maximum). -/
theorem actual_rotating_selector (β γ:Cutoff):
  ∃ C:ℝ,0 < C∧∀ (lam mu u v:ℝ),0 < lam→0 < mu→∀ (H:Bool) (θ:ℕ→ℝ),
    Monotone θ→(∀ j,θ j∈Icc 0 (2*Real.pi))→∀ (M:ℕ) (f:L2) (g:Plane→ℝ),
    AEStronglyMeasurable g volume→
    (∀ᵐ x ∂(volume:Measure Plane),∃ j≤M,g x=‖T (rotateSymbol β γ lam mu (θ j) u v H) f x‖)→
    Integrable (fun x=>g x^2)∧(∫ x,g x^2)≤(C*(1 + |u| + |v|)*Real.log (2+(M:ℝ))*‖f‖)^2:=by
  obtain ⟨A,hA,hV⟩:=actual_rotate_variation β γ
  let C:=3*A/Real.log 2
  have hlog:0<Real.log 2:=Real.log_pos (by norm_num)
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro lam mu u v hlam hmu H θ hm hθ M f g hg hchoose
  let L:=Nat.log 2 M+1
  let m:=fun j=>rotateSymbol β γ lam mu (θ j) u v H
  let W:=1 + |u| + |v|
  have W0:0≤W:=by dsimp [W];positivity
  have hm0:∀ ξ,‖m 0 ξ‖≤A*W:=fun ξ=>(hV lam mu u v hlam hmu H θ hm hθ (2^L) ξ).1
  have hTV:∀ ξ,∑ k∈range (2^L),‖m (k+1) ξ-m k ξ‖≤A*W:=fun ξ=>(hV lam mu u v hlam hmu H θ hm hθ (2^L) ξ).2
  have hc:∀ᵐ x ∂(volume:Measure Plane),∃ j < 2^L,g x=‖T (m j) f x‖:=by
    filter_upwards [hchoose] with x hx
    obtain ⟨j,hj,hj'⟩:=hx
    exact ⟨j,hj.trans_lt (Nat.lt_pow_succ_log_self (by norm_num) M),hj'⟩
  obtain ⟨hi,h⟩:=actual_dyadic_max_energy m f L (mul_nonneg hA.le W0) hm0 hTV g hg hc
  refine ⟨hi,h.trans ?_⟩
  have hL:((L:ℝ)+1)≤3*Real.log (2+(M:ℝ))/Real.log 2:=by
    have H:=logDepth_le M
    push_cast at H
    dsimp [L];push_cast;linarith
  apply pow_le_pow_left₀ (by positivity)
  dsimp [C]
  have HH:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL (mul_nonneg hA.le W0)) (norm_nonneg f)
  change ((L:ℝ)+1)*(A*W)*‖f‖≤3*A/Real.log 2*W*Real.log (2+(M:ℝ))*‖f‖
  convert HH using 1 <;> ring

end
end R210.Actual
