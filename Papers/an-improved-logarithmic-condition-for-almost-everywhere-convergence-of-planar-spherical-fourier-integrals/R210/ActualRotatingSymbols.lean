import R210.ActualVariation
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

def normal (θ:ℝ):Plane := !₂[Real.cos θ,Real.sin θ]
def tangent (θ:ℝ):Plane := !₂[-Real.sin θ,Real.cos θ]
def coord (θ:ℝ) (ξ:Plane):ℝ:=ξ 0*Real.cos θ+ξ 1*Real.sin θ
def tac (θ:ℝ) (ξ:Plane):ℝ:= -(ξ 0)*Real.sin θ+ξ 1*Real.cos θ

lemma normal_inner (θ:ℝ) (ξ:Plane):inner ℝ (normal θ) ξ=coord θ ξ:=by
  simp [normal,coord,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_two]
lemma tangent_inner (θ:ℝ) (ξ:Plane):inner ℝ (tangent θ) ξ=tac θ ξ:=by
  simp [tangent,tac,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_two]

lemma coord_continuous (θ:ℝ):Continuous (coord θ):=by unfold coord;fun_prop
lemma tac_continuous (θ:ℝ):Continuous (tac θ):=by unfold tac;fun_prop

def frequencyComplex (ξ:Plane):ℂ:=⟨ξ 0,ξ 1⟩
lemma coord_cos (θ:ℝ) (ξ:Plane):
    coord θ ξ=‖frequencyComplex ξ‖*Real.cos (θ-(frequencyComplex ξ).arg):=by
  have h0:=Complex.norm_mul_cos_arg (frequencyComplex ξ)
  have h1:=Complex.norm_mul_sin_arg (frequencyComplex ξ)
  change ‖frequencyComplex ξ‖*Real.cos (frequencyComplex ξ).arg=ξ 0 at h0
  change ‖frequencyComplex ξ‖*Real.sin (frequencyComplex ξ).arg=ξ 1 at h1
  unfold coord
  rw [←h0,←h1,Real.cos_sub];ring

lemma tac_cos (θ:ℝ) (ξ:Plane):
    tac θ ξ=‖frequencyComplex ξ‖*Real.cos (θ-(frequencyComplex ξ).arg+Real.pi/2):=by
  have h0:=Complex.norm_mul_cos_arg (frequencyComplex ξ)
  have h1:=Complex.norm_mul_sin_arg (frequencyComplex ξ)
  change ‖frequencyComplex ξ‖*Real.cos (frequencyComplex ξ).arg=ξ 0 at h0
  change ‖frequencyComplex ξ‖*Real.sin (frequencyComplex ξ).arg=ξ 1 at h1
  unfold tac
  rw [←h0,←h1,Real.cos_add_pi_div_two,Real.sin_sub];ring

structure Cutoff where
  fn : ℝ→ℝ
  smooth : ContDiff ℝ 1 fn
  compact : HasCompactSupport fn
instance : CoeFun Cutoff (fun _=>ℝ→ℝ):=⟨Cutoff.fn⟩

def phase (u x:ℝ):ℂ:=Complex.exp ((↑(-2*Real.pi*u*x):ℂ)*Complex.I)
lemma phase_norm (u x:ℝ):‖phase u x‖=1:=by rw [phase,Complex.norm_exp];simp

lemma phase_derivative (u x:ℝ):HasDerivAt (phase u) (phase u x*(↑(-2*Real.pi*u):ℂ)*Complex.I) x:=by
  have h:HasDerivAt (fun t:ℝ=>-2*Real.pi*u*t) (-2*Real.pi*u) x:=by
    convert (hasDerivAt_id x).const_mul (-2*Real.pi*u) using 1;ring
  have H:HasDerivAt (fun t:ℝ=>(↑(-2*Real.pi*u*t):ℂ)*Complex.I) ((↑(-2*Real.pi*u):ℂ)*Complex.I) x:=h.ofReal_comp.mul_const _
  convert H.cexp using 1
  simp [phase];ring

lemma phase_diff (u x y:ℝ):‖phase u x-phase u y‖≤2*Real.pi*|u| * ‖x-y‖:=by
  have D:∀ z∈(univ:Set ℝ),HasDerivWithinAt (phase u) (phase u z*(↑(-2*Real.pi*u):ℂ)*Complex.I) univ z:=
    fun z _=>(phase_derivative u z).hasDerivWithinAt
  have B:∀ z∈(univ:Set ℝ),‖phase u z*(↑(-2*Real.pi*u):ℂ)*Complex.I‖≤2*Real.pi*|u|:=by
    intro z hz
    rw [norm_mul,norm_mul,phase_norm,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_mul]
    simp [abs_of_pos Real.pi_pos]
  exact convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le D B (mem_univ _) (mem_univ _)

def wave (b:Cutoff) (u x:ℝ):ℂ:=(b x:ℂ)*phase u x
lemma wave_norm (b:Cutoff) (u x:ℝ):‖wave b u x‖=‖b x‖:=by simp [wave,norm_mul,phase_norm]

lemma norm_prod_diff (a b c d:ℂ):
    ‖a*b-c*d‖≤‖a-c‖*‖b‖+‖c‖*‖b-d‖:=by
  have h:a*b-c*d=(a-c)*b+c*(b-d):=by ring
  rw [h];exact (norm_add_le _ _).trans_eq (by simp [norm_mul])

lemma cutoff_constants (b:Cutoff):∃ R B K:ℝ,1≤R∧0≤B∧0≤K∧
    (∀ x,‖b x‖≤B)∧(∀ x, R≤|x|→b x=0)∧
    (∀ x y,‖b x-b y‖≤K*‖x-y‖):=by
  obtain ⟨B,hB⟩:=b.compact.exists_bound_of_continuous b.smooth.continuous
  obtain ⟨K,hK⟩:=b.smooth.lipschitzWith_of_hasCompactSupport b.compact le_rfl
  obtain ⟨r,hr⟩:=b.compact.isCompact.isBounded.subset_closedBall (0:ℝ)
  let R:=max r 0+1
  refine ⟨R,B,K,by dsimp [R];linarith [le_max_right r 0],(norm_nonneg _).trans (hB 0),K.coe_nonneg,hB,?_,fun x y=>hK.norm_sub_le x y⟩
  intro x hx
  apply Function.notMem_support.mp
  intro h
  have H:=hr (subset_tsupport _ h)
  rw [Metric.mem_closedBall,Real.dist_eq,sub_zero] at H
  dsimp [R] at hx
  linarith [le_max_left r 0]

lemma wave_clip (b:Cutoff) {R:ℝ} (hR:1≤R) (h:∀ x,R≤|x|→b x=0) (u x:ℝ) :
    wave b u x=wave b u (clip (-R) R x):=by
  by_cases hl:x≤-R
  · rw [clip_below hl,wave,wave,h x (by rw [abs_of_nonpos (by linarith)];linarith),h (-R) (by rw [abs_neg,abs_of_nonneg (by linarith)])];simp
  by_cases hu:R≤x
  · rw [clip_above (by linarith) hu,wave,wave,h x (by rw [abs_of_nonneg (by linarith)];linarith),h R (by rw [abs_of_nonneg (by linarith)])];simp
  · rw [clip_of_mem ⟨by linarith,by linarith⟩]

lemma wave_diff (b:Cutoff) {B K:ℝ} (hB:∀ x,‖b x‖≤B)
    (hK:∀ x y,‖b x-b y‖≤K*‖x-y‖) (u x y:ℝ):
    ‖wave b u x-wave b u y‖≤(K+2*Real.pi*|u| * B)*‖x-y‖:=by
  have H:=norm_prod_diff (↑(b x):ℂ) (phase u x) (↑(b y):ℂ) (phase u y)
  simp only [←Complex.ofReal_sub,Complex.norm_real,phase_norm,mul_one] at H
  have H1:=hK x y
  have H2:=mul_le_mul (hB y) (phase_diff u x y) (norm_nonneg _) ((norm_nonneg _).trans (hB y))
  unfold wave
  calc
    _ ≤ _:=H
    _ ≤ K*‖x-y‖ + B*(2*Real.pi*|u| * ‖x-y‖):=add_le_add H1 H2
    _ = _:=by ring

theorem wave_cos_variation (b:Cutoff) {R B K:ℝ} (hR:1≤R)
    (hB:∀ x,‖b x‖≤B) (hz:∀ x,R≤|x|→b x=0)
    (hK:∀ x y,‖b x-b y‖≤K*‖x-y‖) (hK0:0≤K)
    (u A:ℝ) (hA:0≤A) (t:ℕ→ℝ) (htm:Monotone t) (ht:∀ j,t j∈Icc (-Real.pi) (4*Real.pi)) (n:ℕ):
    variation (fun j=>wave b u (A*Real.cos (t j))) n≤10*R*(K+2*Real.pi*|u| * B):=by
  have h:=cosine_monotone_observable_variation (clip (-R) R) A (-R) R hA (clip_monotone _ _)
    (fun x=>(clip_mem (by linarith:-R≤R) x).1)
    (fun x=>(clip_mem (by linarith:-R≤R) x).2) t htm ht n
  let C:=K+2*Real.pi*|u| * B
  have hB0:0≤B:=(norm_nonneg _).trans (hB 0)
  have hC:0≤C:=by dsimp [C]; positivity
  have H:variation (fun j=>wave b u (A*Real.cos (t j))) n≤
      C*variation (fun j=>clip (-R) R (A*Real.cos (t j))) n:=by
    unfold variation
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    dsimp only
    rw [wave_clip b hR hz u (A*Real.cos (t (j+1))),wave_clip b hR hz u (A*Real.cos (t j))]
    exact wave_diff b hB hK u _ _
  calc
    _ ≤ C*(5*(R-(-R))):=H.trans (mul_le_mul_of_nonneg_left h hC)
    _ = _:=by dsimp [C];ring

lemma sign_mono : Monotone R210.realSign:=by
  intro x y h
  unfold R210.realSign
  split_ifs <;> linarith

lemma sign_measurable : Measurable R210.realSign:=by
  unfold R210.realSign
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
    (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const)

lemma sign_cos_variation (A:ℝ) (hA:0≤A) (t:ℕ→ℝ) (htm:Monotone t)
    (ht:∀ j,t j∈Icc (-Real.pi) (4*Real.pi)) (n:ℕ):
    variation (fun j=>R210.hilbertSymbol (A*Real.cos (t j))) n≤10:=by
  have H:=cosine_monotone_observable_variation R210.realSign A (-1) 1 hA sign_mono
    (fun x=>(abs_le.mp (R210.abs_realSign_le_one x)).1)
    (fun x=>(abs_le.mp (R210.abs_realSign_le_one x)).2) t htm ht n
  have E:variation (fun j=>R210.hilbertSymbol (A*Real.cos (t j))) n=
      variation (fun j=>R210.realSign (A*Real.cos (t j))) n:=by
    unfold variation
    apply sum_congr rfl
    intro j hj
    unfold R210.hilbertSymbol
    rw [←mul_sub,←Complex.ofReal_sub,norm_mul,Complex.norm_real,norm_neg,Complex.norm_I,one_mul]
  rw [E]; norm_num at H;exact H

lemma wave_measurable (b:Cutoff) (u:ℝ):Measurable (wave b u):=by
  unfold wave phase
  exact (Complex.continuous_ofReal.comp b.smooth.continuous).measurable.mul (by fun_prop)

def rotateWave (β γ:Cutoff) (lam mu θ u v:ℝ) (H:Bool) (ξ:Plane):ℂ:=
  wave β u (tac θ ξ/lam)*wave γ v (coord θ ξ/mu)*
    (if H then R210.hilbertSymbol (coord θ ξ) else 1)

lemma rotateWave_measurable (β γ:Cutoff) (lam mu θ u v:ℝ) (H:Bool):
    Measurable (rotateWave β γ lam mu θ u v H):=by
  unfold rotateWave
  apply Measurable.mul ((wave_measurable β u).comp ((tac_continuous θ).measurable.div_const lam) |>.mul
    ((wave_measurable γ v).comp ((coord_continuous θ).measurable.div_const mu)))
  split
  · exact measurable_const.mul (Complex.measurable_ofReal.comp (sign_measurable.comp (coord_continuous θ).measurable))
  · exact measurable_const

lemma hilbertSymbol_norm_le (x:ℝ):‖R210.hilbertSymbol x‖≤1:=by
  simpa [R210.hilbertSymbol,norm_mul,Complex.norm_real,Real.norm_eq_abs] using R210.abs_realSign_le_one x

lemma rotateWave_bound (β γ:Cutoff) {Bβ Bγ:ℝ} (hβ:∀ x,‖β x‖≤Bβ) (hγ:∀ x,‖γ x‖≤Bγ)
    (lam mu θ u v:ℝ) (H:Bool) (ξ:Plane):‖rotateWave β γ lam mu θ u v H ξ‖≤Bβ*Bγ:=by
  unfold rotateWave
  rw [norm_mul,norm_mul,wave_norm,wave_norm]
  have H0:‖(if H then R210.hilbertSymbol (coord θ ξ) else 1 :ℂ)‖≤1:=by split; exact hilbertSymbol_norm_le _;simp
  have h0:=mul_le_mul (hβ (tac θ ξ/lam)) (hγ (coord θ ξ/mu)) (norm_nonneg _) ((norm_nonneg _).trans (hβ 0))
  have hβ0:0≤Bβ:=(norm_nonneg _).trans (hβ 0)
  have hγ0:0≤Bγ:=(norm_nonneg _).trans (hγ 0)
  exact (mul_le_mul h0 H0 (norm_nonneg _) (mul_nonneg hβ0 hγ0)).trans_eq (mul_one _)

end
end R210.Actual
