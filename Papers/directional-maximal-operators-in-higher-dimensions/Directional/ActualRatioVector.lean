import Directional.RatioActSquare
import Directional.ActualSchwartzLpDensity
import Mathlib.Analysis.NormedSpace.OperatorNorm.Completeness
namespace Directional
open MeasureTheory Set Filter Real Finset Complex R324
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000
variable {n:ℕ}

lemma fourier_add_actual {f g:DSpace n→ℂ}(hf:Integrable f)(hg:Integrable g):
    𝓕 (f+g)=𝓕 f+𝓕 g:=
  VectorFourier.fourierIntegral_add Real.continuous_fourierChar continuous_inner hf hg
lemma fourier_smul_actual (f:DSpace n→ℂ)(c:ℂ):𝓕 (c•f)=c•𝓕 f:=
  VectorFourier.fourierIntegral_const_smul _ _ _ f c
lemma ifourier_add_actual {f g:DSpace n→ℂ}(hf:Integrable f)(hg:Integrable g):
    𝓕⁻ (f+g)=𝓕⁻ f+𝓕⁻ g:=by
  funext x
  simp only [Real.fourierIntegralInv_eq_fourierIntegral_neg,fourier_add_actual hf hg,Pi.add_apply]
lemma ifourier_smul_actual (f:DSpace n→ℂ)(c:ℂ):
    𝓕⁻ (c•f)=c•𝓕⁻ f:=by
  funext x
  simp only [Real.fourierIntegralInv_eq_fourierIntegral_neg,fourier_smul_actual,Pi.smul_apply]
lemma ratioAct_add_schwartz (Γ:Finset (CoordinatePair (n+1)))(l:Γ→ℤ)
    (f g:SchwartzMap (DSpace n) ℂ):
    ratioAct Γ l (f+g)=ratioAct Γ l f+ratioAct Γ l g:=by
  unfold ratioAct
  change 𝓕⁻ (fun ξ=>ratioProduct (Nat.succ_pos n) Γ l ξ * 𝓕 ((f:DSpace n→ℂ)+(g:DSpace n→ℂ)) ξ)=_
  rw [fourier_add_actual f.integrable g.integrable]
  have he:(fun ξ=>ratioProduct (Nat.succ_pos n) Γ l ξ * (𝓕 (f:DSpace n→ℂ)+𝓕 (g:DSpace n→ℂ)) ξ)=
      (fun ξ=>ratioProduct (Nat.succ_pos n) Γ l ξ * 𝓕 (f:DSpace n→ℂ) ξ)+
      (fun ξ=>ratioProduct (Nat.succ_pos n) Γ l ξ * 𝓕 (g:DSpace n→ℂ) ξ):=by
    funext ξ; simp only [Pi.add_apply,mul_add]
  rw [he,ifourier_add_actual (ratioAct_freq_integrable Γ l f.integrable (schwartz_fourier_integrable f))
    (ratioAct_freq_integrable Γ l g.integrable (schwartz_fourier_integrable g))]
lemma ratioAct_smul_schwartz (Γ:Finset (CoordinatePair (n+1)))(l:Γ→ℤ)
    (f:SchwartzMap (DSpace n) ℂ)(c:ℂ):
    ratioAct Γ l (c•f)=c•ratioAct Γ l f:=by
  unfold ratioAct
  change 𝓕⁻ (fun ξ=>ratioProduct (Nat.succ_pos n) Γ l ξ * 𝓕 (c•(f:DSpace n→ℂ)) ξ)=_
  rw [fourier_smul_actual]
  have he:(fun ξ=>ratioProduct (Nat.succ_pos n) Γ l ξ*(c•𝓕 (f:DSpace n→ℂ)) ξ)=
      c•(fun ξ=>ratioProduct (Nat.succ_pos n) Γ l ξ*𝓕 (f:DSpace n→ℂ) ξ):=by
    funext ξ; simp only [Pi.smul_apply,smul_eq_mul];ring
  rw [he,ifourier_smul_actual]

/-- The actual whole J-vector of multiplier values, with its square
function norm exactly the Euclidean Hilbert norm at every point. -/
def ratioVector (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))
    (f:SchwartzMap (DSpace n) ℂ)(x:DSpace n):EuclideanSpace ℂ J:=
  fun l=>ratioAct Γ l.val f x
lemma ratioVector_continuous (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))
    (f:SchwartzMap (DSpace n) ℂ):Continuous (ratioVector Γ J f):=by
  exact (PiLp.continuous_equiv_symm 2 (fun _:J=>ℂ)).comp
    (continuous_pi fun l=>ratioAct_continuous Γ l.val f.integrable (schwartz_fourier_integrable f))
lemma ratioVector_add (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))
    (f g:SchwartzMap (DSpace n) ℂ):
    ratioVector Γ J (f+g)=ratioVector Γ J f+ratioVector Γ J g:=by
  funext x
  ext l
  exact congrFun (ratioAct_add_schwartz Γ l.val f g) x
lemma ratioVector_smul (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))
    (f:SchwartzMap (DSpace n) ℂ)(c:ℂ):
    ratioVector Γ J (c•f)=c•ratioVector Γ J f:=by
  funext x
  ext l
  exact congrFun (ratioAct_smul_schwartz Γ l.val f c) x
lemma ratioVector_power (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))
    (f:SchwartzMap (DSpace n) ℂ)(x:DSpace n)(p:ℝ):
    ‖ratioVector Γ J f x‖ₑ^p=(∑l:J,ENNReal.ofReal (‖ratioAct Γ l f x‖^2))^(p/2):=by
  have he:‖ratioVector Γ J f x‖ₑ^2=∑l:J,ENNReal.ofReal (‖ratioAct Γ l f x‖^2):=by
    rw [←ofReal_norm_eq_enorm,←ENNReal.ofReal_pow (norm_nonneg _) 2,PiLp.norm_sq_eq_of_L2]
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _)]
    rfl
  rw [←he,←ENNReal.rpow_natCast,←ENNReal.rpow_mul]
  congr 1
  push_cast
  ring

lemma ratioVector_energy (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))
    (f:SchwartzMap (DSpace n) ℂ){p:ℝ}(hp:1<p):
    (∫⁻x,‖ratioVector Γ J f x‖ₑ^p)≤actualRatioC Γ p*(∫⁻x,‖f x‖ₑ^p):=by
  obtain ⟨M,hM,hBound⟩:=f.decay 0 0
  have hB:∀x,‖f x‖≤M:=by intro x;simpa using hBound x
  simp_rw [ratioVector_power]
  have H:=actual_ratio_square Γ J f.continuous f.integrable (schwartz_fourier_integrable f) hB hp
  have hE:(fun x:DSpace n=>ENNReal.ofReal (‖f x‖^p))=(fun x=>‖f x‖ₑ^p):=by
    funext x
    rw [←ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith:0≤p),ofReal_norm_eq_enorm]
  rwa [hE] at H
lemma ratioSchwartz_energy_finite (f:SchwartzMap (DSpace n) ℂ){p:ℝ}(hp:1<p):
    (∫⁻x,‖f x‖ₑ^p)≠⊤:=by
  have hp0:0<p:=by linarith
  have h: eLpNorm (f:DSpace n→ℂ) (ENNReal.ofReal p) volume≠⊤:=(f.memLp _ volume).2.ne
  rw [eLpNorm_eq_lintegral_rpow_enorm (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp0.le] at h
  intro H
  rw [H,ENNReal.top_rpow_of_pos (by positivity)] at h
  exact h rfl
lemma ratioVector_memLp (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))
    (f:SchwartzMap (DSpace n) ℂ){p:ℝ}(hp:1<p):
    MemLp (ratioVector Γ J f) (ENNReal.ofReal p) volume:=by
  have hp0:0<p:=by linarith
  refine ⟨(ratioVector_continuous Γ J f).aestronglyMeasurable,?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hp0.le]
  exact (ENNReal.rpow_ne_top_of_nonneg (by positivity) (ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (actualRatioC_finite Γ hp) (ratioSchwartz_energy_finite f hp))
      (ratioVector_energy Γ J f hp))).lt_top

def ratioVectorC (Γ:Finset (CoordinatePair (n+1)))(p:ℝ):ℝ:=((actualRatioC Γ p)^(1/p)).toReal
lemma ratioVectorC_nonneg (Γ:Finset (CoordinatePair (n+1)))(p:ℝ):0≤ratioVectorC Γ p:=ENNReal.toReal_nonneg
lemma ratioVector_norm_bound (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))
    (f:SchwartzMap (DSpace n) ℂ){p:ℝ}(hp:1<p):
    ‖(ratioVector_memLp Γ J f hp).toLp (ratioVector Γ J f)‖≤ratioVectorC Γ p*‖f.toLp (ENNReal.ofReal p) volume‖:=by
  have hp0:0<p:=by linarith
  rw [Lp.norm_toLp,SchwartzMap.norm_toLp]
  have h:(eLpNorm (ratioVector Γ J f) (ENNReal.ofReal p) volume)≤
    (actualRatioC Γ p)^(1/p)*eLpNorm (f:DSpace n→ℂ) (ENNReal.ofReal p) volume:=by
    rw [eLpNorm_eq_lintegral_rpow_enorm (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top,
      eLpNorm_eq_lintegral_rpow_enorm (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le,←ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    exact ENNReal.rpow_le_rpow (ratioVector_energy Γ J f hp) (by positivity)
  have hFin:((actualRatioC Γ p)^(1/p)*eLpNorm (f:DSpace n→ℂ) (ENNReal.ofReal p) volume)≠⊤:=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) (actualRatioC_finite Γ hp)) (f.memLp _ volume).2.ne
  simpa only [ENNReal.toReal_mul,ratioVectorC] using ENNReal.toReal_mono hFin h

def ratioVectorSchwartzLinear (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ)) {p:ℝ}(hp:1<p)
    [Fact (1≤ENNReal.ofReal p)]:
    SchwartzMap (DSpace n) ℂ →ₗ[ℂ] Lp (EuclideanSpace ℂ J) (ENNReal.ofReal p) (volume:Measure (DSpace n)) where
  toFun f:=(ratioVector_memLp Γ J f hp).toLp (ratioVector Γ J f)
  map_add' f g:=by
    rw [←MemLp.toLp_add]
    exact (MemLp.toLp_eq_toLp_iff _ _).mpr (Filter.Eventually.of_forall (congrFun (ratioVector_add Γ J f g)))
  map_smul' c f:=by
    rw [←MemLp.toLp_const_smul]
    exact (MemLp.toLp_eq_toLp_iff _ _).mpr (Filter.Eventually.of_forall (congrFun (ratioVector_smul Γ J f c)))
end
end Directional
