import R356.ActualScalarLower
import R356.ActualGammaAsymptotic
import R356.ActualWeakOrdering
import R356.ActualHigherL2
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2300000

/-- All genuine assertions in the printed Theorem 1.1 for the exact
normalized orthonormal-basis construction and the physical weak tests. -/
theorem paper_theorem_1_1 {d k:ℕ} [Fact (0<d)] (hd:2≤d) (hk:0<k)
    {ι:Type*} [Fintype ι] (b:OrthonormalBasis ι ℝ (sphereHarmonicImage d k)):
    (∀ f:L2Space d,∑ i,‖higherBasisOperator hd hk b i f‖^2=‖f‖^2) ∧
      ENNReal.ofReal (R356.weakLowerBound d k)≤weakNorm (higherV k (harmY b)) ∧
      weakNorm (higherV k (harmY b))≤weakNorm (higherM k (harmY b)) ∧
      weakNorm (higherM k (harmY b))≤weakNorm (higherSep k (harmY b)):=
  ⟨paper_l2_isometry hd hk b,(paper_theorem_1_1_weak hd hk b).1,
    (actual_weak_ordering Fact.out hk (harmY_harmonic b)).1,
    (actual_weak_ordering Fact.out hk (harmY_harmonic b)).2⟩

def weakGammaLeading (k:ℕ):ℝ:=2^(1-(k:ℝ)/2)/Real.Gamma ((k:ℝ)/2)
lemma weakGammaLeading_pos {k:ℕ} (hk:0<k):0<weakGammaLeading k:=by
  unfold weakGammaLeading
  exact div_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.Gamma_pos_of_pos (by positivity))

lemma weakLowerBound_eventually_comparable (k:ℕ) (hk:0<k):
    ∀ᶠ d:ℕ in atTop,
      (weakGammaLeading k/2)*(d:ℝ)^((k:ℝ)/2-1)≤R356.weakLowerBound d k ∧
      R356.weakLowerBound d k≤(2*weakGammaLeading k)*(d:ℝ)^((k:ℝ)/2-1):=by
  have hT:=R356.weakLowerBound_asymptotic k hk
  have hL:=hT.eventually_const_lt (show (1/2:ℝ)<1 by norm_num)
  have hU:=hT.eventually_lt_const (show (1:ℝ)<2 by norm_num)
  filter_upwards [hL,hU,eventually_ge_atTop (1:ℕ)] with d h1 h2 hd
  let z:=weakGammaLeading k*(d:ℝ)^((k:ℝ)/2-1)
  have hz:0<z:=mul_pos (weakGammaLeading_pos hk) (Real.rpow_pos_of_pos (by positivity) _)
  have hEq:2^(1-(k:ℝ)/2)*(d:ℝ)^((k:ℝ)/2-1)/Real.Gamma ((k:ℝ)/2)=z:=by unfold z weakGammaLeading;ring
  rw [hEq] at h1 h2
  have hA: (1/2:ℝ)*z<R356.weakLowerBound d k:=(lt_div_iff₀ hz).mp h1
  have hB:R356.weakLowerBound d k<2*z:=(div_lt_iff₀ hz).mp h2
  exact ⟨by unfold z at hA; nlinarith,by unfold z at hB;nlinarith⟩

theorem weak_vector_diverges (k:ℕ) (hk:3≤k):
    Tendsto (fun d:ℕ=>R356.weakLowerBound d k) atTop atTop:=by
  have hk0:0<k:=by omega
  have hE:0<(k:ℝ)/2-1:=by
    have H:(3:ℝ)≤k:=by exact_mod_cast hk
    linarith
  have hT: Tendsto (fun d:ℕ=>(d:ℝ)^((k:ℝ)/2-1)) atTop atTop:=
    (tendsto_rpow_atTop hE).comp tendsto_natCast_atTop_atTop
  have hPos:0<weakGammaLeading k/2:=half_pos (weakGammaLeading_pos hk0)
  exact tendsto_atTop_mono' _ ((weakLowerBound_eventually_comparable k hk0).mono (fun d hd=>hd.1)) (hT.const_mul_atTop hPos)

lemma weak_scalar_power_identity {d:ℕ} (hd:0<d) (k:ℕ):
    (d:ℝ)^((k:ℝ)/2-1)/Real.sqrt (d:ℝ)=(d:ℝ)^(((k:ℝ)-3)/2):=by
  rw [Real.sqrt_eq_rpow,←Real.rpow_sub (by positivity:(0:ℝ)<d)]
  congr 1;ring

/-- Sharp order of the *kernel point-mass test*, not of the full operator
norm, in the actual normalized scalar harmonic class. -/
theorem scalar_kernel_pointmass_order (k:ℕ) (hk:0<k):
    ∃ a b:ℝ,0<a ∧ 0<b ∧ ∀ᶠ d:ℕ in atTop,
      (∀ P:Space d→ℝ,SphereHarmonic k P→sphereSup P=1→
        R356.weakLowerBound d k*(∫ u:UnitSphere d,|P u.1| ∂sphereProb d)≤b*(d:ℝ)^(((k:ℝ)-3)/2)) ∧
      ∃ P:Space d→ℝ,SphereHarmonic k P ∧ sphereSup P=1 ∧
        a*(d:ℝ)^(((k:ℝ)-3)/2)≤R356.weakLowerBound d k*(∫ u:UnitSphere d,|P u.1| ∂sphereProb d):=by
  obtain ⟨c,C,hc,hC,hP⟩:=paper_proposition_4_1 k hk
  let K:=weakGammaLeading k
  have hK:0<K:=weakGammaLeading_pos hk
  refine ⟨K*c/2,2*K*C,by positivity,by positivity,?_⟩
  filter_upwards [weakLowerBound_eventually_comparable k hk,eventually_ge_atTop (max 2 k)] with d hd hdim
  have hd0:0<d:=by omega
  have hD:0≤R356.weakLowerBound d k:=(R356.weakLowerBound_pos (by omega:1≤d) hk).le
  have H:=hP d hdim
  have he (s t:ℝ): (s*(d:ℝ)^((k:ℝ)/2-1))*(t/Real.sqrt (d:ℝ))=(s*t)*(d:ℝ)^(((k:ℝ)-3)/2):=by
    rw [←weak_scalar_power_identity hd0 k];ring
  refine ⟨?_,?_⟩
  · intro P hPP hNorm
    have hA:=H.1 P hPP hNorm
    calc
      _≤R356.weakLowerBound d k*(C/Real.sqrt (d:ℝ)):=mul_le_mul_of_nonneg_left hA hD
      _≤_:=by
        have H:=mul_le_mul_of_nonneg_right hd.2 (by positivity:0≤C/Real.sqrt (d:ℝ))
        rw [he] at H
        exact H
  · obtain ⟨P,hPP,hNorm,hLower⟩:=H.2
    refine ⟨P,hPP,hNorm,?_⟩
    calc
      _=(K/2*(d:ℝ)^((k:ℝ)/2-1))*(c/Real.sqrt (d:ℝ)):=by rw [he];ring
      _≤R356.weakLowerBound d k*(c/Real.sqrt (d:ℝ)):=mul_le_mul_of_nonneg_right hd.1 (by positivity)
      _≤_:=mul_le_mul_of_nonneg_left hLower hD

end
end R356.Actual
