import R427.ActualOutputBlocks
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-! Actual two-monomial block row and forced coefficient machinery. -/
namespace R427
open Set Filter Complex Finset Metric Topology MeasureTheory AddCircle
open scoped BigOperators ComplexInnerProductSpace
noncomputable section
local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩
local notation "conj" => starRingEnd ℂ
set_option maxHeartbeats 1500000

abbrev TwoHilbert := HilbertPair ℂ ℂ

def twoMonomialRow (δ : ℝ) (N : ℕ) (z : ℂ) : TwoHilbert→L[ℂ] ℂ :=
  radialSharpF1 δ z • hfst + radialSharpF2 δ N z • hsnd

@[simp] lemma twoMonomialRow_apply (δ : ℝ) (N : ℕ) (z : ℂ) (u : TwoHilbert) :
    twoMonomialRow δ N z u=radialSharpF1 δ z*u.1+radialSharpF2 δ N z*u.2 := rfl

lemma twoMonomialRow_diff (δ : ℝ) (N : ℕ) : Differentiable ℂ (twoMonomialRow δ N) := by
  unfold twoMonomialRow
  apply Differentiable.add
  · exact (radialSharpF1_diff δ).smul
      (differentiable_const (𝕜:=ℂ) (E:=ℂ) (F:=TwoHilbert→L[ℂ] ℂ) hfst)
  · exact (radialSharpF2_diff δ N).smul
      (differentiable_const (𝕜:=ℂ) (E:=ℂ) (F:=TwoHilbert→L[ℂ] ℂ) hsnd)

lemma twoMonomialRow_norm (δ : ℝ) (N : ℕ) (z : ℂ) :
    ‖twoMonomialRow δ N z‖=rowNorm (radialSharpF1 δ) (radialSharpF2 δ N) z := by
  let T := twoMonomialRow δ N z
  let a : TwoHilbert := hpair (conj (radialSharpF1 δ z)) (conj (radialSharpF2 δ N z))
  have he : rowRieszMap T=a := by
    apply ext_inner_right ℂ
    intro v
    rw [rowRieszMap_apply,ContinuousLinearMap.adjoint_inner_left,WithLp.prod_inner_apply]
    simp [T,a,twoMonomialRow_apply,RCLike.inner_apply,mul_comm,mul_left_comm]
  rw [← rowRiesz_norm T,he]
  have hn : ‖a‖^2=rowNorm (radialSharpF1 δ) (radialSharpF2 δ N) z^2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2,rowNorm_sq]
    simp [a,Complex.norm_conj]
  nlinarith [norm_nonneg a,rowNorm_nonneg (radialSharpF1 δ) (radialSharpF2 δ N) z]

lemma scalar_power_shift_hasSum {g : ℂ→ℂ} (hg : DifferentiableOn ℂ g unitDisk)
    (N : ℕ) {z : ℂ} (hz : z∈unitDisk) :
    HasSum (fun n=>(if n<N then 0 else actualTaylorCoeff g (n-N))*z^n) (z^N*g z) := by
  apply (hasSum_nat_add_iff' N).1
  have h0 : ∑ i∈range N,(if i<N then 0 else actualTaylorCoeff g (i-N))*z^i =0 := by
    apply sum_eq_zero; intro i hi; simp [mem_range.mp hi]
  rw [h0,sub_zero]
  have H := (actual_taylor_hasSum hg hz).mul_left (z^N)
  apply H.congr_fun
  intro n
  rw [if_neg (by omega),show n+N-N=n by omega,pow_add]
  ring

lemma forced_scalar_coeff {N : ℕ} (hN : 1≤N) {g1 g2 : ℂ→ℂ} (hg1 : DifferentiableOn ℂ g1 unitDisk)
    (hg2 : DifferentiableOn ℂ g2 unitDisk) {a b : ℂ}
    (hEq : ∀ z∈unitDisk,g1 z=a*z^(N-1)+b*z^N*g2 z) :
    actualTaylorCoeff g1 (N-1)=a := by
  let coeff := fun n : ℕ=>(if n=N-1 then a else 0)+b*(if n<N then 0 else actualTaylorCoeff g2 (n-N))
  have hsum : ∀ z∈unitDisk,HasSum (fun n=>coeff n*z^n) (g1 z) := by
    intro z hz
    rw [hEq z hz,mul_assoc]
    have H := ((scalar_power_shift_hasSum hg2 N hz).mul_left b)
    have Hmono : HasSum (fun n : ℕ=>(if n=N-1 then a else 0)*z^n) (a*z^(N-1)) := by
      apply (hasSum_ite_eq (N-1) (a*z^(N-1))).congr_fun
      intro n; by_cases h : n=N-1 <;> simp [h]
    apply (Hmono.add H).congr_fun
    intro n; dsimp [coeff]; ring
  have he := scalar_series_unique (actualTaylorCoeff g1) coeff g1
    (fun z hz=>actual_taylor_hasSum hg1 hz) hsum
  rw [congrFun he (N-1)]
  simp [coeff,show N-1<N by omega]

def twoRowForcedCoeff (δ p c : ℝ) (N : ℕ) : ℝ :=
  c*(1+δ^2)^((1-p)/2)*δ^(p-radialSharpAlpha N-1)

lemma monomial_forced_coefficient {δ p c : ℝ} {N : ℕ} (hδ : 0<δ) (hN : 1≤N)
    {g1 g2 : ℂ→ℂ} (hg1 : DifferentiableOn ℂ g1 unitDisk) (hg2 : DifferentiableOn ℂ g2 unitDisk)
    (hsol : ∀ z∈unitDisk,radialSharpF1 δ z*g1 z+radialSharpF2 δ N z*g2 z=
      (c:ℂ)*radialSharpTau δ p N z) :
    actualTaylorCoeff g1 (N-1)=(twoRowForcedCoeff δ p c N:ℂ) := by
  have hD : 0<1+δ^2 := by positivity
  have hden : (Real.sqrt (1+δ^2):ℂ)≠0 := by exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr hD)
  have hd : (δ:ℂ)≠0 := by exact_mod_cast ne_of_gt hδ
  have hc : twoRowForcedCoeff δ p c N =
    c*Real.sqrt (1+δ^2)*(δ^(p-radialSharpAlpha N)/(1+δ^2)^(p/2))/δ := by
    unfold twoRowForcedCoeff
    rw [Real.rpow_sub hδ,Real.rpow_one,Real.sqrt_eq_rpow,
      show (1-p)/2=(1/2:ℝ)-p/2 by ring,Real.rpow_sub hD]
    ring
  apply forced_scalar_coeff hN hg1 hg2 (a:=(twoRowForcedCoeff δ p c N:ℂ)) (b:=-(δ:ℂ)⁻¹)
  intro z hz
  have H := hsol z hz
  unfold radialSharpF1 radialSharpF2 radialSharpTau at H
  have hcoef : (twoRowForcedCoeff δ p c N:ℂ) =
      (c:ℂ)*(Real.sqrt (1+δ^2):ℂ)*((δ^(p-radialSharpAlpha N)/(1+δ^2)^(p/2):ℝ):ℂ)/(δ:ℂ) := by exact_mod_cast hc
  rw [hcoef]
  field_simp [hden,hd] at H ⊢
  linear_combination (norm := ring_nf) H
  have hpden : ((1+δ^2)^(p/2):ℝ)≠0 := ne_of_gt (Real.rpow_pos_of_pos hD _)
  have hb : (((1+δ^2)^(p/2):ℝ):ℂ)≠0 := by exact_mod_cast hpden
  field_simp [hd,hb] <;> ring

section HardyBound
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- Actual H² coefficient bound for any bounded holomorphic vector. -/
theorem bounded_vector_coeff_energy {g : ℂ→W} (hg : DifferentiableOn ℂ g unitDisk) {M : ℝ}
    (hM0 : 0≤M) (hM : ∀ z∈unitDisk,‖g z‖≤M) :
    Summable (fun n=>‖vectorTaylorCoeff g n‖^2) ∧ ∑' n,‖vectorTaylorCoeff g n‖^2≤M^2 := by
  let a := fun n=>‖vectorTaylorCoeff g n‖^2
  have hfin : ∀ K,∑ n∈range K,a n≤M^2 := by
    intro K
    have hR : ∀ r : ℝ,0≤r → r<1 →∑ n∈range K,a n*r^(2*n)≤M^2 := by
      intro r hr0 hr1
      have H := vector_Hardy_circle_energy hg hr0 hr1
      have H' := H.summable.sum_le_tsum (range K) (fun n _=>mul_nonneg (sq_nonneg _) (pow_nonneg hr0 _))
      rw [H.tsum_eq,vector_circle_norm_sq] at H'
      refine H'.trans ?_
      calc
        _ ≤ ∫ _x : CircleOne,M^2 ∂(@haarAddCircle 1 _) := by
          apply integral_mono
            (((vectorCircleTrace g hr0 hr1 hg).continuous.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (integrable_const _)
          intro x
          have hx : circlePoint r x∈unitDisk := (mem_unitDisk_iff _).2 (by rw [norm_circlePoint r hr0]; exact hr1)
          change ‖g (circlePoint r x)‖^2≤M^2
          exact pow_le_pow_left₀ (norm_nonneg _) (hM _ hx) 2
        _ = _ := by simp
    let r : ℕ→ℝ := fun k=>1-(1/2:ℝ)^k
    have hr : Tendsto r atTop (𝓝 1) := by
      have H := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (show ‖(1/2:ℝ)‖<1 by norm_num)
      simpa [r] using tendsto_const_nhds.sub H
    let P : ℝ→ℝ := fun r=>∑ n∈range K,a n*r^(2*n)
    have hP : Continuous P := by unfold P; fun_prop
    have hp := hP.continuousAt.tendsto.comp hr
    have hbound : ∀ k,P (r k)≤M^2 := fun k=>hR (r k)
      (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))) (sub_lt_self _ (pow_pos (by norm_num) _))
    simpa [P] using le_of_tendsto hp (Eventually.of_forall hbound)
  exact ⟨summable_of_sum_range_le (fun _=>sq_nonneg _) hfin,Real.tsum_le_of_sum_range_le (fun _=>sq_nonneg _) hfin⟩
end HardyBound
end
end R427
