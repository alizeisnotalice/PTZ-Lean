import R339.CSWZFurstSubexponential
import R339.CSWZActualBranchProfile
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 4000000

lemma furstProductLoss_subexp (k m:ℕ):
    SubexpBudget (fun j=>(furstProductLoss k m ((j+2)*(k+m+k*m)):ℝ)):=by
  have H:=stickyPathLoss_subexp k m 0 (by norm_num)
  refine ⟨fun _=>by positivity,?_⟩
  intro a ha
  filter_upwards [H.2 a ha] with j hj
  unfold stickyPathLoss at hj
  rw [Real.rpow_zero,mul_one] at hj
  linarith only [hj,Nat.cast_nonneg (α:=ℝ) (furstProductLoss k m ((j+2)*(k+m+k*m)))]

lemma baseScale_rpow_depth_mono {B j h:ℕ}(hB:0 < B) {a b:ℝ}
    (H:a*(j:ℝ) ≤ b*(h:ℝ)):
    (baseScale B j)^(-a) ≤ (baseScale B h)^(-b):=by
  rw [Real.rpow_def_of_pos (baseScale_pos B j),Real.rpow_def_of_pos (baseScale_pos B h),
    baseScale_log,baseScale_log]
  apply Real.exp_le_exp.mpr
  have HH:=mul_le_mul_of_nonneg_left H (macroLog_pos hB).le
  nlinarith only [HH]

lemma baseScale_negPower_one_le (B j:ℕ){a:ℝ}(ha:0 ≤ a):1 ≤ (baseScale B j)^(-a):=by
  unfold baseScale
  simpa only [Real.rpow_zero] using
    Real.rpow_le_rpow_of_exponent_ge (dyScale_pos (B*j)) (dyScale_le_one _) (neg_nonpos.mpr ha)

lemma baseScale_subexpBudget {B:ℕ}(hB:0 < B){f:ℕ→ℝ}(hf:SubexpBudget f)
    {a:ℝ}(ha:0 < a):∀ᶠ j:ℕ in atTop,f (B*j) ≤ (baseScale B j)^(-a):=by
  have ht:Tendsto (fun j:ℕ=>B*j) atTop atTop:=by
    apply Filter.tendsto_atTop.mpr
    intro i
    filter_upwards [eventually_ge_atTop i] with j hj
    exact hj.trans (by simpa using Nat.mul_le_mul_right j (show 1 ≤ B by omega))
  exact ht.eventually (hf.2 a ha)

/-- Polynomial actual splitting costs are paid once per scheduled
block. The reserve is uniform across every macroscopic block
length, not simply at a chosen scale. -/
theorem actual_branch_schedule_budget {B:ℕ}(hB:0 < B)(k m Jmax Jlocal:ℕ)
    {a τ ρ:ℝ}(ha:0 < a)(hτ:0 < τ)(hρ:0 < ρ):
    ∃J:ℕ,∀j ≥ J,
      let N:=(B*j+2)*(k+m+k*m)
      let K:=regularStepLoss (k+m) N 0
      let Loss:=Real.log (furstProductLoss k m N)/macroLog B
      let C:=(baseScale B j)^(-(a*τ/2))
      let Cmax:=(baseScale B j)^(-(a*τ))
      1 ≤ C ∧ K^Jmax*C ≤ Cmax ∧ (Jmax:ℝ)*Loss ≤ ρ*(j:ℝ) ∧
      ∀h:ℕ,τ*(j:ℝ) ≤ (h:ℝ)→Jlocal ≤ h ∧ Cmax ≤ (baseScale B h)^(-a):=by
  have hE1:=baseScale_subexpBudget hB (subexpBudget_pow (regularStepLoss_subexp k m 0) Jmax) (show 0 < a*τ/2 by positivity)
  have hE2:=baseScale_subexpBudget hB (subexpBudget_pow (furstProductLoss_subexp k m) Jmax) hρ
  obtain ⟨J0,hJ0⟩:=eventually_atTop.mp (hE1.and hE2)
  obtain ⟨J1,hJ1⟩:=exists_nat_gt ((Jlocal:ℝ)/τ)
  refine ⟨max J0 J1,?_⟩
  intro j hj
  let N:=(B*j+2)*(k+m+k*m)
  let K:=regularStepLoss (k+m) N 0
  let Loss:=Real.log (furstProductLoss k m N)/macroLog B
  let C:=(baseScale B j)^(-(a*τ/2))
  let Cmax:=(baseScale B j)^(-(a*τ))
  dsimp only
  have hE:=hJ0 j ((le_max_left _ _).trans hj)
  refine ⟨baseScale_negPower_one_le B j (by positivity),?_,?_,?_⟩
  · calc
      _ ≤ (baseScale B j)^(-(a*τ/2))*C:=mul_le_mul_of_nonneg_right hE.1 (Real.rpow_nonneg (baseScale_pos B j).le _)
      _=Cmax:=by unfold C Cmax;rw [←Real.rpow_add (baseScale_pos B j)];congr 1;ring
  · have hP:0 < (furstProductLoss k m N:ℝ):=by unfold furstProductLoss furstLoss;positivity
    have H:=Real.log_le_log (pow_pos hP Jmax) hE.2
    rw [Real.log_pow,Real.log_rpow (baseScale_pos B j),baseScale_log] at H
    change (Jmax:ℝ)*(Real.log ↑(furstProductLoss k m N)/macroLog B) ≤ _
    rw [←mul_div_assoc]
    apply (div_le_iff₀ (macroLog_pos hB)).mpr
    nlinarith only [H]
  · intro h hh
    have hj1:(J1:ℝ) ≤ j:=by exact_mod_cast (le_max_right J0 J1).trans hj
    have H: (Jlocal:ℝ) < τ*(j:ℝ):=by
      have H1: (Jlocal:ℝ) < (J1:ℝ)*τ:=(div_lt_iff₀ hτ).mp hJ1
      have H2:=mul_le_mul_of_nonneg_right hj1 hτ.le
      nlinarith only [H1,H2]
    refine ⟨by exact_mod_cast ((H.trans_le hh).le),?_⟩
    exact baseScale_rpow_depth_mono hB (by nlinarith only [mul_le_mul_of_nonneg_left hh ha.le])

/-- Uniform absorption for literal KT and regular sticky constants on
true zoomed blocks. The exponent t varies over the whole compact
interval [0,D]. -/
theorem actual_branch_local_constants {B d k:ℕ}(hB:0 < B)
    {D a ξ ε:ℝ}(hD:0 ≤ D)(ha:0 ≤ a)(hξ:0 ≤ ξ)
    (hE:a+ξ ≤ ε)(hξE:2*ξ < ε):
    ∃J:ℕ,∀h ≥ J,∀t∈Icc (0:ℝ) D,∀C:ℝ,C ≤ (baseScale B h)^(-a)→
      C ≤ (baseScale B h)^(-ε) ∧
      (baseScale B h)^(-ξ)*((2:ℝ)^B)^(k:ℝ) ≤ (baseScale B h)^(-ε) ∧
      max (C*(baseScale B h)^(-ξ))
        ((5:ℝ)^(2*d)*((2:ℝ)^B)^(2*t)*(2:ℝ)^t*(baseScale B h)^(-2*ξ))
          ≤ (baseScale B h)^(-ε):=by
  let K:=max (((2:ℝ)^B)^(k:ℝ)) ((5:ℝ)^(2*d)*((2:ℝ)^B)^(2*D)*(2:ℝ)^D)
  have hK:0 < K:=lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let e:=ε-2*ξ
  have he:0 < e:=by unfold e;linarith
  have hEv:∀ᶠ h:ℕ in atTop,(baseScale B h)^e < K⁻¹:=
    (baseScale_positive_power_tendsto hB he).eventually (gt_mem_nhds (inv_pos.mpr hK))
  obtain ⟨J,hJ⟩:=eventually_atTop.mp hEv
  refine ⟨J,?_⟩
  intro h hh t ht C hC
  let δ:=baseScale B h
  have hδ:=baseScale_pos B h
  have hδ1:=dyScale_le_one (B*h)
  have hKpow:K ≤ δ^(-e):=by
    rw [Real.rpow_neg hδ.le,←one_div]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hδ e)).mpr (by
      have HH:=mul_lt_mul_of_pos_left (hJ h hh) hK
      change K*δ^e < K*K⁻¹ at HH
      rw [mul_inv_cancel₀ hK.ne'] at HH
      simpa only [mul_one,mul_comm] using HH.le)
  have hA:C ≤ δ^(-ε):=hC.trans
    (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith only [hE,hξ]))
  have hRegC:C*δ^(-ξ) ≤ δ^(-ε):=by
    calc
      _ ≤ δ^(-a)*δ^(-ξ):=mul_le_mul_of_nonneg_right hC (by positivity)
      _=δ^(-(a+ξ)):=by rw [←Real.rpow_add hδ];congr 1;ring
      _ ≤ _:=Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith only [hE])
  have hAbs:K*δ^(-2*ξ) ≤ δ^(-ε):=by
    calc
      _ ≤ δ^(-e)*δ^(-2*ξ):=mul_le_mul_of_nonneg_right hKpow (by positivity)
      _=_:=by rw [←Real.rpow_add hδ];congr 1;unfold e;ring
  refine ⟨hA,?_,max_le hRegC ?_⟩
  · calc
      _ ≤ K*δ^(-2*ξ):=by rw [mul_comm];exact mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith only [hξ])) (by positivity) hK.le
      _ ≤ _:=hAbs
  · have hPow:((5:ℝ)^(2*d)*((2:ℝ)^B)^(2*t)*(2:ℝ)^t) ≤ K:=by
      apply le_trans _ (le_max_right _ _)
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by linarith only [ht.2])) (by positivity))
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) ht.2) (by positivity) (by positivity)
    exact (mul_le_mul_of_nonneg_right hPow (by positivity)).trans hAbs
end
end R339.CSWZ
