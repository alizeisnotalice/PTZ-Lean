import R368.MainTheorem
import Mathlib.Analysis.Normed.Operator.Compact
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# R368 Section 5: The coefficient domain

For the weights `w_n` and synthesis vectors `u_n` of Theorem 1.1, we prove Proposition 5.1:
1. The coefficient domain `D_∞ = {x ∈ H : sup_n w_n |⟪f_n, x⟫| < ∞}` equipped with the norm
   `‖x‖_w = sup_n w_n |⟪f_n, x⟫|` is a Banach space (`CompleteSpace`).
2. The inclusion `ι : D_∞ ↪ H` is a bounded linear operator with `‖ι‖ ≤ A^{-1/2}`.
3. The finite-rank partial sum operators `S_N x = ∑_{n < N} w_n ⟪f_n, x⟫ u_n` satisfy
   `‖ι - S_N‖ ≤ 2^{-N} A^{-1/2} → 0`.
4. Consequently, `ι : D_∞ ↪ H` is a compact operator (`IsCompactOperator`).
-/

namespace R368

open scoped InnerProductSpace BigOperators ENNReal

section CoeffDomainDef

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The coefficient domain `D_∞` associated to a `WeightedReconData` structure `D`. -/
@[ext]
structure CoeffDomain {f : ℕ → H} {A : ℝ} {η : ℕ → ℝ} (D : WeightedReconData (𝕜 := 𝕜) f A η) where
  /-- Underlying vector in `H`. -/
  val : H
  /-- Proof that the weighted inner products are bounded. -/
  mem : inCoeffDomain (𝕜 := 𝕜) f D.w val

namespace CoeffDomain

variable {f : ℕ → H} {A : ℝ} {η : ℕ → ℝ} {D : WeightedReconData (𝕜 := 𝕜) f A η}

instance : Zero (CoeffDomain D) where
  zero := ⟨0, ⟨0, by rintro _ ⟨n, rfl⟩; simp⟩⟩

instance : Add (CoeffDomain D) where
  add x y := ⟨x.val + y.val, by
    refine ⟨coeffNorm (𝕜 := 𝕜) f D.w x.val + coeffNorm (𝕜 := 𝕜) f D.w y.val, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [inner_add_right]
    calc D.w n * ‖⟪f n, x.val⟫_𝕜 + ⟪f n, y.val⟫_𝕜‖
        ≤ D.w n * (‖⟪f n, x.val⟫_𝕜‖ + ‖⟪f n, y.val⟫_𝕜‖) := by
          gcongr
          · exact le_of_lt (D.w_pos n)
          · exact norm_add_le _ _
      _ = D.w n * ‖⟪f n, x.val⟫_𝕜‖ + D.w n * ‖⟪f n, y.val⟫_𝕜‖ := by ring
      _ ≤ coeffNorm (𝕜 := 𝕜) f D.w x.val + coeffNorm (𝕜 := 𝕜) f D.w y.val :=
          add_le_add (le_coeffNorm f D.w x.val x.mem n) (le_coeffNorm f D.w y.val y.mem n)⟩

instance : Neg (CoeffDomain D) where
  neg x := ⟨-x.val, by
    obtain ⟨M, hM⟩ := x.mem
    refine ⟨M, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [inner_neg_right, norm_neg]
    exact hM ⟨n, rfl⟩⟩

instance : Sub (CoeffDomain D) where
  sub x y := ⟨x.val - y.val, by
    have h := (x + (-y)).mem
    simpa [sub_eq_add_neg] using h⟩

instance : SMul 𝕜 (CoeffDomain D) where
  smul c x := ⟨c • x.val, by
    refine ⟨‖c‖ * coeffNorm (𝕜 := 𝕜) f D.w x.val, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [inner_smul_right, norm_mul]
    calc D.w n * (‖c‖ * ‖⟪f n, x.val⟫_𝕜‖)
        = ‖c‖ * (D.w n * ‖⟪f n, x.val⟫_𝕜‖) := by ring
      _ ≤ ‖c‖ * coeffNorm (𝕜 := 𝕜) f D.w x.val := by
          gcongr; exact le_coeffNorm f D.w x.val x.mem n⟩

instance : AddCommGroup (CoeffDomain D) where
  add_assoc x y z := by ext; exact add_assoc x.val y.val z.val
  zero_add x := by ext; exact zero_add x.val
  add_zero x := by ext; exact add_zero x.val
  neg_add_cancel x := by ext; exact neg_add_cancel x.val
  add_comm x y := by ext; exact add_comm x.val y.val
  sub_eq_add_neg x y := by ext; exact sub_eq_add_neg x.val y.val
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module 𝕜 (CoeffDomain D) where
  one_smul x := by ext; exact one_smul 𝕜 x.val
  mul_smul a b x := by ext; exact mul_smul a b x.val
  smul_zero a := by ext; exact smul_zero a
  smul_add a x y := by ext; exact smul_add a x.val y.val
  add_smul a b x := by ext; exact add_smul a b x.val
  zero_smul x := by ext; exact zero_smul 𝕜 x.val

noncomputable instance : Norm (CoeffDomain D) where
  norm x := coeffNorm (𝕜 := 𝕜) f D.w x.val

lemma norm_def (x : CoeffDomain D) : ‖x‖ = coeffNorm (𝕜 := 𝕜) f D.w x.val := rfl

lemma val_sub (x y : CoeffDomain D) : (x - y).val = x.val - y.val := rfl

lemma norm_nonneg' (x : CoeffDomain D) : 0 ≤ ‖x‖ :=
  coeffNorm_nonneg f D.w (fun n => le_of_lt (D.w_pos n)) x.val x.mem

lemma norm_zero' : ‖(0 : CoeffDomain D)‖ = 0 := by
  refine le_antisymm ?_ (norm_nonneg' 0)
  exact coeffNorm_le_of_forall_le f D.w 0 fun n => by simp

lemma norm_add_le' (x y : CoeffDomain D) : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := by
  refine coeffNorm_le_of_forall_le f D.w (x.val + y.val) fun n => ?_
  rw [inner_add_right]
  calc D.w n * ‖⟪f n, x.val⟫_𝕜 + ⟪f n, y.val⟫_𝕜‖
      ≤ D.w n * (‖⟪f n, x.val⟫_𝕜‖ + ‖⟪f n, y.val⟫_𝕜‖) := by
        gcongr
        · exact le_of_lt (D.w_pos n)
        · exact norm_add_le _ _
    _ = D.w n * ‖⟪f n, x.val⟫_𝕜‖ + D.w n * ‖⟪f n, y.val⟫_𝕜‖ := by ring
    _ ≤ ‖x‖ + ‖y‖ := add_le_add (le_coeffNorm f D.w x.val x.mem n) (le_coeffNorm f D.w y.val y.mem n)

lemma norm_smul' (c : 𝕜) (x : CoeffDomain D) : ‖c • x‖ = ‖c‖ * ‖x‖ := by
  refine le_antisymm ?_ ?_
  · refine coeffNorm_le_of_forall_le f D.w (c • x.val) fun n => ?_
    rw [inner_smul_right, norm_mul]
    calc D.w n * (‖c‖ * ‖⟪f n, x.val⟫_𝕜‖)
        = ‖c‖ * (D.w n * ‖⟪f n, x.val⟫_𝕜‖) := by ring
      _ ≤ ‖c‖ * ‖x‖ := by gcongr; exact le_coeffNorm f D.w x.val x.mem n
  · by_cases hc : c = 0
    · subst hc; simp [norm_zero']
    · have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      change ‖c‖ * coeffNorm (𝕜 := 𝕜) f D.w x.val ≤ coeffNorm (𝕜 := 𝕜) f D.w (c • x.val)
      have hdiv : coeffNorm (𝕜 := 𝕜) f D.w x.val ≤ coeffNorm (𝕜 := 𝕜) f D.w (c • x.val) / ‖c‖ := by
        refine coeffNorm_le_of_forall_le f D.w x.val fun n => ?_
        have h := le_coeffNorm f D.w (c • x.val) (c • x).mem n
        rw [inner_smul_right, norm_mul] at h
        rw [le_div_iff₀' hcpos]
        linarith
      exact (le_div_iff₀' hcpos).mp hdiv

/-- The `NormedSpace.Core` instance for `CoeffDomain D`. -/
def core [CompleteSpace H] (hA : 0 < A) : NormedSpace.Core 𝕜 (CoeffDomain D) where
  norm_nonneg := norm_nonneg'
  norm_eq_zero_iff := fun x => by
    constructor
    · intro hx
      have h0 := D.real_sup_lower_bound hA x.mem
      have hx' : coeffNorm (𝕜 := 𝕜) f D.w x.val = 0 := hx
      rw [hx'] at h0
      have hsqrt : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
      have hn : ‖x.val‖ = 0 := by nlinarith [norm_nonneg x.val]
      exact CoeffDomain.ext (norm_eq_zero.mp hn)
    · rintro rfl; exact norm_zero'
  norm_triangle := norm_add_le'
  norm_smul := norm_smul'

end CoeffDomain

/-- Proposition 5.1 of R368: For the weights and synthesis vectors of Theorem 1.1,
the coefficient domain `D_∞` with norm `‖x‖_w = sup_n w_n |⟪f_n, x⟫|` is a Banach space,
and the inclusion `ι : D_∞ ↪ H` is a compact operator (norm limit of finite-rank partial sums
`S_N x = ∑_{n < N} w_n ⟪f_n, x⟫ u_n` with `‖ι - S_N‖ ≤ 2^{-N} A^{-1/2}`). -/
theorem coeffDomain_banach_and_compact [CompleteSpace H] {f : ℕ → H} {A : ℝ} {η : ℕ → ℝ}
    (D : WeightedReconData (𝕜 := 𝕜) f A η) (hA : 0 < A) :
    letI : NormedAddCommGroup (CoeffDomain D) := NormedAddCommGroup.ofCore (CoeffDomain.core hA)
    letI : NormedSpace 𝕜 (CoeffDomain D) := NormedSpace.ofCore (CoeffDomain.core hA)
    CompleteSpace (CoeffDomain D) ∧
    ∃ (ι : CoeffDomain D →L[𝕜] H),
      (∀ x, ι x = x.val) ∧
      ‖ι‖ ≤ (Real.sqrt A)⁻¹ ∧
      IsCompactOperator ι := by
  letI : NormedAddCommGroup (CoeffDomain D) := NormedAddCommGroup.ofCore (CoeffDomain.core hA)
  letI : NormedSpace 𝕜 (CoeffDomain D) := NormedSpace.ofCore (CoeffDomain.core hA)
  have hsqrt : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  have hnorm_eq : ∀ x : CoeffDomain D, ‖x‖ = coeffNorm (𝕜 := 𝕜) f D.w x.val := fun _ => rfl
  have hnorm_val_le : ∀ x : CoeffDomain D, ‖x.val‖ ≤ (Real.sqrt A)⁻¹ * ‖x‖ := fun x => by
    have h0 := D.real_sup_lower_bound hA x.mem
    rw [hnorm_eq]
    calc ‖x.val‖
        = (Real.sqrt A)⁻¹ * (Real.sqrt A * ‖x.val‖) := by
          rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hsqrt), one_mul]
      _ ≤ (Real.sqrt A)⁻¹ * coeffNorm (𝕜 := 𝕜) f D.w x.val := by gcongr
  -- 1. Completeness (Banach space)
  have hcomplete : CompleteSpace (CoeffDomain D) := by
    refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
    have hu_H : CauchySeq (fun j => (u j).val) := by
      rw [Metric.cauchySeq_iff] at hu ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hu (ε * Real.sqrt A) (mul_pos hε hsqrt)
      refine ⟨N, fun m hm n hn => ?_⟩
      have hd : ‖u m - u n‖ < ε * Real.sqrt A := by
        simpa [dist_eq_norm] using hN m hm n hn
      rw [dist_eq_norm]
      calc ‖(u m).val - (u n).val‖
          = ‖(u m - u n).val‖ := rfl
        _ ≤ (Real.sqrt A)⁻¹ * ‖u m - u n‖ := hnorm_val_le (u m - u n)
        _ < (Real.sqrt A)⁻¹ * (ε * Real.sqrt A) := by gcongr
        _ = ε := by field_simp [ne_of_gt hsqrt]
    obtain ⟨x, hx_lim⟩ := cauchySeq_tendsto_of_complete hu_H
    -- Uniform Cauchy bound gives x ∈ D_∞ and ‖u j - x‖_w → 0
    have htail_bound : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n : ℕ,
        D.w n * ‖⟪f n, (u m).val - x⟫_𝕜‖ ≤ ε := by
      intro ε hε
      rw [Metric.cauchySeq_iff] at hu
      obtain ⟨N, hN⟩ := hu ε hε
      refine ⟨N, fun m hm n => ?_⟩
      have hle_j : ∀ j ≥ N, D.w n * ‖⟪f n, (u m).val - (u j).val⟫_𝕜‖ ≤ ε := by
        intro j hj
        have hd : coeffNorm (𝕜 := 𝕜) f D.w (u m - u j).val ≤ ε :=
          le_of_lt (by simpa [dist_eq_norm, hnorm_eq] using hN m hm j hj)
        exact (le_coeffNorm f D.w (u m - u j).val (u m - u j).mem n).trans hd
      have htend : Filter.Tendsto (fun j => D.w n * ‖⟪f n, (u m).val - (u j).val⟫_𝕜‖)
          Filter.atTop (nhds (D.w n * ‖⟪f n, (u m).val - x⟫_𝕜‖)) := by
        have hcont : Continuous (fun z : H => D.w n * ‖⟪f n, (u m).val - z⟫_𝕜‖) :=
          continuous_const.mul ((continuous_const.inner (continuous_const.sub continuous_id)).norm)
        exact hcont.tendsto x |>.comp hx_lim
      exact le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨N, hle_j⟩)
    have hx_mem : inCoeffDomain (𝕜 := 𝕜) f D.w x := by
      obtain ⟨N, hN⟩ := htail_bound 1 (by norm_num)
      refine ⟨‖u N‖ + 1, ?_⟩
      rintro _ ⟨n, rfl⟩
      dsimp only
      have heq : ⟪f n, x⟫_𝕜 = ⟪f n, (u N).val⟫_𝕜 - ⟪f n, (u N).val - x⟫_𝕜 := by
        rw [← inner_sub_right]; congr 1; abel
      rw [heq]
      calc D.w n * ‖⟪f n, (u N).val⟫_𝕜 - ⟪f n, (u N).val - x⟫_𝕜‖
          ≤ D.w n * (‖⟪f n, (u N).val⟫_𝕜‖ + ‖⟪f n, (u N).val - x⟫_𝕜‖) := by
            gcongr; exact le_of_lt (D.w_pos n); exact norm_sub_le _ _
        _ = D.w n * ‖⟪f n, (u N).val⟫_𝕜‖ + D.w n * ‖⟪f n, (u N).val - x⟫_𝕜‖ := by ring
        _ ≤ ‖u N‖ + 1 := by
            rw [hnorm_eq]
            exact add_le_add (le_coeffNorm f D.w (u N).val (u N).mem n) (hN N le_rfl n)
    refine ⟨⟨x, hx_mem⟩, ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := htail_bound (ε / 2) (by linarith)
    refine ⟨N, fun m hm => ?_⟩
    rw [dist_eq_norm, hnorm_eq]
    have hle : coeffNorm (𝕜 := 𝕜) f D.w ((u m).val - x) ≤ ε / 2 :=
      coeffNorm_le_of_forall_le f D.w ((u m).val - x) (hN m hm)
    change coeffNorm (𝕜 := 𝕜) f D.w ((u m).val - x) < ε
    linarith
  -- 2. Bounded inclusion ι : CoeffDomain D →L[𝕜] H
  let incl : CoeffDomain D →L[𝕜] H :=
    LinearMap.mkContinuous
      { toFun := fun x => x.val
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      (Real.sqrt A)⁻¹
      hnorm_val_le
  have hnorm_incl : ‖incl‖ ≤ (Real.sqrt A)⁻¹ :=
    LinearMap.mkContinuous_norm_le _ (inv_nonneg.mpr (le_of_lt hsqrt)) hnorm_val_le
  -- 3. Finite-rank partial sum operators S_N : CoeffDomain D →L[𝕜] H
  let coeffCLM : ℕ → CoeffDomain D →L[𝕜] 𝕜 := fun n =>
    LinearMap.mkContinuous
      { toFun := fun x : CoeffDomain D => (D.w n : 𝕜) * ⟪f n, x.val⟫_𝕜
        map_add' := fun x y => by
          change (D.w n : 𝕜) * ⟪f n, x.val + y.val⟫_𝕜 = _
          rw [inner_add_right, mul_add]
        map_smul' := fun c x => by
          change (D.w n : 𝕜) * ⟪f n, c • x.val⟫_𝕜 = c • ((D.w n : 𝕜) * ⟪f n, x.val⟫_𝕜)
          rw [inner_smul_right, smul_eq_mul]; ring }
      1
      (fun x => by
        change ‖(D.w n : 𝕜) * ⟪f n, x.val⟫_𝕜‖ ≤ 1 * ‖x‖
        rw [one_mul, norm_mul, RCLike.norm_ofReal, abs_of_pos (D.w_pos n), hnorm_eq]
        exact le_coeffNorm f D.w x.val x.mem n)
  let termCLM : ℕ → CoeffDomain D →L[𝕜] H := fun n => (coeffCLM n).smulRight (D.u n)
  let S : ℕ → CoeffDomain D →L[𝕜] H := fun N => ∑ n ∈ Finset.range N, termCLM n
  have hS_apply : ∀ (N : ℕ) (x : CoeffDomain D),
      S N x = ∑ n ∈ Finset.range N, ((D.w n : 𝕜) * ⟪f n, x.val⟫_𝕜) • D.u n := by
    intro N x
    simp [S, termCLM, coeffCLM, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply]
  have hterm_compact : ∀ n : ℕ, IsCompactOperator (termCLM n) := by
    intro n
    refine (isCompactOperator_iff_isCompact_closure_image_closedBall (termCLM n).toLinearMap (by norm_num : (0 : ℝ) < 1)).mpr ?_
    have hK : IsCompact ((fun c : 𝕜 => c • D.u n) '' Metric.closedBall (0 : 𝕜) 1) :=
      (isCompact_closedBall (0 : 𝕜) 1).image (continuous_id.smul continuous_const)
    have hsub : termCLM n '' Metric.closedBall (0 : CoeffDomain D) 1 ⊆
        (fun c : 𝕜 => c • D.u n) '' Metric.closedBall (0 : 𝕜) 1 := by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨coeffCLM n x, ?_, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
      calc ‖coeffCLM n x‖
          ≤ ‖coeffCLM n‖ * ‖x‖ := (coeffCLM n).le_opNorm x
        _ ≤ 1 * 1 := mul_le_mul (LinearMap.mkContinuous_norm_le _ zero_le_one _) hx (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    exact hK.of_isClosed_subset isClosed_closure (hK.isClosed.closure_subset_iff.mpr hsub)
  have hS_compact : ∀ N : ℕ, IsCompactOperator (S N) := by
    intro N
    induction N with
    | zero =>
      have : S 0 = 0 := by simp [S]
      rw [this]; exact isCompactOperator_zero
    | succ N ih =>
      have : S (N + 1) = S N + termCLM N := by simp [S, Finset.sum_range_succ]
      rw [this]; exact ih.add (hterm_compact N)
  -- 4. Quantitative operator norm convergence ‖ι - S_N‖ ≤ 2^{-N} A^{-1/2} → 0
  have hnorm_err : ∀ N : ℕ, ‖incl - S N‖ ≤ (1 / 2 : ℝ) ^ N * (Real.sqrt A)⁻¹ := by
    intro N
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    change ‖x.val - S N x‖ ≤ _
    rw [hS_apply N x, hnorm_eq]
    exact D.recon_error_le x.val x.mem N
  have htend : Filter.Tendsto S Filter.atTop (nhds incl) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hg : Filter.Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ N * (Real.sqrt A)⁻¹)
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (Real.sqrt A)⁻¹
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun N => by rw [norm_sub_rev]; exact hnorm_err N) hg
  have hcompact : IsCompactOperator incl :=
    isCompactOperator_of_tendsto htend (Filter.Eventually.of_forall hS_compact)
  exact ⟨hcomplete, incl, fun _ => rfl, hnorm_incl, hcompact⟩

end CoeffDomainDef

end R368
