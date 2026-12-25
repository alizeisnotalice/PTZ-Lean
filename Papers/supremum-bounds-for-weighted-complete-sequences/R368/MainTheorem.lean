import R368.AnalysisMap
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# R368 Section 4 & Theorem 1.1: Weight selection and reconstruction

We prove Theorem 1.1 of R368: for every complete sequence `f : ℕ → H`, every `A > 0`, and
every positive lower threshold sequence `η : ℕ → ℝ` (`∀ n, 0 < η n`), there exist finite weights
`w : ℕ → ℝ` with `w n ≥ η n` and synthesis vectors `u : ℕ → H` such that:
1. `ENNReal.ofReal (√A * ‖x‖) ≤ ⨆ n, ENNReal.ofReal (w n * ‖⟪f n, x⟫_𝕜‖)` for all `x ∈ H`,
2. `∑' n, ‖u n‖ ≤ A^{-1/2}`,
3. On `D_∞ = {x | BddAbove (range (fun n => w n * ‖⟪f n, x⟫_𝕜‖))}`,
   `x = ∑' n, (w n * ⟪f n, x⟫_𝕜) • u n` with absolute convergence in norm and tail error
   `‖x - ∑_{n < N} (w n * ⟪f n, x⟫_𝕜) • u n‖ ≤ 2^{-N} A^{-1/2} ‖x‖_w`.

We also deduce the simultaneous extended `ℓ^p` lower bound for all `0 < p < ∞`,
Conjecture 3.1 of Balazs–Corso–Stoeva (`p = 2`), and the converse completeness remark.
-/

namespace R368

open scoped InnerProductSpace BigOperators ENNReal

section CoeffDefs

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Membership in the coefficient domain `D_∞ = {x ∈ H : sup_n w_n |⟪f_n, x⟫| < ∞}`. -/
def inCoeffDomain (f : ℕ → H) (w : ℕ → ℝ) (x : H) : Prop :=
  BddAbove (Set.range fun n : ℕ => w n * ‖⟪f n, x⟫_𝕜‖)

/-- The weighted supremum norm `‖x‖_w = sup_n w_n |⟪f_n, x⟫|` (meaningful on `D_∞`). -/
noncomputable def coeffNorm (f : ℕ → H) (w : ℕ → ℝ) (x : H) : ℝ :=
  ⨆ n : ℕ, w n * ‖⟪f n, x⟫_𝕜‖

lemma coeffNorm_nonneg (f : ℕ → H) (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (x : H)
    (hx : inCoeffDomain (𝕜 := 𝕜) f w x) :
    0 ≤ coeffNorm (𝕜 := 𝕜) f w x := by
  refine le_trans ?_ (le_ciSup hx 0)
  exact mul_nonneg (hw 0) (norm_nonneg _)

lemma le_coeffNorm (f : ℕ → H) (w : ℕ → ℝ) (x : H)
    (hx : inCoeffDomain (𝕜 := 𝕜) f w x) (n : ℕ) :
    w n * ‖⟪f n, x⟫_𝕜‖ ≤ coeffNorm (𝕜 := 𝕜) f w x :=
  le_ciSup hx n

lemma coeffNorm_le_of_forall_le (f : ℕ → H) (w : ℕ → ℝ) (x : H) {M : ℝ}
    (h : ∀ n : ℕ, w n * ‖⟪f n, x⟫_𝕜‖ ≤ M) :
    coeffNorm (𝕜 := 𝕜) f w x ≤ M :=
  ciSup_le h

/-- If `x` is outside `D_∞`, the `ENNReal` supremum of `w_n |⟪f_n, x⟫|` is `⊤`. -/
lemma iSup_ennreal_eq_top_of_not_inCoeffDomain (f : ℕ → H) (w : ℕ → ℝ) (x : H)
    (hx : ¬ inCoeffDomain (𝕜 := 𝕜) f w x) :
    (⨆ n : ℕ, ENNReal.ofReal (w n * ‖⟪f n, x⟫_𝕜‖)) = ⊤ := by
  by_contra hne
  have hlt : (⨆ n : ℕ, ENNReal.ofReal (w n * ‖⟪f n, x⟫_𝕜‖)) < ⊤ := lt_top_iff_ne_top.mpr hne
  apply hx
  refine ⟨(⨆ n : ℕ, ENNReal.ofReal (w n * ‖⟪f n, x⟫_𝕜‖)).toReal, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hle : ENNReal.ofReal (w n * ‖⟪f n, x⟫_𝕜‖) ≤
      ⨆ m : ℕ, ENNReal.ofReal (w m * ‖⟪f m, x⟫_𝕜‖) :=
    le_iSup (fun m : ℕ => ENNReal.ofReal (w m * ‖⟪f m, x⟫_𝕜‖)) n
  exact (ENNReal.ofReal_le_iff_le_toReal hne).mp hle

end CoeffDefs

section Construction

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Packaged output of Theorem 1.1 of R368, including the quantitative tail error estimate (4.2)
needed for compactness of the inclusion `D_∞ ↪ H` in Proposition 5.1. -/
structure WeightedReconData (f : ℕ → H) (A : ℝ) (η : ℕ → ℝ) where
  /-- Chosen positive weights `w_n ≥ η_n`. -/
  w : ℕ → ℝ
  /-- Synthesis vectors `u_n ∈ H`. -/
  u : ℕ → H
  /-- Weight lower threshold constraint. -/
  eta_le_w : ∀ n, η n ≤ w n
  /-- Strict positivity of weights. -/
  w_pos : ∀ n, 0 < w n
  /-- Absolute summability of synthesis vector norms. -/
  summable_norm_u : Summable (fun n => ‖u n‖)
  /-- Total synthesis norm bound `∑_n ‖u_n‖ ≤ A^{-1/2}`. -/
  tsum_norm_u_le : ∑' n, ‖u n‖ ≤ (Real.sqrt A)⁻¹
  /-- Absolute convergence in norm of the reconstruction series on `D_∞`. -/
  summable_norm_recon : ∀ x, inCoeffDomain (𝕜 := 𝕜) f w x →
    Summable (fun n => ‖((w n : 𝕜) * ⟪f n, x⟫_𝕜) • u n‖)
  /-- Reconstruction identity on `D_∞`. -/
  hasSum_recon : ∀ x, inCoeffDomain (𝕜 := 𝕜) f w x →
    HasSum (fun n => ((w n : 𝕜) * ⟪f n, x⟫_𝕜) • u n) x
  /-- Quantitative tail error estimate (4.2):
  `‖x - ∑_{n < N} w_n ⟪f_n, x⟫ u_n‖ ≤ 2^{-N} A^{-1/2} ‖x‖_w`. -/
  recon_error_le : ∀ (x : H), inCoeffDomain (𝕜 := 𝕜) f w x → ∀ (N : ℕ),
    ‖x - ∑ n ∈ Finset.range N, ((w n : 𝕜) * ⟪f n, x⟫_𝕜) • u n‖ ≤
      (1 / 2 : ℝ) ^ N * (Real.sqrt A)⁻¹ * coeffNorm (𝕜 := 𝕜) f w x
  /-- Extended supremum lower bound (1.2) valid for all `x ∈ H`. -/
  sup_lower_bound : ∀ x : H,
    ENNReal.ofReal (Real.sqrt A * ‖x‖) ≤ ⨆ n : ℕ, ENNReal.ofReal (w n * ‖⟪f n, x⟫_𝕜‖)

/-- Real supremum lower bound on `D_∞`. -/
lemma WeightedReconData.real_sup_lower_bound {f : ℕ → H} {A : ℝ} {η : ℕ → ℝ}
    (D : WeightedReconData (𝕜 := 𝕜) f A η) (hA : 0 < A)
    {x : H} (hx : inCoeffDomain (𝕜 := 𝕜) f D.w x) :
    Real.sqrt A * ‖x‖ ≤ coeffNorm (𝕜 := 𝕜) f D.w x := by
  have h0 := D.recon_error_le x hx 0
  simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, one_mul] at h0
  have hsqrt : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  calc Real.sqrt A * ‖x‖
      ≤ Real.sqrt A * ((Real.sqrt A)⁻¹ * coeffNorm (𝕜 := 𝕜) f D.w x) := by gcongr
    _ = coeffNorm (𝕜 := 𝕜) f D.w x := by
        rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hsqrt), one_mul]

/-- Auxiliary lemma: `∑ k ∈ s, r_k² ≤ (∑ k ∈ s, r_k)²` for nonnegative `r_k`. -/
private lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (r : ι → ℝ)
    (hr : ∀ k ∈ s, 0 ≤ r k) :
    ∑ k ∈ s, r k ^ 2 ≤ (∑ k ∈ s, r k) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    have ha0 : 0 ≤ r a := hr a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ k ∈ s, r k := Finset.sum_nonneg fun k hk => hr k (Finset.mem_insert_of_mem hk)
    have ih' := ih fun k hk => hr k (Finset.mem_insert_of_mem hk)
    nlinarith

set_option maxHeartbeats 800000 in
/-- Theorem 1.1 of R368: Existence of weights `w_n ≥ η_n` and synthesis vectors `u_n`
satisfying (1.2), (1.3), and the quantitative tail estimate (4.2). -/
theorem exists_weightedReconData (f : ℕ → H)
    (hcomplete : (Submodule.span 𝕜 (Set.range f)).topologicalClosure = ⊤)
    {A : ℝ} (hA : 0 < A)
    {η : ℕ → ℝ} (hη : ∀ n, 0 < η n) :
    Nonempty (WeightedReconData (𝕜 := 𝕜) f A η) := by
  classical
  -- Step 1: obtain a tail-adapted orthonormal basis and finite approximation with δ = 1/2
  obtain ⟨B⟩ := exists_tailAdaptedBasis f hcomplete
  let δ : ℝ := 1 / 2
  have hδ0 : 0 ≤ δ := by norm_num
  have hδpos : 0 < δ := by norm_num
  have hδ1 : δ < 1 := by norm_num
  have h1mδ : 0 < 1 - δ := by norm_num
  obtain ⟨T⟩ := exists_tailApprox B hδpos
  -- Step 2: define d_n = ∑_k ‖c_{kn}‖ and weights w_n
  let d : ℕ → ℝ := fun n => ∑ k ∈ T.col n, ‖T.c k n‖
  have hd_nonneg : ∀ n, 0 ≤ d n := fun n => Finset.sum_nonneg fun _ _ => norm_nonneg _
  let w : ℕ → ℝ := fun n => max (η n) (Real.sqrt A * 2 ^ (n + 1) * d n / (1 - δ))
  have hw_ge_eta : ∀ n, η n ≤ w n := fun n => le_max_left _ _
  have hw_pos : ∀ n, 0 < w n := fun n => lt_of_lt_of_le (hη n) (hw_ge_eta n)
  have hsqrtA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  -- Step 3: define column vectors v_n ∈ ℓ²(I) with (v_n)_k = star (c_{kn}) / w_n
  let vFun : ℕ → B.I → 𝕜 := fun n k => star (T.c k n) / (w n : 𝕜)
  have hv_zero : ∀ (n : ℕ) (k : B.I), k ∉ T.col n → vFun n k = 0 := fun n k hk => by
    simp [vFun, T.c_zero_of_not_mem_col hk]
  have hv_memlp : ∀ n : ℕ, Memℓp (vFun n) 2 := fun n =>
    memℓp_gen (summable_of_ne_finset_zero (s := T.col n) fun k hk => by
      simp [hv_zero n k hk])
  let v : ℕ → lp (fun _ : B.I => 𝕜) 2 := fun n => ⟨vFun n, hv_memlp n⟩
  -- Norm bound ‖v_n‖₂ ≤ (1 - δ) / √A * 2^{-(n+1)}
  have hnorm_v : ∀ n : ℕ, ‖v n‖ ≤ (1 - δ) / Real.sqrt A * (1 / 2 : ℝ) ^ (n + 1) := by
    intro n
    have hw_bound : Real.sqrt A * 2 ^ (n + 1) * d n / (1 - δ) ≤ w n := le_max_right _ _
    have hd_div_w : d n / w n ≤ (1 - δ) / Real.sqrt A * (1 / 2 : ℝ) ^ (n + 1) := by
      have hwpos : 0 < w n := hw_pos n
      rw [div_le_iff₀ hwpos]
      have hmul : d n = (1 - δ) / Real.sqrt A * (1 / 2 : ℝ) ^ (n + 1) *
          (Real.sqrt A * 2 ^ (n + 1) * d n / (1 - δ)) := by
        have hsqrt_ne : Real.sqrt A ≠ 0 := ne_of_gt hsqrtA
        have h1_ne : 1 - δ ≠ 0 := ne_of_gt h1mδ
        have h2_ne : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
        field_simp [hsqrt_ne, h1_ne, h2_ne]
        ring
      calc d n
          = (1 - δ) / Real.sqrt A * (1 / 2 : ℝ) ^ (n + 1) *
              (Real.sqrt A * 2 ^ (n + 1) * d n / (1 - δ)) := hmul
        _ ≤ (1 - δ) / Real.sqrt A * (1 / 2 : ℝ) ^ (n + 1) * w n := by
            gcongr
    have hdw0 : 0 ≤ d n / w n := div_nonneg (hd_nonneg n) (le_of_lt (hw_pos n))
    have hsq : ‖v n‖ ^ 2 ≤ (d n / w n) ^ 2 := by
      have hsum_eq : ‖v n‖ ^ 2 = ∑' k : B.I, ‖vFun n k‖ ^ 2 := by
        have := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (v n)
        simpa [Real.rpow_two, v] using this
      rw [hsum_eq, tsum_eq_sum (s := T.col n) fun k hk => by simp [hv_zero n k hk]]
      have hsum_eq' : ∑ k ∈ T.col n, ‖vFun n k‖ ^ 2 = ∑ k ∈ T.col n, (‖T.c k n‖ / w n) ^ 2 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [vFun, norm_div, RCLike.norm_ofReal, abs_of_pos (hw_pos n)]
      rw [hsum_eq']
      have hstep := @sum_sq_le_sq_sum B.I (T.col n) (fun k => ‖T.c k n‖ / w n)
        (fun k _ => div_nonneg (norm_nonneg _) (le_of_lt (hw_pos n)))
      rw [← Finset.sum_div] at hstep
      exact hstep
    exact (le_of_sq_le_sq hsq hdw0).trans hd_div_w
  -- Step 4: define synthesis vectors u_n = U⁻¹ v_n
  let u : ℕ → H := fun n => T.analysisInv hδ0 (v n)
  have hnorm_u : ∀ n : ℕ, ‖u n‖ ≤ (Real.sqrt A)⁻¹ * (1 / 2 : ℝ) ^ (n + 1) := by
    intro n
    have h1 := (T.analysisInv hδ0).le_opNorm (v n)
    have h2 := T.norm_analysisInv_le hδ0 hδ1
    have h3 := hnorm_v n
    calc ‖u n‖
        ≤ ‖T.analysisInv hδ0‖ * ‖v n‖ := h1
      _ ≤ (1 - δ)⁻¹ * ((1 - δ) / Real.sqrt A * (1 / 2 : ℝ) ^ (n + 1)) :=
          mul_le_mul h2 h3 (norm_nonneg _) (inv_nonneg.mpr (le_of_lt h1mδ))
      _ = (Real.sqrt A)⁻¹ * (1 / 2 : ℝ) ^ (n + 1) := by
          have h1' : 1 - δ ≠ 0 := ne_of_gt h1mδ
          field_simp [h1']
  -- Geometric series helper: ∑' n, (1/2)^(N + n + 1) = (1/2)^N
  have hgeom_shift : ∀ N : ℕ, HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (N + n + 1)) ((1 / 2 : ℝ) ^ N) := by
    intro N
    have h0 : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ n) 2 := by
      have := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      norm_num at this
      exact this
    have hmul := h0.mul_left ((1 / 2 : ℝ) ^ (N + 1))
    convert hmul using 1
    · ext n; rw [← pow_add]; ring_nf
    · rw [pow_succ]; ring
  have hsumm_norm_u : Summable (fun n : ℕ => ‖u n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_u
      ((hgeom_shift 0).summable.mul_left (Real.sqrt A)⁻¹ |> fun h => by simpa using h)
  have htsum_norm_u : ∑' n : ℕ, ‖u n‖ ≤ (Real.sqrt A)⁻¹ := by
    have h0 := (hgeom_shift 0).mul_left (Real.sqrt A)⁻¹
    simp only [zero_add, pow_zero, mul_one] at h0
    calc ∑' n : ℕ, ‖u n‖
        ≤ ∑' n : ℕ, (Real.sqrt A)⁻¹ * (1 / 2 : ℝ) ^ (n + 1) :=
          Summable.tsum_le_tsum hnorm_u hsumm_norm_u h0.summable
      _ = (Real.sqrt A)⁻¹ := h0.tsum_eq
  -- Step 5: reconstruction and tail error on D_∞
  have hterm_v_le : ∀ (x : H), inCoeffDomain (𝕜 := 𝕜) f w x → ∀ n : ℕ,
      ‖((w n : 𝕜) * ⟪f n, x⟫_𝕜) • v n‖ ≤
        ((1 - δ) / Real.sqrt A * coeffNorm (𝕜 := 𝕜) f w x) * (1 / 2 : ℝ) ^ (n + 1) := by
    intro x hx n
    rw [norm_smul, norm_mul, RCLike.norm_ofReal, abs_of_pos (hw_pos n)]
    have ha : w n * ‖⟪f n, x⟫_𝕜‖ ≤ coeffNorm (𝕜 := 𝕜) f w x := le_coeffNorm f w x hx n
    have hM0 : 0 ≤ coeffNorm (𝕜 := 𝕜) f w x :=
      coeffNorm_nonneg f w (fun m => le_of_lt (hw_pos m)) x hx
    calc w n * ‖⟪f n, x⟫_𝕜‖ * ‖v n‖
        ≤ coeffNorm (𝕜 := 𝕜) f w x * ((1 - δ) / Real.sqrt A * (1 / 2 : ℝ) ^ (n + 1)) := by
          gcongr
          exact hnorm_v n
      _ = ((1 - δ) / Real.sqrt A * coeffNorm (𝕜 := 𝕜) f w x) * (1 / 2 : ℝ) ^ (n + 1) := by ring
  have hsumm_v : ∀ (x : H), inCoeffDomain (𝕜 := 𝕜) f w x →
      Summable (fun n : ℕ => ((w n : 𝕜) * ⟪f n, x⟫_𝕜) • v n) := by
    intro x hx
    refine Summable.of_norm_bounded (g := fun n : ℕ =>
        ((1 - δ) / Real.sqrt A * coeffNorm (𝕜 := 𝕜) f w x) * (1 / 2 : ℝ) ^ (n + 1)) ?_
      (hterm_v_le x hx)
    have h0 := (hgeom_shift 0).mul_left ((1 - δ) / Real.sqrt A * coeffNorm (𝕜 := 𝕜) f w x)
    simpa using h0.summable
  have hTa_eq_Ux : ∀ (x : H), inCoeffDomain (𝕜 := 𝕜) f w x →
      (∑' n : ℕ, ((w n : 𝕜) * ⟪f n, x⟫_𝕜) • v n) = T.analysisOp hδ0 x := by
    intro x hx
    ext k
    let evalCLM : lp (fun _ : B.I => 𝕜) 2 →L[𝕜] 𝕜 :=
      LinearMap.mkContinuous
        { toFun := fun y => y k
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
        1
        (fun y => by simpa using lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) y k)
    have hsum_k : HasSum (fun n : ℕ => (((w n : 𝕜) * ⟪f n, x⟫_𝕜) • v n) k)
        ((∑' n : ℕ, ((w n : 𝕜) * ⟪f n, x⟫_𝕜) • v n) k) :=
      (hsumm_v x hx).hasSum.map evalCLM.toAddMonoidHom evalCLM.continuous
    rw [T.analysisOp_apply hδ0 x k, hsum_k.tsum_eq.symm]
    rw [tsum_eq_sum (s := T.F k) fun n hn => by
      have hk : k ∉ T.col n := by rwa [T.mem_col n k]
      simp [v, hv_zero n k hk]]
    simp only [TailApprox.g, sum_inner, inner_smul_left]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hwne : (w n : 𝕜) ≠ 0 := by exact_mod_cast ne_of_gt (hw_pos n)
    change ((w n : 𝕜) * ⟪f n, x⟫_𝕜) * (star (T.c k n) / (w n : 𝕜)) = star (T.c k n) * ⟪f n, x⟫_𝕜
    field_simp [hwne]
    ring
  have hhasSum_recon : ∀ (x : H), inCoeffDomain (𝕜 := 𝕜) f w x →
      HasSum (fun n : ℕ => ((w n : 𝕜) * ⟪f n, x⟫_𝕜) • u n) x := by
    intro x hx
    have hs := (hsumm_v x hx).hasSum.map (T.analysisInv hδ0).toAddMonoidHom (T.analysisInv hδ0).continuous
    have hval : T.analysisInv hδ0 (∑' n : ℕ, ((w n : 𝕜) * ⟪f n, x⟫_𝕜) • v n) = x := by
      rw [hTa_eq_Ux x hx, T.analysisInv_analysisOp hδ0 hδ1 x]
    change HasSum (fun n : ℕ => T.analysisInv hδ0 (((w n : 𝕜) * ⟪f n, x⟫_𝕜) • v n))
      (T.analysisInv hδ0 (∑' n : ℕ, ((w n : 𝕜) * ⟪f n, x⟫_𝕜) • v n)) at hs
    rw [hval] at hs
    refine hs.congr_fun fun n => ?_
    simp [u, map_smul]
  have hsumm_norm_recon : ∀ (x : H), inCoeffDomain (𝕜 := 𝕜) f w x →
      Summable (fun n : ℕ => ‖((w n : 𝕜) * ⟪f n, x⟫_𝕜) • u n‖) := by
    intro x hx
    have hg0 : Summable (fun n : ℕ => (Real.sqrt A)⁻¹ * coeffNorm (𝕜 := 𝕜) f w x * (1 / 2 : ℝ) ^ (n + 1)) := by
      have := (hgeom_shift 0).summable.mul_left ((Real.sqrt A)⁻¹ * coeffNorm (𝕜 := 𝕜) f w x)
      simpa only [zero_add] using this
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hg0
    rw [norm_smul, norm_mul, RCLike.norm_ofReal, abs_of_pos (hw_pos n)]
    have ha : w n * ‖⟪f n, x⟫_𝕜‖ ≤ coeffNorm (𝕜 := 𝕜) f w x := le_coeffNorm f w x hx n
    have hM0 : 0 ≤ coeffNorm (𝕜 := 𝕜) f w x :=
      coeffNorm_nonneg f w (fun m => le_of_lt (hw_pos m)) x hx
    calc w n * ‖⟪f n, x⟫_𝕜‖ * ‖u n‖
        ≤ coeffNorm (𝕜 := 𝕜) f w x * ((Real.sqrt A)⁻¹ * (1 / 2 : ℝ) ^ (n + 1)) := by
          gcongr; exact hnorm_u n
      _ = (Real.sqrt A)⁻¹ * coeffNorm (𝕜 := 𝕜) f w x * (1 / 2 : ℝ) ^ (n + 1) := by ring
  have hrecon_error : ∀ (x : H), inCoeffDomain (𝕜 := 𝕜) f w x → ∀ (N : ℕ),
      ‖x - ∑ n ∈ Finset.range N, ((w n : 𝕜) * ⟪f n, x⟫_𝕜) • u n‖ ≤
        (1 / 2 : ℝ) ^ N * (Real.sqrt A)⁻¹ * coeffNorm (𝕜 := 𝕜) f w x := by
    intro x hx N
    let a : ℕ → 𝕜 := fun n => (w n : 𝕜) * ⟪f n, x⟫_𝕜
    have htail_hasSum : HasSum (fun n : ℕ => a (n + N) • v (n + N))
        ((∑' n : ℕ, a n • v n) - ∑ n ∈ Finset.range N, a n • v n) :=
      (hasSum_nat_add_iff' N).mpr (hsumm_v x hx).hasSum
    have htail_eq : x - ∑ n ∈ Finset.range N, a n • u n =
        T.analysisInv hδ0 (∑' n : ℕ, a (n + N) • v (n + N)) := by
      rw [htail_hasSum.tsum_eq, map_sub, hTa_eq_Ux x hx, T.analysisInv_analysisOp hδ0 hδ1 x,
          map_sum]
      simp [u, a, map_smul]
    have htail_le : ‖∑' n : ℕ, a (n + N) • v (n + N)‖ ≤
        ((1 - δ) / Real.sqrt A * coeffNorm (𝕜 := 𝕜) f w x) * (1 / 2 : ℝ) ^ N := by
      have hg := (hgeom_shift N).mul_left ((1 - δ) / Real.sqrt A * coeffNorm (𝕜 := 𝕜) f w x)
      have hterm : ∀ n : ℕ, ‖a (n + N) • v (n + N)‖ ≤
          ((1 - δ) / Real.sqrt A * coeffNorm (𝕜 := 𝕜) f w x) * (1 / 2 : ℝ) ^ (N + n + 1) := by
        intro n
        have := hterm_v_le x hx (n + N)
        simpa [a, add_comm] using this
      have hsn : Summable (fun n : ℕ => ‖a (n + N) • v (n + N)‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hg.summable
      calc ‖∑' n : ℕ, a (n + N) • v (n + N)‖
          ≤ ∑' n : ℕ, ‖a (n + N) • v (n + N)‖ := norm_tsum_le_tsum_norm hsn
        _ ≤ ∑' n : ℕ, ((1 - δ) / Real.sqrt A * coeffNorm (𝕜 := 𝕜) f w x) *
              (1 / 2 : ℝ) ^ (N + n + 1) :=
            Summable.tsum_le_tsum hterm hsn hg.summable
        _ = ((1 - δ) / Real.sqrt A * coeffNorm (𝕜 := 𝕜) f w x) * (1 / 2 : ℝ) ^ N := hg.tsum_eq
    rw [htail_eq]
    calc ‖T.analysisInv hδ0 (∑' n : ℕ, a (n + N) • v (n + N))‖
        ≤ ‖T.analysisInv hδ0‖ * ‖∑' n : ℕ, a (n + N) • v (n + N)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (1 - δ)⁻¹ * (((1 - δ) / Real.sqrt A * coeffNorm (𝕜 := 𝕜) f w x) * (1 / 2 : ℝ) ^ N) := by
          gcongr
          · exact T.norm_analysisInv_le hδ0 hδ1
      _ = (1 / 2 : ℝ) ^ N * (Real.sqrt A)⁻¹ * coeffNorm (𝕜 := 𝕜) f w x := by
          have h1 : 1 - δ ≠ 0 := ne_of_gt h1mδ
          field_simp [h1]
          left; ring
  refine ⟨⟨w, u, hw_ge_eta, hw_pos, hsumm_norm_u, htsum_norm_u,
           hsumm_norm_recon, hhasSum_recon, hrecon_error, ?_⟩⟩
  -- Supremum lower bound (1.2) on all of H
  intro x
  by_cases hx : inCoeffDomain (𝕜 := 𝕜) f w x
  · have h0 := hrecon_error x hx 0
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, one_mul] at h0
    have hreal : Real.sqrt A * ‖x‖ ≤ coeffNorm (𝕜 := 𝕜) f w x := by
      calc Real.sqrt A * ‖x‖
          ≤ Real.sqrt A * ((Real.sqrt A)⁻¹ * coeffNorm (𝕜 := 𝕜) f w x) := by gcongr
        _ = coeffNorm (𝕜 := 𝕜) f w x := by
            rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hsqrtA), one_mul]
    calc ENNReal.ofReal (Real.sqrt A * ‖x‖)
        ≤ ENNReal.ofReal (coeffNorm (𝕜 := 𝕜) f w x) := ENNReal.ofReal_le_ofReal hreal
      _ ≤ ⨆ n : ℕ, ENNReal.ofReal (w n * ‖⟪f n, x⟫_𝕜‖) := by
          by_cases htop : (⨆ n : ℕ, ENNReal.ofReal (w n * ‖⟪f n, x⟫_𝕜‖)) = ⊤
          · rw [htop]; exact le_top
          · refine (ENNReal.ofReal_le_iff_le_toReal htop).mpr ?_
            exact ciSup_le fun n => (ENNReal.ofReal_le_iff_le_toReal htop).mp
              (le_iSup (fun m : ℕ => ENNReal.ofReal (w m * ‖⟪f m, x⟫_𝕜‖)) n)
  · rw [iSup_ennreal_eq_top_of_not_inCoeffDomain f w x hx]
    exact le_top

/-- Theorem 1.1 of R368 (existential form). -/
theorem main_theorem (f : ℕ → H)
    (hcomplete : (Submodule.span 𝕜 (Set.range f)).topologicalClosure = ⊤)
    {A : ℝ} (hA : 0 < A)
    {η : ℕ → ℝ} (hη : ∀ n, 0 < η n) :
    ∃ (w : ℕ → ℝ) (u : ℕ → H),
      (∀ n, η n ≤ w n) ∧
      (∀ x : H, ENNReal.ofReal (Real.sqrt A * ‖x‖) ≤
        ⨆ n : ℕ, ENNReal.ofReal (w n * ‖⟪f n, x⟫_𝕜‖)) ∧
      Summable (fun n => ‖u n‖) ∧
      (∑' n, ‖u n‖ ≤ (Real.sqrt A)⁻¹) ∧
      (∀ x : H, inCoeffDomain (𝕜 := 𝕜) f w x →
        Summable (fun n => ‖((w n : 𝕜) * ⟪f n, x⟫_𝕜) • u n‖) ∧
        HasSum (fun n => ((w n : 𝕜) * ⟪f n, x⟫_𝕜) • u n) x) := by
  obtain ⟨D⟩ := exists_weightedReconData f hcomplete hA hη
  exact ⟨D.w, D.u, D.eta_le_w, D.sup_lower_bound, D.summable_norm_u, D.tsum_norm_u_le,
    fun x hx => ⟨D.summable_norm_recon x hx, D.hasSum_recon x hx⟩⟩

/-- Simultaneous extended `ℓ^p` lower bound for every `0 < p < ∞`. -/
theorem WeightedReconData.lp_lower_bound {f : ℕ → H} {A : ℝ} {η : ℕ → ℝ}
    (D : WeightedReconData (𝕜 := 𝕜) f A η) {p : ℝ} (hp : 0 < p) (x : H) :
    ENNReal.ofReal (Real.sqrt A * ‖x‖) ≤
      (∑' n : ℕ, ENNReal.ofReal (D.w n * ‖⟪f n, x⟫_𝕜‖) ^ p) ^ p⁻¹ := by
  refine (D.sup_lower_bound x).trans (iSup_le fun n => ?_)
  have hle : ENNReal.ofReal (D.w n * ‖⟪f n, x⟫_𝕜‖) ^ p ≤
      ∑' m : ℕ, ENNReal.ofReal (D.w m * ‖⟪f m, x⟫_𝕜‖) ^ p :=
    ENNReal.le_tsum n
  calc ENNReal.ofReal (D.w n * ‖⟪f n, x⟫_𝕜‖)
      = (ENNReal.ofReal (D.w n * ‖⟪f n, x⟫_𝕜‖) ^ p) ^ p⁻¹ := by
        rw [← ENNReal.rpow_mul, mul_inv_cancel₀ (ne_of_gt hp), ENNReal.rpow_one]
    _ ≤ (∑' m : ℕ, ENNReal.ofReal (D.w m * ‖⟪f m, x⟫_𝕜‖) ^ p) ^ p⁻¹ :=
        ENNReal.rpow_le_rpow hle (inv_nonneg.mpr (le_of_lt hp))

/-- Conjecture 3.1 of Balazs–Corso–Stoeva (`p = 2` lower semi-frame bound, eq. (1.1) of R368). -/
theorem bcs_conjecture (f : ℕ → H)
    (hcomplete : (Submodule.span 𝕜 (Set.range f)).topologicalClosure = ⊤)
    {A : ℝ} (hA : 0 < A)
    {η : ℕ → ℝ} (hη : ∀ n, 0 < η n) :
    ∃ w : ℕ → ℝ, (∀ n, η n ≤ w n) ∧
      ∀ x : H, ENNReal.ofReal (A * ‖x‖ ^ 2) ≤
        ∑' n : ℕ, ENNReal.ofReal ((w n) ^ 2 * ‖⟪f n, x⟫_𝕜‖ ^ 2) := by
  obtain ⟨D⟩ := exists_weightedReconData f hcomplete hA hη
  refine ⟨D.w, D.eta_le_w, fun x => ?_⟩
  have hsq : ENNReal.ofReal (Real.sqrt A * ‖x‖) ^ (2 : ℝ) ≤
      ((∑' n : ℕ, ENNReal.ofReal (D.w n * ‖⟪f n, x⟫_𝕜‖) ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹) ^ (2 : ℝ) :=
    ENNReal.rpow_le_rpow (D.lp_lower_bound (by norm_num : (0 : ℝ) < 2) x) (by norm_num)
  have hlhs : ENNReal.ofReal (Real.sqrt A * ‖x‖) ^ (2 : ℝ) = ENNReal.ofReal (A * ‖x‖ ^ 2) := by
    have hr := (ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (le_of_lt (Real.sqrt_pos.mpr hA)) (norm_nonneg x))
      (by norm_num : (0 : ℝ) ≤ 2)).symm
    rw [← hr]
    exact congrArg ENNReal.ofReal (by rw [Real.rpow_two, mul_pow, Real.sq_sqrt (le_of_lt hA)])
  have hrhs : ((∑' n : ℕ, ENNReal.ofReal (D.w n * ‖⟪f n, x⟫_𝕜‖) ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹) ^ (2 : ℝ) =
      ∑' n : ℕ, ENNReal.ofReal ((D.w n) ^ 2 * ‖⟪f n, x⟫_𝕜‖ ^ 2) := by
    rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
    congr 1; ext n
    have hr := (ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (le_of_lt (D.w_pos n)) (norm_nonneg ⟪f n, x⟫_𝕜))
      (by norm_num : (0 : ℝ) ≤ 2)).symm
    rw [← hr]
    exact congrArg ENNReal.ofReal (by rw [Real.rpow_two, mul_pow])
  rw [hlhs, hrhs] at hsq
  exact hsq

/-- Converse remark (Section 1 of R368): any lower supremum bound with `A > 0` forces completeness. -/
theorem complete_of_sup_lower_bound (f : ℕ → H) {A : ℝ} (hA : 0 < A) {w : ℕ → ℝ}
    (hbound : ∀ x : H, ENNReal.ofReal (Real.sqrt A * ‖x‖) ≤
      ⨆ n : ℕ, ENNReal.ofReal (w n * ‖⟪f n, x⟫_𝕜‖)) :
    (Submodule.span 𝕜 (Set.range f)).topologicalClosure = ⊤ := by
  rw [← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
  intro x hx
  have hzero : (⨆ n : ℕ, ENNReal.ofReal (w n * ‖⟪f n, x⟫_𝕜‖)) = 0 := by
    refine le_antisymm (iSup_le fun n => ?_) (zero_le _)
    have hfn : ⟪f n, x⟫_𝕜 = 0 :=
      hx (f n) (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩))
    simp [hfn]
  have hle0 : ENNReal.ofReal (Real.sqrt A * ‖x‖) ≤ 0 := by
    simpa [hzero] using hbound x
  have hle0' : Real.sqrt A * ‖x‖ ≤ 0 :=
    (ENNReal.ofReal_eq_zero.mp (le_antisymm hle0 (zero_le _)))
  have hnorm0 : ‖x‖ = 0 := by
    have hsqrt : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
    nlinarith [norm_nonneg x]
  exact norm_eq_zero.mp hnorm0

end Construction

end R368
