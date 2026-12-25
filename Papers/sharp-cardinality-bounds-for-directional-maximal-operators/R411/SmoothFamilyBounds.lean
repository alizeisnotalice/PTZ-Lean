import R411.SmoothHilbertPhysical
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 2200000

abbrev PositiveRational := {q : ℚ //0<q}

/-- Exact finite union of actual local maximal-family bounds. Every label
belongs to one actual subfamily; squared sup is bounded by the sum of
subfamily squared sup. This handles empty subfamilies as zero. -/
theorem actualCountableFamily_union_L2 {n : ℕ} {Q S : Type*} [Countable Q] [Fintype S]
    (group : Q→S) (m : Q→ActualSymbol n) (K : ℝ) (hK : 0≤K)
    (h : ∀ s : S,∀ u : ActualL2 n,
      actualOutputLp 2 (fun x=>⨆ a : {a : Q //group a=s},
        ‖actualFourierMultiplier (m a.val) u x‖ₑ)≤ENNReal.ofReal K*ENNReal.ofReal ‖u‖)
    (u : ActualL2 n) :
    actualOutputLp 2 (fun x=>⨆ a : Q,‖actualFourierMultiplier (m a) u x‖ₑ)≤
      ENNReal.ofReal (Real.sqrt (Fintype.card S:ℝ)*K)*ENNReal.ofReal ‖u‖ := by
  let g (s : S) (x : DVec n) := ⨆ a : {a : Q //group a=s},‖actualFourierMultiplier (m a.val) u x‖ₑ
  let F (x : DVec n) := ⨆ a : Q,‖actualFourierMultiplier (m a) u x‖ₑ
  have hg (s : S) : Measurable (g s) := by
    change Measurable (actualFamilyMax (fun a : {a : Q // group a=s}=>actualFourierMultiplier (m a.val) u))
    exact actualFamilyMax_measurable _
  have H0 (x : DVec n) : (F x)^2≤∑ s : S,(g s x)^2 := by
    rcases isEmpty_or_nonempty Q with hQ|hQ
    · simp [F]
    · unfold F
      rw [ENNReal.iSup_pow]
      apply iSup_le
      intro a
      have H : ‖actualFourierMultiplier (m a) u x‖ₑ≤g (group a) x :=
        le_iSup (fun c : {c : Q //group c=group a}=>‖actualFourierMultiplier (m c.val) u x‖ₑ) ⟨a,rfl⟩
      have H' : ‖actualFourierMultiplier (m a) u x‖ₑ^2≤(g (group a) x)^2 := pow_le_pow_left' H 2
      exact H'.trans
        (Finset.single_le_sum (f:=fun s=>(g s x)^2) (fun _ _=>zero_le _) (Finset.mem_univ (group a)))
  have H (s : S) : (∫⁻ x,(g s x)^2)≤ENNReal.ofReal (K*‖u‖)^2 := by
    have H' : (actualOutputLp 2 (g s))^2≤(ENNReal.ofReal K*ENNReal.ofReal ‖u‖)^2 := pow_le_pow_left' (h s u) 2
    rw [actualOutputLp_two_square,← ENNReal.ofReal_mul hK] at H'
    exact H'
  have HB : (∫⁻ x,(F x)^2)≤((Fintype.card S:ℕ):ℝ≥0∞)*(ENNReal.ofReal (K*‖u‖))^2 := by
    refine (lintegral_mono H0).trans ?_
    rw [lintegral_finset_sum _ (fun s _=>(hg s).pow_const 2)]
    exact (Finset.sum_le_sum (fun s _=>H s)).trans_eq (by simp [nsmul_eq_mul])
  have HE : ((Fintype.card S:ℕ):ℝ≥0∞)*(ENNReal.ofReal (K*‖u‖))^2 =
      ENNReal.ofReal ((Real.sqrt (Fintype.card S:ℝ)*K*‖u‖)^2) := by
    rw [show Real.sqrt (Fintype.card S:ℝ)*K*‖u‖=Real.sqrt (Fintype.card S:ℝ)*(K*‖u‖) by ring,
      mul_pow,Real.sq_sqrt (by positivity),ENNReal.ofReal_mul (show 0≤(Fintype.card S:ℝ) by positivity),
      ENNReal.ofReal_natCast,ENNReal.ofReal_pow (mul_nonneg hK (norm_nonneg u))]
  rw [HE] at HB
  have Hhalf := ENNReal.rpow_le_rpow HB (show 0≤(1/2:ℝ) by norm_num)
  have hSqrt (a : ℝ) (ha : 0≤a) : ENNReal.ofReal (a^2)^(1/2:ℝ)=ENNReal.ofReal a := by
    rw [ENNReal.ofReal_pow ha,← ENNReal.rpow_natCast (ENNReal.ofReal a) 2,← ENNReal.rpow_mul]
    norm_num
  rw [hSqrt _ (by positivity),ENNReal.ofReal_mul (by positivity)] at Hhalf
  change actualOutputLp 2 F≤_
  rw [actualOutputLp]
  norm_num [ENNReal.rpow_ofNat]
  simpa only [Lp.norm_def,ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top u).ne] using Hhalf

/-- Uniform true single-direction all-rational smooth maximum bound;
its physical equality at every real positive radius is already verified. -/
theorem actualSmoothSingleRat_bound (P : ActualPositiveBandlimitedKernel) :
    ∃ C : ℝ,0<C ∧ ∀ {n : ℕ} (v : DVec n),v≠0→∀ u : ActualL2 n,
      actualOutputLp 2 (actualFamilyMax (fun q : PositiveRational=>
        actualFourierMultiplier (actualSmoothSymbol P v (q.val:ℝ)) u))≤ENNReal.ofReal C*ENNReal.ofReal ‖u‖ := by
  obtain ⟨K,hK,hB⟩ := actualSmoothPhysicalMax_upper P
  refine ⟨K*Real.sqrt 80,by positivity,?_⟩
  intro n v hv u
  let F := actualFamilyMax (fun q : PositiveRational=>actualFourierMultiplier (actualSmoothSymbol P v (q.val:ℝ)) u)
  have hf : Measurable (u:DVec n→ℂ) := (Lp.stronglyMeasurable u).measurable
  have Hpt : ∀ᵐ x : DVec n ∂volume,F x≤ENNReal.ofReal K*actualLineMax v u x := by
    filter_upwards [actualSmoothPhysicalMax_eq_multiplierRat_ae P v hv u] with x hx
    change actualSmoothPhysicalMax P v u x=F x at hx
    rw [← hx]
    exact hB v hf x
  have HS : (∫⁻ x,F x^2)≤(ENNReal.ofReal K)^2*(80*∫⁻ x,‖u x‖ₑ^2) := by
    calc
      _ ≤ ∫⁻ x,(ENNReal.ofReal K*actualLineMax v u x)^2 :=
        lintegral_mono_ae (Hpt.mono fun x hx=>pow_le_pow_left' hx 2)
      _ = (ENNReal.ofReal K)^2*(∫⁻ x,(actualLineMax v u x)^2) := by
        simp_rw [mul_pow]
        rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
      _ ≤ _ := mul_le_mul_left' (actualLineMax_square_bound v hf) _
  have HH := ENNReal.rpow_le_rpow HS (show 0≤(1/2:ℝ) by norm_num)
  rw [← actualL2_norm_sq_energy,← ENNReal.ofReal_pow hK.le] at HH
  have H80 : (80:ℝ≥0∞)=ENNReal.ofReal ((Real.sqrt 80)^2) := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  rw [H80,← ENNReal.ofReal_mul (sq_nonneg _),← ENNReal.ofReal_mul (sq_nonneg _)] at HH
  rw [show K^2*((Real.sqrt 80)^2*‖u‖^2)=(K*Real.sqrt 80*‖u‖)^2 by ring,
    ENNReal.ofReal_pow (by positivity),← ENNReal.rpow_natCast _ 2,← ENNReal.rpow_mul] at HH
  norm_num at HH
  rw [ENNReal.ofReal_mul (by positivity)] at HH
  simpa [actualOutputLp,ENNReal.rpow_ofNat,F] using HH

/-- Uniform single-direction A_{v,r} H_v bound, by the actual L²
contraction of the one fixed H_v and the positive smooth receiver. -/
theorem actualSmoothHilbertSingleRat_bound (P : ActualPositiveBandlimitedKernel) :
    ∃ C : ℝ,0<C ∧ ∀ {n : ℕ} (v : DVec n),v≠0→∀ u : ActualL2 n,
      actualOutputLp 2 (actualFamilyMax (fun q : PositiveRational=>
        actualFourierMultiplier (actualSmoothHilbertSymbol P v (q.val:ℝ)) u))≤ENNReal.ofReal C*ENNReal.ofReal ‖u‖ := by
  obtain ⟨C,hC,hBound⟩ := actualSmoothSingleRat_bound P
  refine ⟨C,hC,?_⟩
  intro n v hv u
  have he (q : PositiveRational) :
      actualFourierMultiplier (actualSmoothHilbertSymbol P v (q.val:ℝ)) u=
        actualFourierMultiplier (actualSmoothSymbol P v (q.val:ℝ)) (actualFourierMultiplier (actualHilbertSymbol v) u) :=
    actualFourierMultiplier_product _ _ _
  simp_rw [he]
  refine (hBound v hv _).trans (mul_le_mul_left' (ENNReal.ofReal_le_ofReal ?_) _)
  simpa [actualHilbertSymbol] using actualFourierMultiplier_norm_le (actualHilbertSymbol v) u


def actualSmoothKindSymbol {n : ℕ} (h : Bool) (P : ActualPositiveBandlimitedKernel) (v : DVec n) (r : ℝ) : ActualSymbol n :=
  if h then actualSmoothHilbertSymbol P v r else actualSmoothSymbol P v r

lemma actualOutputLp_two_mono {n : ℕ} {f g : DVec n→ℝ≥0∞} (h : ∀ x,f x≤g x) :
    actualOutputLp 2 f≤actualOutputLp 2 g := by
  unfold actualOutputLp
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  exact lintegral_mono (fun x=>ENNReal.rpow_le_rpow (h x) (by norm_num))

theorem actualSmoothKindLabel_crude (P : ActualPositiveBandlimitedKernel) :
    ∃ C : ℝ,0<C ∧ ∀ {n B : ℕ} {Q : Type*} [Fintype Q] (v : Q→DVec n), (∀ a,v a≠0) →
      Fintype.card Q≤B → ∀ (h : Bool) (u : ActualL2 n),
        actualOutputLp 2 (actualFamilyMax (fun p : Q×PositiveRational=>
          actualFourierMultiplier (actualSmoothKindSymbol h P (v p.1) (p.2.val:ℝ)) u))≤
        ENNReal.ofReal (Real.sqrt (B:ℝ)*C)*ENNReal.ofReal ‖u‖ := by
  obtain ⟨C₀,hC₀,hPos⟩ := actualSmoothSingleRat_bound P
  obtain ⟨C₁,hC₁,hHil⟩ := actualSmoothHilbertSingleRat_bound P
  let C := max C₀ C₁
  have hC : 0<C := hC₀.trans_le (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro n B Q instQ v hv hc h u
  let m (p : Q×PositiveRational) := actualSmoothKindSymbol h P (v p.1) (p.2.val:ℝ)
  have hlocal (a : Q) (w : ActualL2 n) :
      actualOutputLp 2 (fun x=>⨆ p : {p : Q×PositiveRational //p.1=a},
        ‖actualFourierMultiplier (m p.val) w x‖ₑ)≤ENNReal.ofReal C*ENNReal.ofReal ‖w‖ := by
    have HH : actualOutputLp 2 (fun x=>⨆ p : {p : Q×PositiveRational //p.1=a},
        ‖actualFourierMultiplier (m p.val) w x‖ₑ)≤actualOutputLp 2
        (actualFamilyMax (fun q : PositiveRational=>actualFourierMultiplier (actualSmoothKindSymbol h P (v a) (q.val:ℝ)) w)) := by
      apply actualOutputLp_two_mono
      intro x
      unfold actualFamilyMax
      apply iSup_le
      intro p
      unfold m
      rw [p.property]
      exact le_iSup (fun q : PositiveRational=>‖actualFourierMultiplier (actualSmoothKindSymbol h P (v a) (q.val:ℝ)) w x‖ₑ) p.val.2
    refine HH.trans ?_
    cases h
    · exact (hPos (v a) (hv a) w).trans (mul_le_mul_right' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)
    · exact (hHil (v a) (hv a) w).trans (mul_le_mul_right' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)
  refine (actualCountableFamily_union_L2 Prod.fst m C hC.le hlocal u).trans (mul_le_mul_right' (ENNReal.ofReal_le_ofReal ?_) _)
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast hc)) hC.le

end
end R411
