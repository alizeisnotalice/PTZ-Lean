import R411.ActualFamilyEnvelope
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 1800000

/-- Exact finite union of actual local maximal-family bounds. Every label
belongs to one actual subfamily; squared sup is bounded by the sum of
subfamily squared sup. This handles empty subfamilies as zero. -/
theorem actualFamily_union_L2 {n : ℕ} {Q S : Type*} [Fintype Q] [Fintype S]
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

/-- Bounded union of actual simplex-local Mikhlin families. The sole
analytic input is the true local Honzik maximal result on coordinate
Marcinkiewicz symbols; all simplex coordinate changes and finite union
norm estimates are already formalized. -/
theorem actualSimplexUnion_from_Honzik {d : ℕ} (hHon : ActualHonzikLocalBound (d+1)) :
    ∃ C : ℝ,0<C ∧ ∀ {Q S : Type} [Fintype Q] [Fintype S]
    (group : Q→S) (z : S→Fin (d+1)→DVec d) (hz : ∀ s,AffineIndependent ℝ (z s))
    (lam : Q→Fin (d+1)→ℝ) (hlam : ∀ a i,0≤lam a i) (hsum : ∀ a,∑ i,lam a i=1)
    (A : ℝ) (hA : 0≤A) (m : Q→ℝ→ℂ) (hm : ∀ a,ActualMikhlinCondition (d+1) A (m a))
    (M : ℝ) (hM : (Fintype.card Q:ℝ)≤M) (u : ActualL2 (d+1)),
    actualOutputLp 2 (fun x=>⨆ a : Q,‖actualFourierMultiplier
      (actualSimplexPullback (z (group a)) (lam a) (hlam a) (hsum a) A (m a) (hm a)) u x‖ₑ) ≤
      ENNReal.ofReal (Real.sqrt (Fintype.card S:ℝ)*C*A*(Real.log (2+M))^(((d+1:ℕ):ℝ)/2))*ENNReal.ofReal ‖u‖ := by
  obtain ⟨C,hC,hLocal⟩ := actualSimplexLocalFamily_from_Honzik hHon
  refine ⟨C,hC,?_⟩
  intro Q S instQ instS group z hz lam hlam hsum A hA m hm M hM u
  let symbols (a : Q) := actualSimplexPullback (z (group a)) (lam a) (hlam a) (hsum a) A (m a) (hm a)
  let K := C*A*(Real.log (2+M))^(((d+1:ℕ):ℝ)/2)
  have hM0 : 0≤M := (Nat.cast_nonneg _).trans hM
  have hLog : 0≤Real.log (2+M) := Real.log_nonneg (by linarith)
  have hK : 0≤K := mul_nonneg (mul_nonneg hC.le hA) (Real.rpow_nonneg hLog _)
  have HB (s : S) (v : ActualL2 (d+1)) :
      actualOutputLp 2 (fun x=>⨆ a : {a : Q //group a=s},‖actualFourierMultiplier (symbols a.val) v x‖ₑ)≤
        ENNReal.ofReal K*ENNReal.ofReal ‖v‖ := by
    have H := hLocal (z s) (hz s) (fun a : {a : Q //group a=s}=>lam a.val)
      (fun a=>hlam a.val) (fun a=>hsum a.val) A hA (fun a=>m a.val) (fun a=>hm a.val) v
    have hc0 : (Fintype.card {a : Q //group a=s}:ℝ)≤(Fintype.card Q:ℝ) := by
      exact_mod_cast Fintype.card_subtype_le (fun a : Q=>group a=s)
    have hc := hc0.trans hM
    have hlog' : Real.log (2+(Fintype.card {a : Q //group a=s}:ℝ))≤Real.log (2+M) :=
      Real.log_le_log (by positivity) (by linarith)
    have hp : (Real.log (2+(Fintype.card {a : Q //group a=s}:ℝ)))^(((d+1:ℕ):ℝ)/2)≤
        (Real.log (2+M))^(((d+1:ℕ):ℝ)/2) :=
      Real.rpow_le_rpow (Real.log_nonneg (by linarith [show 0≤(Fintype.card {a : Q //group a=s}:ℝ) by positivity])) hlog' (by positivity)
    have HE (a : {a : Q //group a=s}) :
      actualFourierMultiplier (symbols a.val) v =
        actualFourierMultiplier (actualSimplexPullback (z s) (lam a.val) (hlam a.val) (hsum a.val) A (m a.val) (hm a.val)) v := by
      apply actualFourierMultiplier_congr
      intro ξ
      unfold symbols
      simp [a.property]
    simp_rw [HE]
    exact H.trans (mul_le_mul_right' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hp (mul_nonneg hC.le hA))) _)
  have H := actualFamily_union_L2 group symbols K hK HB u
  convert H using 2
  unfold K
  ring

end
end R411
