import R427.ActualHardyScalar

/-! From actual analytic weighted Hardy estimates to the genuine positive
scalar Schur-Leech kernel. The finite-point test is derived, not an
assumption of matrix positivity. -/
namespace R427
open Set Filter Complex Finset Metric Topology MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

def pointMoment {l : ℕ} (z c : Fin l→ℂ) (n : ℕ) : ℂ :=
  ∑ i, c i*z i^n

lemma pointMoment_energy_summable {l : ℕ} (z c : Fin l→ℂ)
    (hz : ∀ i,z i∈unitDisk) : Summable (fun n=>‖pointMoment z c n‖^2) := by
  have hgeom : ∀ i : Fin l,Summable (fun n : ℕ => ‖c i‖^2*(‖z i‖^2)^n) := by
    intro i
    exact (summable_geometric_of_norm_lt_one (by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      nlinarith [((mem_unitDisk_iff _).mp (hz i)),norm_nonneg (z i)])).mul_left _
  have hsum : Summable (fun n : ℕ => (l:ℝ)*∑ i : Fin l,‖c i‖^2*(‖z i‖^2)^n) :=
    (summable_sum (fun i (hi : i ∈ (univ:Finset (Fin l))) => hgeom i)).mul_left _
  apply Summable.of_nonneg_of_le (fun n=>sq_nonneg _) _ hsum
  intro n
  have htri : ‖pointMoment z c n‖≤∑ i,‖c i‖*‖z i‖^n := by
    unfold pointMoment
    simpa only [norm_mul,norm_pow] using norm_sum_le (univ:Finset (Fin l)) (fun i=>c i*z i^n)
  have hs : 0≤∑ i,‖c i‖*‖z i‖^n := sum_nonneg (fun i _=>mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))
  have hc := sum_mul_sq_le_sq_mul_sq (univ:Finset (Fin l)) (fun _ => (1:ℝ)) (fun i=>‖c i‖*‖z i‖^n)
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hc
  calc
    _ ≤ (∑ i,‖c i‖*‖z i‖^n)^2 := by nlinarith [norm_nonneg (pointMoment z c n)]
    _ ≤ _ := by
      have he : ∀ i : Fin l, (‖z i‖^n)^2=(‖z i‖^2)^n := by
        intro i; rw [← pow_mul,← pow_mul,mul_comm n 2]
      simpa only [mul_pow,he] using hc

def weightedMomentEnergy {l : ℕ} (s : ℕ→ℝ) (z c : Fin l→ℂ) : ℝ :=
  ∑' n, s n*‖pointMoment z c n‖^2

lemma weightedMomentEnergy_summable {l : ℕ} (s : ℕ→ℝ) (z c : Fin l→ℂ)
    (hs0 : ∀ n,0≤s n) (hs1 : ∀ n,s n≤1) (hz : ∀ i,z i∈unitDisk) :
    Summable (fun n=>s n*‖pointMoment z c n‖^2) :=
  Summable.of_nonneg_of_le (fun n=>mul_nonneg (hs0 _) (sq_nonneg _))
    (fun n=>mul_le_of_le_one_left (sq_nonneg _) (hs1 _)) (pointMoment_energy_summable z c hz)

lemma weighted_moment_CS (s : ℕ→ℝ) (y b : ℕ→ℂ) (K : ℕ)
    (hs : ∀ n,0≤s n) (hy : ∀ n,s n=0 → y n=0) :
    ‖∑ n ∈ range K,y n*b n‖^2 ≤ weightedPrefixEnergy s (fun n=>‖y n‖^2) K *
      (∑ n ∈ range K,s n*‖b n‖^2) := by
  let u := fun n=>‖y n‖/Real.sqrt (s n)
  let v := fun n=>‖b n‖*Real.sqrt (s n)
  have huv : ∀ n, u n*v n=‖y n‖*‖b n‖ := by
    intro n
    by_cases hzero : s n=0
    · simp [u,v,hzero,hy n hzero]
    · have hn : Real.sqrt (s n)≠0 := ne_of_gt (Real.sqrt_pos.mpr (lt_of_le_of_ne (hs n) (Ne.symm hzero)))
      dsimp [u,v]; field_simp [hn] <;> ring
  have htri : ‖∑ n ∈ range K,y n*b n‖ ≤ ∑ n ∈ range K,u n*v n := by
    rw [show ∑ n ∈ range K,u n*v n=∑ n ∈ range K,‖y n‖*‖b n‖ from sum_congr rfl (fun n _=>huv n)]
    simpa only [norm_mul] using norm_sum_le (range K) (fun n=>y n*b n)
  have hpos : 0≤∑ n ∈ range K,u n*v n := by
    apply sum_nonneg
    intro n _
    exact mul_nonneg (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
      (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
  have hU : ∑ n ∈ range K,(u n)^2 = weightedPrefixEnergy s (fun n=>‖y n‖^2) K := by
    unfold weightedPrefixEnergy
    rw [sum_filter]
    apply sum_congr rfl
    intro n _
    by_cases h : 0<s n
    · rw [if_pos h]
      dsimp [u]; rw [div_pow,Real.sq_sqrt h.le]
    · have hn : s n=0 := le_antisymm (not_lt.mp h) (hs n)
      rw [if_neg h]
      simp [u,hn]
  have hV : ∑ n ∈ range K,(v n)^2 = ∑ n ∈ range K,s n*‖b n‖^2 := by
    apply sum_congr rfl
    intro n _
    dsimp [v]; rw [mul_pow,Real.sq_sqrt (hs n),mul_comm]
  exact (show ‖∑ n ∈ range K,y n*b n‖^2 ≤ (∑ n ∈ range K,u n*v n)^2 from by
    nlinarith [norm_nonneg (∑ n ∈ range K,y n*b n)]).trans
      (by simpa only [hU,hV] using sum_mul_sq_le_sq_mul_sq (range K) u v)

lemma pointMoment_hasSum {l : ℕ} {z c : Fin l→ℂ} (hz : ∀ i,z i∈unitDisk)
    {f : ℂ→ℂ} (hf : DifferentiableOn ℂ f unitDisk) :
    HasSum (fun n=>actualTaylorCoeff f n*pointMoment z c n) (∑ i,c i*f (z i)) := by
  have hi : ∀ i : Fin l,HasSum (fun n=>c i*(actualTaylorCoeff f n*z i^n)) (c i*f (z i)) :=
    fun i=>(actual_taylor_hasSum hf (hz i)).mul_left _
  have hh := hasSum_sum (s:=univ) (fun i (hi' : i∈(univ:Finset (Fin l)))=>hi i)
  refine hh.congr_fun (fun n=>?_ )
  unfold pointMoment
  rw [mul_sum]
  exact sum_congr rfl (fun i _=>by ring)

/-- All finite evaluation functionals satisfy the kernel quadratic inequality
when tested on arbitrary genuine polynomial inputs. -/
theorem polynomial_evaluation_weighted {τ : ℂ→ℂ} (hτ : DifferentiableOn ℂ τ unitDisk)
    (w : ℕ→ℝ) (hw : ∀ i,0≤w i) (hws : Summable w) (htotal : ∑' i,w i≤1)
    (hgate : ∀ z ∈ unitDisk, ‖τ z‖≤radialProfile w ‖z‖)
    {l : ℕ} (z c : Fin l→ℂ) (hz : ∀ i,z i∈unitDisk)
    (h : ℕ→ℂ) (m : ℕ) :
    ‖∑ i,c i*τ (z i)*finiteHardyPolynomial h m (z i)‖^2 ≤
      289*finiteHardyEnergy h m*weightedMomentEnergy (cumulativeMass w) z c := by
  let s := cumulativeMass w
  let y := actualTaylorCoeff (fun z=>τ z*finiteHardyPolynomial h m z)
  let E := finiteHardyEnergy h m
  let W := weightedMomentEnergy s z c
  have hs0 : ∀ n,0≤s n := cumulativeMass_nonneg w hw
  have hs1 : ∀ n,s n≤1 := fun n=>(hws.sum_le_tsum _ (fun i _=>hw i)).trans htotal
  have hy : ∀ n,s n=0 → y n=0 := fun n hn=>actual_scalar_zero_mass_outputs hτ w hw hws htotal hgate h m n hn
  have hsm := weightedMomentEnergy_summable s z c hs0 hs1 hz
  have hW : 0≤W := tsum_nonneg (fun n=>mul_nonneg (hs0 n) (sq_nonneg _))
  have hlim := (pointMoment_hasSum (c:=c) hz (hτ.mul (finiteHardyPolynomial_diff h m).differentiableOn)).tendsto_sum_nat.norm.pow 2
  have hpoint : ∀ K : ℕ, ‖∑ n ∈ range K,y n*pointMoment z c n‖^2 ≤ 289*E*W := by
    intro K
    refine (weighted_moment_CS s y _ K hs0 hy).trans ?_
    exact mul_le_mul (actual_scalar_weighted_energy hτ w hw hws htotal hgate h m K)
      (hsm.sum_le_tsum _ (fun n _=>mul_nonneg (hs0 n) (sq_nonneg _)))
      (sum_nonneg (fun n _=>mul_nonneg (hs0 n) (sq_nonneg _))) (mul_nonneg (by norm_num) (finiteHardyEnergy_nonneg _ _))
  have H := le_of_tendsto hlim (Eventually.of_forall hpoint)
  rwa [show ∑ i, c i*(τ (z i)*finiteHardyPolynomial h m (z i)) =
      ∑ i,c i*τ (z i)*finiteHardyPolynomial h m (z i) by
      apply sum_congr rfl; intros; ring] at H

/-- Positive Leech kernel expressed as a genuine finite-point moment energy
inequality: 289 D_s dominates the Hardy kernel energy of τ. The proof selects
the actual optimizing finite polynomial by conjugating each τ-weighted
moment, then takes all prefix limits. -/
theorem actual_scalar_kernel_positive {τ : ℂ→ℂ} (hτ : DifferentiableOn ℂ τ unitDisk)
    (w : ℕ→ℝ) (hw : ∀ i,0≤w i) (hws : Summable w) (htotal : ∑' i,w i≤1)
    (hgate : ∀ z ∈ unitDisk, ‖τ z‖≤radialProfile w ‖z‖)
    {l : ℕ} (z c : Fin l→ℂ) (hz : ∀ i,z i∈unitDisk) :
    ∑' n,‖pointMoment z (fun i=>c i*τ (z i)) n‖^2 ≤
      289*weightedMomentEnergy (cumulativeMass w) z c := by
  let d := fun i=>c i*τ (z i)
  let b := pointMoment z d
  let s := cumulativeMass w
  let W := weightedMomentEnergy s z c
  have hs0 : ∀ n,0≤s n := cumulativeMass_nonneg w hw
  have hW : 0≤W := tsum_nonneg (fun n=>mul_nonneg (hs0 n) (sq_nonneg _))
  have hfin : ∀ m, ∑ n ∈ range (m+1),‖b n‖^2≤289*W := by
    intro m
    let h := fun n=>starRingEnd ℂ (b n)
    have he : ∑ i,c i*τ (z i)*finiteHardyPolynomial h m (z i) =
        ((∑ n ∈ range (m+1),‖b n‖^2:ℝ):ℂ) := by
      change ∑ i,d i*finiteHardyPolynomial h m (z i) = _
      unfold finiteHardyPolynomial
      simp_rw [mul_sum]
      rw [sum_comm,Complex.ofReal_sum]
      apply sum_congr rfl
      intro n _
      have hh : ∑ i, d i*(h n*z i^n) = (∑ i,d i*z i^n)*h n := by
        rw [sum_mul]
        apply sum_congr rfl
        intro i _
        ring
      rw [hh]
      change b n*starRingEnd ℂ (b n)=_
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
    have H := polynomial_evaluation_weighted hτ w hw hws htotal hgate z c hz h m
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sum_nonneg (fun _ _=>sq_nonneg _))] at H
    have hE : finiteHardyEnergy h m=∑ n ∈ range (m+1),‖b n‖^2 := by
      unfold finiteHardyEnergy
      apply sum_congr rfl
      intro n _
      simp [h,Complex.norm_conj]
    rw [hE] at H
    let V := ∑ n ∈ range (m+1),‖b n‖^2
    have hV : 0≤V := sum_nonneg (fun _ _=>sq_nonneg _)
    change V^2≤289*V*W at H
    change V≤289*W
    by_cases hv : V=0
    · rw [hv]; positivity
    · have hp : 0<V := lt_of_le_of_ne hV (Ne.symm hv)
      by_contra! hh
      nlinarith [mul_pos hp (sub_pos.mpr hh)]
  have hs := pointMoment_energy_summable z d hz
  apply le_of_tendsto hs.hasSum.tendsto_sum_nat
  exact Eventually.of_forall (fun K=>by
    cases K with
    | zero => simp; positivity
    | succ m => exact hfin m)

end
end R427
