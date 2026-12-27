import R256.ActualSparseWeightedFamily

/-! Quantitative Lp extraction from genuine nonnegative bounded test
pairings, without assuming that the output already lies in Lp. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
variable {Ω : Type*} [MeasurableSpace Ω]

theorem actual_positive_Lp_from_pairing (μ : Measure Ω) [IsFiniteMeasure μ]
    (S : Ω→ℝ) (hSm : Measurable S) (hSn : ∀ x,0≤S x)
    {p r : ℝ} (hpq : p.HolderConjugate r) (B : ℝ≥0∞)
    (hpair : ∀ G : Ω→ℝ,Measurable G→(∀ x,0≤G x)→(∃ T:ℝ,∀ x,G x≤T)→
      (∫⁻ x,ENNReal.ofReal (S x*G x) ∂μ)≤B*(∫⁻ x,ENNReal.ofReal (G x^r) ∂μ)^(1/r)) :
    (∫⁻ x,ENNReal.ofReal (S x^p) ∂μ)^(1/p)≤B := by
  have hp := hpq.pos
  have hr := hpq.symm.pos
  have hp1 := hpq.lt
  have hpr : p-1>0 := by linarith
  let U := fun (n:ℕ) x=>min (S x) (n:ℝ)
  let I := fun n:ℕ=>∫⁻ x,ENNReal.ofReal (U n x^p) ∂μ
  have hU0 (n:ℕ) (x:Ω) : 0≤U n x := le_min (hSn x) (Nat.cast_nonneg n)
  have hUm (n:ℕ) : Measurable (U n) := hSm.min measurable_const
  have hI (n:ℕ) : I n≤B^p := by
    let H := fun x=>U n x^(p-1)
    have hHm : Measurable H := (hUm n).pow_const _
    have hHn (x : Ω) : 0≤H x := Real.rpow_nonneg (hU0 n x) _
    have hHb : ∃ T:ℝ,∀ x,H x≤T :=
      ⟨(n:ℝ)^(p-1),fun x=>Real.rpow_le_rpow (hU0 n x) (min_le_right _ _) hpr.le⟩
    have hpow : (p-1)*r=p := by
      have hh := hpq.inv_add_inv_eq_one
      field_simp at hh ⊢
      nlinarith
    have hHp (x:Ω) : H x^r=U n x^p := by
      dsimp [H]; rw [←Real.rpow_mul (hU0 n x),hpow]
    have hIpair := hpair H hHm hHn hHb
    simp_rw [hHp] at hIpair
    have hLower : I n≤∫⁻ x,ENNReal.ofReal (S x*H x) ∂μ := by
      apply lintegral_mono
      intro x
      apply ENNReal.ofReal_le_ofReal
      have hEq : U n x^p=U n x*H x := by
        dsimp [H]
        by_cases H0 : U n x=0
        · simp [H0,Real.zero_rpow hp.ne']
        · nth_rewrite 2 [←Real.rpow_one (U n x)]
          rw [←Real.rpow_add (lt_of_le_of_ne (hU0 n x) (Ne.symm H0)),show 1+(p-1)=p by ring]
      rw [hEq]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (hHn x)
    have hL : I n≤B*(I n)^(1/r) := hLower.trans hIpair
    have hIfin : I n≠⊤ := by
      apply ne_of_lt
      calc
        _ ≤ ∫⁻ x,ENNReal.ofReal ((n:ℝ)^p) ∂μ :=
          lintegral_mono (fun x=>ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hU0 n x) (min_le_right _ _) hp.le))
        _ < ⊤ := by rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ _)
    by_cases hIz : I n=0
    · simp [hIz]
    · have hsplit : I n=(I n)^(1/p)*(I n)^(1/r) := by
        rw [←ENNReal.rpow_add _ _ hIz hIfin,one_div,one_div,hpq.inv_add_inv_eq_one,ENNReal.rpow_one]
      nth_rewrite 1 [hsplit] at hL
      have H := (ENNReal.mul_le_mul_right
        (ne_of_gt (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hIz) (by positivity)))
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) hIfin)).1 hL
      have HH := ENNReal.rpow_le_rpow H hp.le
      rwa [←ENNReal.rpow_mul,show 1/p*p=1 by field_simp,ENNReal.rpow_one] at HH
  have hmono : Monotone (fun n:ℕ=>fun x=>ENNReal.ofReal (U n x^p)) := by
    intro n k hnk x
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hU0 n x)
      (min_le_min le_rfl (by exact_mod_cast hnk)) hp.le)
  have hlim (x:Ω) : (⨆ n:ℕ,ENNReal.ofReal (U n x^p))=ENNReal.ofReal (S x^p) := by
    apply le_antisymm (iSup_le (fun n=>ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow (hU0 n x) (min_le_left _ _) hp.le)))
    obtain ⟨n,hn⟩ := exists_nat_ge (S x)
    apply le_iSup_of_le n
    change ENNReal.ofReal (S x^p)≤ENNReal.ofReal ((min (S x) (n:ℝ))^p)
    rw [min_eq_left hn]
  have hmoment : (∫⁻ x,ENNReal.ofReal (S x^p) ∂μ)≤B^p := by
    simp_rw [←hlim]
    rw [lintegral_iSup (f:=fun n x=>ENNReal.ofReal (U n x^p)) (fun n=>ENNReal.measurable_ofReal.comp ((hUm n).pow_const p)) hmono]
    exact iSup_le hI
  have H := ENNReal.rpow_le_rpow hmoment (by positivity : 0≤1/p)
  rwa [←ENNReal.rpow_mul,show p*(1/p)=1 by field_simp,ENNReal.rpow_one] at H

end
end R256.Actual
