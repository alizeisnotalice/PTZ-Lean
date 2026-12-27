import R256.ActualNorms

namespace R256.Actual
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

noncomputable def psiLowerConstant : ℝ := (3/4)/(1+Real.log 2)
noncomputable def psiUpperU : ℝ := max 1 (Real.sqrt (orliczL 1 / psiLowerConstant))
noncomputable def growthLogConstant : ℝ :=
  max 1 (((Real.log (Real.exp 1+Real.log 2+1)+1)/Real.log 2+1 +
        psiUpperU*orliczL 1/Real.log 2)/psiLowerConstant)

theorem psiLowerConstant_pos : 0 < psiLowerConstant := by
  unfold psiLowerConstant
  have h := Real.log_pos (by norm_num : (1:ℝ)<2)
  positivity

theorem psiAlpha_one_eq : orliczPsiAlpha 1 = orliczPsi := by
  funext u
  unfold orliczPsiAlpha orliczPsi
  simp [Real.rpow_one]

theorem psi_unit_support {u : ℝ} (hu : 0<u) (h : orliczPsi u≤1) : u ≤ psiUpperU := by
  by_cases hu1 : u≤1
  · exact hu1.trans (le_max_left ..)
  · have hL0 := orliczL_pos hu
    have hL := orliczL_antitone (by norm_num : 0<(1:ℝ)) (le_of_not_ge hu1)
    have hlower := (orliczPsi_ge hu).trans h
    change psiLowerConstant*(u^2/orliczL u)≤1 at hlower
    have hh : u^2 ≤ orliczL 1 / psiLowerConstant := by
      apply (le_div_iff₀ psiLowerConstant_pos).mpr
      rw [← mul_div_assoc,div_le_iff₀ hL0,one_mul] at hlower
      nlinarith
    have hsq : u ≤ Real.sqrt (orliczL 1 / psiLowerConstant) := by
      have hh' := Real.sqrt_le_sqrt hh
      rwa [Real.sqrt_sq hu.le] at hh'
    exact hsq.trans (le_max_right ..)

theorem small_u_doublelog {u : ℝ} (hu : 0<u) (hu1 : u≤1) :
    orliczL u ≤ Real.log (Real.exp 1+Real.log 2+1) + Real.log (2+(-Real.log u)) := by
  let v := -Real.log u
  have hv : 0≤v := neg_nonneg.mpr (Real.log_nonpos hu.le hu1)
  have hexp : Real.exp v = 1/u := by unfold v; rw [Real.exp_neg,Real.exp_log hu,one_div]
  let E := Real.exp 1
  have hE : 0<E := Real.exp_pos _
  have hsum : Real.exp E + Real.exp v ≤ 2 * Real.exp (E+v) := by
    have h1 := Real.exp_le_exp.mpr (show E≤E+v by linarith)
    have h2 := Real.exp_le_exp.mpr (show v≤E+v by linarith)
    linarith
  have hlog := Real.log_le_log (show 0<Real.exp E+Real.exp v by positivity) hsum
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at hlog
  have hbound : Real.log (Real.exp E+Real.exp v) ≤ (E+Real.log 2+1)*(2+v) := by
    have hl2 := Real.log_pos (by norm_num : (1:ℝ)<2)
    nlinarith
  unfold orliczL
  rw [← hexp]
  change Real.log (Real.log (Real.exp E+Real.exp v)) ≤ _
  have hpos : 0 < Real.log (Real.exp E+Real.exp v) := by
    rw [hexp]
    exact lt_trans (Real.exp_pos _) (exp_one_lt_log_arg hu)
  have hh := Real.log_le_log hpos hbound
  rw [Real.log_mul (by have := Real.log_pos (by norm_num : (1:ℝ)<2); positivity)
                  (by positivity)] at hh
  exact hh

theorem psi_rpow_modular_control (r u : ℝ) (hr : 2<r) (hr3 : r≤3)
    (hu : 0≤u) (hmod : orliczPsi u≤1) :
    u^r ≤ growthLogConstant*(growthA r)^2*orliczPsi u := by
  by_cases huz : u=0
  · simp [huz, Real.zero_rpow (ne_of_gt (show 0<r by linarith)),orliczPsi]
  have hu0 : 0<u := lt_of_le_of_ne hu (Ne.symm huz)
  let G := Real.log (2+1/(r-2))
  have hG0 : 0<G := Real.log_pos (two_lt_two_add_inv hr |>.trans' (by norm_num))
  have hG : Real.log 2 ≤ G := log_two_le_log_growth_arg hr
  have hlog2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  let C := Real.log (Real.exp 1+Real.log 2+1)
  have hC : 0≤C := by unfold C; apply Real.log_nonneg; linarith [Real.exp_pos 1]
  have hGc : 0<growthLogConstant := by unfold growthLogConstant; exact lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have hbound : u^(r-2)*orliczL u ≤
      ((C+1)/Real.log 2+1+psiUpperU*orliczL 1/Real.log 2)*G := by
    by_cases hu1 : u≤1
    · let v := -Real.log u
      have hv : 0≤v := neg_nonneg.mpr (Real.log_nonpos hu hu1)
      have hE : u^(r-2)=Real.exp (-(r-2)*v) := by
        rw [Real.rpow_def_of_pos hu0]
        congr 1
        unfold v
        ring
      have hE1 : Real.exp (-(r-2)*v)≤1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hsmall := small_u_doublelog hu0 hu1
      have h := endpoint_implies_growth_bound hr hv
      have hh : u^(r-2)*orliczL u ≤ C + G + 1 := by
        rw [hE]
        refine (mul_le_mul_of_nonneg_left hsmall (Real.exp_pos _).le).trans ?_
        have hmul := mul_le_mul_of_nonneg_right hE1 hC
        unfold v at h
        change Real.exp (-(r-2)*v)*Real.log (2+v)≤G+1 at h
        nlinarith
      refine hh.trans ?_
      have hratio : 1≤G/Real.log 2 := (le_div_iff₀ hlog2).mpr (by simpa using hG)
      have hpos : 0≤psiUpperU*orliczL 1/Real.log 2 := by
        have hU : 0≤psiUpperU := (zero_le_one.trans (le_max_left ..))
        exact div_nonneg (mul_nonneg hU (orliczL_pos zero_lt_one).le) hlog2.le
      have hcG : C+1 ≤ ((C+1)/Real.log 2)*G := by
        calc C+1 = ((C+1)/Real.log 2)*Real.log 2 := by field_simp [ne_of_gt hlog2]
          _ ≤ _ := mul_le_mul_of_nonneg_left hG (by positivity)
      nlinarith [mul_nonneg hpos hG0.le]
    · have huge : 1≤u := le_of_not_ge hu1
      have hpow : u^(r-2)≤u := by
        calc u^(r-2) ≤ u^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le huge (by linarith)
          _ = _ := Real.rpow_one _
      have hU := psi_unit_support hu0 hmod
      have hL := orliczL_antitone zero_lt_one huge
      have hh := mul_le_mul (hpow.trans hU) hL (orliczL_pos hu0).le
        (show 0≤psiUpperU from zero_le_one.trans (le_max_left ..))
      refine hh.trans ?_
      have hratio : 1≤G/Real.log 2 := (le_div_iff₀ hlog2).mpr (by simpa using hG)
      have hpos : 0≤psiUpperU*orliczL 1 :=
        mul_nonneg (zero_le_one.trans (le_max_left ..)) (orliczL_pos zero_lt_one).le
      have hpre : 0≤(C+1)/Real.log 2+1 := by positivity
      have hcG : psiUpperU*orliczL 1 ≤ (psiUpperU*orliczL 1/Real.log 2)*G := by
        calc psiUpperU*orliczL 1 = (psiUpperU*orliczL 1/Real.log 2)*Real.log 2 := by field_simp [ne_of_gt hlog2]
          _ ≤ _ := mul_le_mul_of_nonneg_left hG (div_nonneg hpos hlog2.le)
      nlinarith [mul_nonneg hpre hG0.le]
  have hL := orliczL_pos hu0
  have hlow := orliczPsi_ge hu0
  change psiLowerConstant*(u^2/orliczL u) ≤ orliczPsi u at hlow
  have hK : ((C+1)/Real.log 2+1+psiUpperU*orliczL 1/Real.log 2) ≤
      growthLogConstant*psiLowerConstant := by
    apply (div_le_iff₀ psiLowerConstant_pos).mp
    exact le_max_right ..
  have hh := hbound.trans (mul_le_mul_of_nonneg_right hK hG0.le)
  have hf : u^2/orliczL u ≥ 0 := by positivity
  have hmul := mul_le_mul_of_nonneg_right hh hf
  have hfact : u^(r-2)*orliczL u*(u^2/orliczL u)=u^r := by
    calc u^(r-2)*orliczL u*(u^2/orliczL u) = u^(r-2)*u^2 := by
          field_simp [ne_of_gt hL] <;> ring
        _ = u^r := by
          rw [← Real.rpow_natCast (u) 2,← Real.rpow_add hu0]
          congr 1
          ring
  rw [hfact] at hmul
  rw [growthA_sq hr]
  change _ ≤ growthLogConstant*G*orliczPsi u
  calc u^r ≤ growthLogConstant*psiLowerConstant*G*(u^2/orliczL u) := hmul
    _ = growthLogConstant*G*(psiLowerConstant*(u^2/orliczL u)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by positivity)


noncomputable def endpointGrowthC : ℝ :=
  Real.sqrt (max (1/Real.log 2) growthLogConstant)

theorem endpointGrowthC_pos : 0 < endpointGrowthC := by
  unfold endpointGrowthC
  apply Real.sqrt_pos.mpr
  exact lt_of_lt_of_le (one_div_pos.mpr (Real.log_pos (by norm_num))) (le_max_left ..)

theorem partition_endpoint_controls_growth {H : Type*} [NormedAddCommGroup H]
    (r : ℝ) (hr : 2<r) (hr3 : r≤3) (m : ℕ→H) {n : ℕ}
    (π : Fin (n+1)→ℕ) :
    rPartition r m π ≤ ENNReal.ofReal (endpointGrowthC*growthA r) *
      luxPartition (orliczPsiAlpha 1) m π := by
  let D := endpointGrowthC*growthA r
  have hD : 0<D := mul_pos endpointGrowthC_pos (growthA_pos hr)
  have hlog2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hA := growthA_pos hr
  have hDC : growthLogConstant*(growthA r)^2 ≤ D^2 := by
    unfold D endpointGrowthC
    rw [mul_pow,Real.sq_sqrt (by
      exact le_trans (one_div_pos.mpr hlog2).le (le_max_left ..))]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _)
  have hD1 : 1≤D := by
    have hsq : 1≤D^2 := by
      unfold D endpointGrowthC
      rw [mul_pow,Real.sq_sqrt (le_trans (one_div_pos.mpr hlog2).le (le_max_left ..)),growthA_sq hr]
      calc (1:ℝ) = (1/Real.log 2)*Real.log 2 := by field_simp [ne_of_gt hlog2]
        _ ≤ _ := mul_le_mul (le_max_left ..) (log_two_le_log_growth_arg hr) hlog2.le
          ((one_div_pos.mpr hlog2).le.trans (le_max_left ..))
    nlinarith
  change rPartition r m π ≤ ENNReal.ofReal D * _
  rw [mul_comm]
  apply (ENNReal.div_le_iff_le_mul (Or.inl (ne_of_gt (ENNReal.ofReal_pos.mpr hD))) (Or.inl ENNReal.ofReal_ne_top)).mp
  apply le_sInf
  rintro _ ⟨b,hb,hmod,rfl⟩
  apply (ENNReal.div_le_iff_le_mul (Or.inl (ne_of_gt (ENNReal.ofReal_pos.mpr hD))) (Or.inl ENNReal.ofReal_ne_top)).mpr
  rw [← ENNReal.ofReal_mul hb.le]
  unfold rPartition
  apply ENNReal.ofReal_le_ofReal
  rw [psiAlpha_one_eq] at hmod
  have hnonneg (i : Fin n) : 0 ≤ increment m π i / b := div_nonneg (norm_nonneg _) hb.le
  have hpsi (i : Fin n) : 0≤orliczPsi (increment m π i/b) := by
    rw [← psiAlpha_one_eq]
    exact PsiAlpha_nonneg (by norm_num) (hnonneg i)
  have hpoint (i : Fin n) : orliczPsi (increment m π i/b)≤1 := by
    exact (Finset.single_le_sum (f:=fun j=>orliczPsi (increment m π j/b)) (fun j _ => hpsi j) (Finset.mem_univ i)).trans hmod
  have hsum : (∑ i : Fin n, increment m π i ^ r) ≤ b^r*(D^2) := by
    calc (∑ i : Fin n, increment m π i ^ r)
        = ∑ i : Fin n, b^r*(increment m π i/b)^r := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [← Real.mul_rpow hb.le (hnonneg i)]
          congr 1
          field_simp [hb.ne']
      _ ≤ ∑ i : Fin n, b^r*(D^2*orliczPsi (increment m π i/b)) := by
          apply Finset.sum_le_sum
          intro i hi
          exact mul_le_mul_of_nonneg_left ((psi_rpow_modular_control r _ hr hr3 (hnonneg i) (hpoint i)).trans
            (mul_le_mul_of_nonneg_right hDC (hpsi i))) (Real.rpow_nonneg hb.le _)
      _ = b^r * (D^2 * ∑ i : Fin n, orliczPsi (increment m π i/b)) := by
          rw [Finset.mul_sum,Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa using mul_le_mul_of_nonneg_left hmod (sq_nonneg D)) (Real.rpow_nonneg hb.le _)
  have hr0 : 0<r := by linarith
  calc (∑ i : Fin n, increment m π i ^ r)^(1/r) ≤ (b^r*(D^2))^(1/r) :=
      Real.rpow_le_rpow (Finset.sum_nonneg (fun i _=>Real.rpow_nonneg (norm_nonneg _) _)) hsum (one_div_pos.mpr hr0).le
    _ = b * D^(2/r) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hb.le _) (sq_nonneg D),← Real.rpow_mul hb.le,
          show r*(1/r)=1 by field_simp [ne_of_gt hr0],Real.rpow_one,← Real.rpow_natCast D 2,
          ← Real.rpow_mul hD.le]
        congr 2
        push_cast
        ring
    _ ≤ b*D := by
      apply mul_le_mul_of_nonneg_left _ hb.le
      calc D^(2/r) ≤ D^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hD1 ((div_le_one₀ hr0).mpr hr.le)
        _ = D := Real.rpow_one _

theorem actual_endpoint_controls_variation {H : Type*} [NormedAddCommGroup H]
    (r : ℝ) (hr : 2<r) (hr3 : r≤3) (m : ℕ→H) :
    variationR r m ≤ ENNReal.ofReal (endpointGrowthC*growthA r) *
      variationLux (orliczPsiAlpha 1) m := by
  unfold variationR variationLux
  rw [ENNReal.mul_iSup]
  refine iSup_le fun n => iSup_le fun π => ?_
  by_cases hπ : StrictMono π
  · rw [if_pos hπ]
    refine (partition_endpoint_controls_growth r hr hr3 m π).trans ?_
    apply le_iSup_of_le n
    rw [ENNReal.mul_iSup]
    apply le_iSup_of_le π
    simp [hπ]
  · simp [hπ]


theorem rPartition_antitone {H : Type*} [NormedAddCommGroup H] (m : ℕ→H)
    {n : ℕ} (π : Fin (n+1)→ℕ) {s r : ℝ} (hs : 0<s) (hsr : s≤r) :
    rPartition r m π ≤ rPartition s m π := by
  let B := (∑ i : Fin n, increment m π i ^ s)^(1/s)
  have hB0 : 0≤B := Real.rpow_nonneg (Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (norm_nonneg _) _)) _
  have hSum0 : 0 ≤ ∑ i : Fin n, increment m π i ^ s :=
    Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (norm_nonneg _) _)
  have hBs : B^s = ∑ i : Fin n, increment m π i ^ s := by
    unfold B
    rw [← Real.rpow_mul hSum0,
      show (1/s)*s=1 by field_simp [hs.ne'],Real.rpow_one]
  have hr : 0<r := hs.trans_le hsr
  have hinc (i : Fin n) : increment m π i ≤ B := by
    apply (Real.rpow_le_rpow_iff (norm_nonneg _) hB0 hs).mp
    rw [hBs]
    exact Finset.single_le_sum (f:=fun j=>increment m π j ^ s)
      (fun j _=>Real.rpow_nonneg (norm_nonneg _) _) (Finset.mem_univ i)
  by_cases hB : B=0
  · have hzero (i : Fin n) : increment m π i = 0 :=
      le_antisymm (by simpa [hB] using hinc i) (norm_nonneg _)
    unfold rPartition
    rw [show (∑ i : Fin n, increment m π i ^ r)=0 by simp [hzero,Real.zero_rpow hr.ne']]
    simp [Real.zero_rpow (ne_of_gt (inv_pos.mpr hr))]
  · have hBp : 0<B := lt_of_le_of_ne hB0 (Ne.symm hB)
    have hsum : ∑ i : Fin n, increment m π i ^ r ≤ B^r := by
      calc (∑ i : Fin n, increment m π i ^ r)
          = B^r * ∑ i : Fin n, (increment m π i/B)^r := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i hi
            rw [← Real.mul_rpow hB0 (div_nonneg (show 0 ≤ increment m π i from norm_nonneg _) hB0)]
            congr 1
            field_simp [hB]
        _ ≤ B^r * ∑ i : Fin n, (increment m π i/B)^s := by
          apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hB0 _)
          apply Finset.sum_le_sum
          intro i hi
          by_cases hz : increment m π i=0
          · simp [hz,Real.zero_rpow hr.ne',Real.zero_rpow hs.ne']
          · exact Real.rpow_le_rpow_of_exponent_ge
              (div_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)) hBp)
              ((div_le_one₀ hBp).mpr (hinc i)) hsr
        _ = B^r := by
          have hsum' : (∑ i : Fin n, (increment m π i/B)^s)=1 := by
            have hdiv (i : Fin n) : (increment m π i/B)^s=increment m π i ^ s/B^s :=
              Real.div_rpow (norm_nonneg _) hB0 s
            simp_rw [hdiv]
            rw [← Finset.sum_div, ← hBs,div_self (Real.rpow_pos_of_pos hBp s).ne']
          rw [hsum',mul_one]
    unfold rPartition
    change ENNReal.ofReal ((∑ i : Fin n, increment m π i ^ r)^(1/r)) ≤ ENNReal.ofReal B
    apply ENNReal.ofReal_le_ofReal
    refine (Real.rpow_le_rpow (Finset.sum_nonneg (fun i _=>Real.rpow_nonneg (norm_nonneg _) _)) hsum (by positivity)).trans ?_
    rw [← Real.rpow_mul hB0,show r*(1/r)=1 by field_simp [hr.ne'],Real.rpow_one]

theorem variationR_antitone {H : Type*} [NormedAddCommGroup H] (m : ℕ→H)
    {s r : ℝ} (hs : 0<s) (hsr : s≤r) :
    variationR r m ≤ variationR s m := by
  unfold variationR
  refine iSup_le fun n => iSup_le fun π => ?_
  by_cases hπ : StrictMono π
  · rw [if_pos hπ]
    apply le_iSup_of_le n
    apply le_iSup_of_le π
    rw [if_pos hπ]
    exact rPartition_antitone m π hs hsr
  · simp [hπ]

noncomputable def allGrowthC : ℝ :=
    endpointGrowthC * max 1 (growthA 3 / Real.sqrt (Real.log 2))

theorem actual_endpoint_controls_all_variation {H : Type*} [NormedAddCommGroup H]
    (r : ℝ) (hr : 2<r) (m : ℕ→H) :
    variationR r m ≤ ENNReal.ofReal (allGrowthC*growthA r) *
      variationLux (orliczPsiAlpha 1) m := by
  have hC := endpointGrowthC_pos
  have hA := growthA_pos hr
  have hL := Real.sqrt_pos.mpr (Real.log_pos (by norm_num : (1:ℝ)<2))
  by_cases hr3 : r≤3
  · refine (actual_endpoint_controls_variation r hr hr3 m).trans ?_
    apply mul_le_mul_right'
    apply ENNReal.ofReal_le_ofReal
    unfold allGrowthC
    have hmax := le_max_left 1 (growthA 3/Real.sqrt (Real.log 2))
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax hC.le) hA.le
    simpa using hh
  · refine (variationR_antitone m (show (0:ℝ)<3 by norm_num) (le_of_not_ge hr3)).trans
      ((actual_endpoint_controls_variation 3 (by norm_num) le_rfl m).trans ?_)
    apply mul_le_mul_right'
    apply ENNReal.ofReal_le_ofReal
    unfold allGrowthC
    have hlow := sqrt_log_two_le_growthA hr
    have hratio : growthA 3 / Real.sqrt (Real.log 2) * growthA r ≥ growthA 3 := by
      have hh := mul_le_mul_of_nonneg_left hlow (div_nonneg (growthA_nonneg (by norm_num : (2:ℝ)<3)) hL.le)
      rw [div_mul_cancel₀ _ hL.ne'] at hh
      exact hh
    have hh := mul_le_mul_of_nonneg_right (le_max_right 1 (growthA 3/Real.sqrt (Real.log 2))) hA.le
    nlinarith

end R256.Actual
