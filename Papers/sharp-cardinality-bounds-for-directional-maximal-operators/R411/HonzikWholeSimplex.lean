import R411.HonzikSpectral
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2400000

def honzikOrthant {n : ℕ} (σ : ℝ) : Set (DVec n) := {ξ | ∀ i,0 < ξ i/σ}

lemma honzikOrthant_measurable {n : ℕ} (σ : ℝ) : MeasurableSet (honzikOrthant (n:=n) σ) := by
  rw [show honzikOrthant (n:=n) σ=⋂ i : Fin n,{ξ : DVec n|0 < ξ i/σ} by ext ξ; simp [honzikOrthant]]
  exact MeasurableSet.iInter (fun i=>measurableSet_lt measurable_const ((EuclideanSpace.proj i).continuous.div_const _).measurable)

lemma honzikGridBox_iff {n : ℕ} {j : Fin n→ℤ} {σ : ℝ} (ξ : DVec n) :
    ξ ∈ honzikGridBox j σ ↔
      ξ ∈ honzikOrthant σ ∧ ∀ i,Int.log 2 (ξ i/σ)=j i := by
  constructor
  · intro h
    have hP (i : Fin n) : (2:ℝ)^(j i) ≤ ξ i/σ ∧ ξ i/σ < (2:ℝ)^(j i+1) := by
      have H := h i
      change 1 ≤ ξ i/(σ*honzikGridScale j i) ∧ ξ i/(σ*honzikGridScale j i) < 2 at H
      rw [← div_div] at H
      have h0 := honzikGridScale_pos j i
      have h1 := (le_div_iff₀ h0).1 H.1
      have h2 := (div_lt_iff₀ h0).1 H.2
      rw [one_mul] at h1
      rw [zpow_add₀ (by norm_num),zpow_one,mul_comm]
      exact ⟨h1,h2⟩
    have hO (i : Fin n) : 0 < ξ i/σ := (zpow_pos (by norm_num : (0:ℝ) < 2) _).trans_le (hP i).1
    refine ⟨hO,?_⟩
    intro i
    have H1 := (Int.zpow_le_iff_le_log (by norm_num : 1<(2:ℕ)) (hO i)).1 (hP i).1
    have H2 := (Int.lt_zpow_iff_log_lt (by norm_num : 1<(2:ℕ)) (hO i)).1 (hP i).2
    omega
  · rintro ⟨hO,hJ⟩ i
    have h1 := Int.zpow_log_le_self (by norm_num : 1<(2:ℕ)) (hO i)
    have h2 := Int.lt_zpow_succ_log_self (by norm_num : 1<(2:ℕ)) (ξ i/σ)
    rw [hJ i] at h1 h2
    change 1 ≤ ξ i/(σ*honzikGridScale j i) ∧ ξ i/(σ*honzikGridScale j i) < 2
    rw [← div_div]
    constructor
    · apply (le_div_iff₀ (honzikGridScale_pos j i)).2
      simpa [honzikGridScale] using h1
    · apply (div_lt_iff₀ (honzikGridScale_pos j i)).2
      rw [zpow_add₀ (by norm_num),zpow_one,mul_comm] at h2
      exact h2

lemma honzikGridBox_unique {n : ℕ} {j j' : Fin n→ℤ} {σ : ℝ} {ξ : DVec n}
    (h1 : ξ ∈ honzikGridBox j σ) (h2 : ξ ∈ honzikGridBox j' σ) : j=j' := by
  funext i
  exact ((honzikGridBox_iff ξ).1 h1).2 i |>.symm.trans (((honzikGridBox_iff ξ).1 h2).2 i)

lemma honzikGridBox_measurable {n : ℕ} (j : Fin n→ℤ) {σ : ℝ} (hσ : σ≠0) :
    MeasurableSet (honzikGridBox j σ) := by
  unfold honzikGridBox
  rw [honzikScaledBox_preimage _ (honzikGridScale_pos j) hσ]
  exact (honzikUnitBox_measurable n).preimage (ContinuousLinearEquiv.continuous _).measurable

lemma honzikGridBox_finite {n : ℕ} (j : Fin n→ℤ) {σ : ℝ} (hσ : σ≠0) :
    volume (honzikGridBox j σ) < ⊤ := by
  unfold honzikGridBox
  rw [honzikScaledBox_preimage _ (honzikGridScale_pos j) hσ]
  let B := honzikDiagonal (fun i=>(σ*honzikGridScale j i)⁻¹)
    (fun i=>inv_ne_zero (mul_ne_zero hσ (honzikGridScale_pos j i).ne'))
  change volume (B⁻¹' honzikUnitBox n) < ⊤
  rw [← Measure.map_apply B.continuous.measurable (honzikUnitBox_measurable n),actualLinearChange_map]
  simp only [Measure.smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (honzikUnitBox_finite n)

def honzikGridUnion {n : ℕ} (J : Finset (Fin n→ℤ)) (σ : ℝ) : Set (DVec n) :=
  {ξ | ∃ j ∈ J,ξ ∈ honzikGridBox j σ}

lemma honzikGridUnion_measurable {n : ℕ} (J : Finset (Fin n→ℤ)) {σ : ℝ} (hσ : σ≠0) :
    MeasurableSet (honzikGridUnion J σ) := by
  rw [show honzikGridUnion J σ=⋃ j : {j //j ∈ J},honzikGridBox j.val σ by ext ξ; simp [honzikGridUnion]]
  exact MeasurableSet.iUnion (fun j=>honzikGridBox_measurable j.val hσ)

lemma honzikGridUnion_subset_orthant {n : ℕ} (J : Finset (Fin n→ℤ)) (σ : ℝ) :
    honzikGridUnion J σ ⊆ honzikOrthant σ := by
  intro ξ h
  obtain ⟨j,hj,hξ⟩ := h
  exact ((honzikGridBox_iff ξ).1 hξ).1

def honzikGridCut (n N : ℕ) : Finset (Fin n→ℤ) :=
  Fintype.piFinset (fun _=>Finset.Icc (-(N:ℤ)) (N:ℤ))

lemma honzikGridCut_eventual {n : ℕ} (j : Fin n→ℤ) :
    ∀ᶠ N : ℕ in atTop,j ∈ honzikGridCut n N := by
  let M := ∑ i : Fin n,(j i).natAbs
  filter_upwards [eventually_ge_atTop M] with N hN
  apply Fintype.mem_piFinset.mpr
  intro i
  apply Finset.mem_Icc.mpr
  have hM : (j i).natAbs≤M := Finset.single_le_sum (f:=fun i=>(j i).natAbs) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
  have H := hM.trans hN
  rcases Int.natAbs_eq (j i) with h|h <;> omega

lemma honzikGridUnion_eventual {n : ℕ} {σ : ℝ} {ξ : DVec n} (hξ : ξ ∈ honzikOrthant σ) :
    ∀ᶠ N : ℕ in atTop,ξ ∈ honzikGridUnion (honzikGridCut n N) σ := by
  let j (i : Fin n) := Int.log 2 (ξ i/σ)
  have hj : ξ ∈ honzikGridBox j σ := (honzikGridBox_iff ξ).2 ⟨hξ,fun _=>rfl⟩
  filter_upwards [honzikGridCut_eventual j] with N hN
  exact ⟨j,hN,hj⟩

lemma honzikGrid_indicator_sum {n : ℕ} (J : Finset (Fin n→ℤ)) (σ : ℝ)
    {Z : Type*} [AddCommMonoid Z] (f : DVec n→Z) (ξ : DVec n) :
    ∑ j ∈ J,(honzikGridBox j σ).indicator f ξ = (honzikGridUnion J σ).indicator f ξ := by
  by_cases h : ξ ∈ honzikGridUnion J σ
  · obtain ⟨j,hj,hξ⟩ := h
    rw [indicator_of_mem (show ξ ∈ honzikGridUnion J σ from ⟨j,hj,hξ⟩),Finset.sum_eq_single_of_mem j hj,indicator_of_mem hξ]
    intro j' hj' hneq
    exact indicator_of_notMem (fun h'=>hneq (honzikGridBox_unique h' hξ)) _
  · rw [indicator_of_notMem h]
    exact Finset.sum_eq_zero (fun j hj=>indicator_of_notMem (fun hξ=>h ⟨j,hj,hξ⟩) _)

lemma honzikGrid_density_integrable {n : ℕ} (j : Fin n→ℤ) {σ : ℝ} (hσ : σ≠0) (u : ActualL2 n) :
    Integrable ((honzikGridBox j σ).indicator (fun ξ=>actualFourierL2 n u ξ)) := by
  rw [integrable_indicator_iff (honzikGridBox_measurable j hσ)]
  letI : IsFiniteMeasure (volume.restrict (honzikGridBox j σ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact honzikGridBox_finite j hσ⟩
  exact ((Lp.memLp (actualFourierL2 n u)).restrict _).integrable (by norm_num)

lemma honzikGrid_density_sq_sum {n : ℕ} (J : Finset (Fin n→ℤ)) {σ : ℝ} (hσ : σ≠0) (u : ActualL2 n) :
    ∑ j ∈ J,ENNReal.ofReal (∫ ξ,‖(honzikGridBox j σ).indicator (fun ξ=>actualFourierL2 n u ξ) ξ‖^2) ≤
      ENNReal.ofReal (‖u‖^2) := by
  let F (ξ : DVec n) := ‖actualFourierL2 n u ξ‖^2
  have hF : Integrable F := (Lp.memLp (actualFourierL2 n u)).integrable_norm_pow (by norm_num : (2:ℕ)≠0)
  have hG (j : Fin n→ℤ) : (fun ξ=>‖(honzikGridBox j σ).indicator (fun ξ=>actualFourierL2 n u ξ) ξ‖^2)=
      (honzikGridBox j σ).indicator F := by
    funext ξ
    by_cases h : ξ ∈ honzikGridBox j σ <;> simp [indicator_apply,h,F]
  simp_rw [hG]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j hj=>integral_nonneg (fun ξ=>by
    by_cases h : ξ ∈ honzikGridBox j σ <;> simp [indicator_apply,h,F,sq_nonneg]))]
  apply ENNReal.ofReal_le_ofReal
  rw [← (actualFourierL2 n).norm_map,actualL2_norm_sq_integral,← integral_finset_sum _
    (fun j hj=>hF.indicator (honzikGridBox_measurable j hσ))]
  apply integral_mono (integrable_finset_sum _ (fun j hj=>hF.indicator (honzikGridBox_measurable j hσ))) hF
  intro ξ
  dsimp only
  rw [honzikGrid_indicator_sum]
  by_cases h : ξ ∈ honzikGridUnion J σ <;> simp [indicator_apply,h,F,sq_nonneg]

lemma honzikForm_orthant_nonzero {n : ℕ} {a : Fin n→ℝ} (ha : ∀ i,0 ≤ a i)
    (hs : ∑ i,a i=1) {σ : ℝ} (hσ : σ≠0) {ξ : DVec n} (hξ : ξ ∈ honzikOrthant σ) :
    honzikSimplexForm a ξ≠0 := by
  have H := honzikScaleMass_pos a (fun i=>ξ i/σ) ha hs hξ
  rw [show (∑ i,a i*(ξ i/σ))=honzikSimplexForm a ξ/σ by
    rw [honzikSimplexForm_apply,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    ring] at H
  intro h
  rw [h,zero_div] at H
  exact (lt_irrefl _ H)

def honzikRestrictedSymbol {n : ℕ} (R : Set (DVec n)) (hR : MeasurableSet R)
    (a : Fin n→ℝ) (ha : ∀ i,0 ≤ a i) (hs : ∑ i,a i=1)
    (σ : ℝ) (hσ : σ≠0) (hRO : R ⊆ honzikOrthant σ)
    (A : ℝ) (m : ℝ→ℂ) (hm : ActualMikhlinCondition n A m) : ActualSymbol n where
  m := R.indicator (fun ξ=>m (honzikSimplexForm a ξ))
  C := A
  measurable := (hm.1.comp (honzikSimplexForm a).continuous.measurable).indicator hR
  bound ξ := by
    have h0 : 0 ≤ A := by
      have H := hm.2.2.2 0 (Nat.zero_le _) 1 (by norm_num)
      exact (norm_nonneg (m 1)).trans (by simpa using H)
    by_cases hξ : ξ ∈ R
    · rw [indicator_of_mem hξ]
      have H := hm.2.2.2 0 (Nat.zero_le _) (honzikSimplexForm a ξ) (honzikForm_orthant_nonzero ha hs hσ (hRO hξ))
      simpa using H
    · rw [indicator_of_notMem hξ,norm_zero]
      exact h0

/-- The genuine all-L² single-orthant simplex multiplier estimate, with
log^{n/2} family-size dependence. This closes the paper-specific analytic
receiver without assuming the general Honzík theorem. -/
theorem honzikOrthantFamily (n : ℕ) :
    ∃ C : ℝ,0 < C ∧ ∀ {Q : Type} [Fintype Q]
      (a : Q→Fin n→ℝ) (ha : ∀ q i,0 ≤ a q i) (hs : ∀ q,∑ i,a q i=1)
      (A : ℝ) (m : Q→ℝ→ℂ) (hm : ∀ q,ActualMikhlinCondition n A (m q))
      (σ : ℝ) (hσ : σ=1 ∨ σ=(-1)) (u : ActualL2 n),
       let R := honzikOrthant (n:=n) σ
       let T (q : Q) := honzikRestrictedSymbol R (honzikOrthant_measurable σ) (a q) (ha q) (hs q)
         σ (show σ≠0 by rcases hσ with rfl|rfl <;> norm_num) (fun _ h=>h) A (m q) (hm q)
       actualOutputLp 2 (fun x=>⨆ q : Q,‖actualFourierMultiplier (T q) u x‖ₑ) ≤
        ENNReal.ofReal (C*A*(Real.log (2+(Fintype.card Q:ℝ)))^((n:ℝ)/2))*ENNReal.ofReal ‖u‖ := by
  obtain ⟨D,hD,hBound⟩ := honzikFiniteGrid_log n
  refine ⟨Real.sqrt D,Real.sqrt_pos.2 hD,?_⟩
  intro Q inst a ha hs A m hm σ hσ u R T
  have hσ0 : σ≠0 := by rcases hσ with rfl|rfl <;> norm_num
  by_cases hQ : Nonempty Q
  · let s : Finset Q := Finset.univ
    have hNE : s.Nonempty := Finset.univ_nonempty_iff.2 hQ
    let J (N : ℕ) := honzikGridCut n N
    let w (j : Fin n→ℤ) := (honzikGridBox j σ).indicator (fun ξ=>actualFourierL2 n u ξ)
    let Tn (N : ℕ) (q : Q) := honzikRestrictedSymbol (honzikGridUnion (J N) σ)
      (honzikGridUnion_measurable (J N) hσ0) (a q) (ha q) (hs q) σ hσ0
      (honzikGridUnion_subset_orthant (J N) σ) A (m q) (hm q)
    have hA : 0 ≤ A := (T hQ.some).C_nonneg
    have hw (j : Fin n→ℤ) : Integrable (w j) := honzikGrid_density_integrable j hσ0 u
    have hw2 (j : Fin n→ℤ) : MemLp (w j) 2 volume :=
      (Lp.memLp (actualFourierL2 n u)).indicator (honzikGridBox_measurable j hσ0)
    have hS (j : Fin n→ℤ) (ξ : DVec n) (hξ : ξ ∉ honzikGridBox j σ) : w j ξ=0 :=
      indicator_of_notMem hξ _
    have hEq (N : ℕ) (q : Q) (ξ : DVec n) :
        (∑ j ∈ J N,m q (honzikSimplexForm (a q) ξ)*w j ξ) =
          (Tn N q).m ξ*actualFourierL2 n u ξ := by
      rw [← Finset.mul_sum]
      unfold w
      rw [honzikGrid_indicator_sum]
      unfold Tn honzikRestrictedSymbol
      simp only
      by_cases hξ : ξ ∈ honzikGridUnion (J N) σ <;> simp [indicator_apply,hξ]
    have hInv (N : ℕ) (q : Q) :
        (𝓕⁻ (fun ξ=>∑ j ∈ J N,m q (honzikSimplexForm (a q) ξ)*w j ξ)) =ᵐ[volume]
          actualFourierMultiplier (Tn N q) u := by
      have hI : Integrable (fun ξ=>∑ j ∈ J N,m q (honzikSimplexForm (a q) ξ)*w j ξ) :=
        integrable_finset_sum _ (fun j hj=>honzikBlockDensity_integrable (ha q) (hs q)
          (honzikGridScale_pos j) hσ0 (hm q) (w j) (hw j) (hS j))
      have hL2 : MemLp (fun ξ=>∑ j ∈ J N,m q (honzikSimplexForm (a q) ξ)*w j ξ) 2 volume := by
        simp_rw [hEq]
        exact actualSymbol_mul_memLp (Tn N q) (actualFourierL2 n u)
      have H := honzikInverse_ae hI hL2
      have hEqL : hL2.toLp _ = actualSymbolMul (Tn N q) (actualFourierL2 n u) := by
        apply Lp.ext
        filter_upwards [hL2.coeFn_toLp,actualSymbolMul_ae (Tn N q) (actualFourierL2 n u)] with ξ h1 h2
        rw [h1,h2,hEq]
      rw [hEqL] at H
      exact H
    let C := Real.sqrt D*A*(Real.log (2+(Fintype.card Q:ℝ)))^((n:ℝ)/2)
    have hlog : 0 ≤ Real.log (2+(Fintype.card Q:ℝ)) := Real.log_nonneg (by linarith [show 0 ≤ (Fintype.card Q:ℝ) by positivity])
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hFinite (N : ℕ) : actualOutputLp 2 (actualFamilyMax (fun q=>actualFourierMultiplier (Tn N q) u))
        ≤ ENNReal.ofReal C*ENNReal.ofReal ‖u‖ := by
      have H := hBound s rfl hNE a ha hs A m hm (J N) σ hσ w (fun j hj=>hw j)
          (fun j hj=>hw2 j) (fun j hj=>hS j)
      have hL : honzikFamilyEnergy s hNE (fun q=>𝓕⁻ (fun ξ=>∑ j ∈ J N,m q (honzikSimplexForm (a q) ξ)*w j ξ)) =
          ∫⁻ x,(actualFamilyMax (fun q=>actualFourierMultiplier (Tn N q) u) x)^2 := by
        unfold honzikFamilyEnergy actualFamilyMax
        apply lintegral_congr_ae
        filter_upwards [ae_all_iff.mpr (hInv N)] with x hx
        simp_rw [hx]
        exact honzikMaxSq_iSup hNE _
      rw [hL,show (s.card:ℝ)=(Fintype.card Q:ℝ) by simp [s]] at H
      have HH := H.trans (mul_le_mul_left' (honzikGrid_density_sq_sum (J N) hσ0 u) _)
      have hLogPow : ((Real.log (2+(Fintype.card Q:ℝ)))^((n:ℝ)/2))^2 =
          (Real.log (2+(Fintype.card Q:ℝ)))^n := by
        rw [← Real.rpow_natCast,← Real.rpow_mul hlog,show (↑(2:ℕ):ℝ)=2 by norm_num,show (n:ℝ)/2*(2:ℝ)=n by ring,Real.rpow_natCast]
      have hCP : C^2=D*A^2*(Real.log (2+(Fintype.card Q:ℝ)))^n := by
        unfold C
        rw [mul_pow,mul_pow,Real.sq_sqrt hD.le,hLogPow]
      rw [← hCP,ENNReal.ofReal_pow hC,ENNReal.ofReal_pow (norm_nonneg u),← mul_pow] at HH
      have HT := ENNReal.rpow_le_rpow HH (show 0 ≤ (1/2:ℝ) by norm_num)
      rw [← ENNReal.rpow_natCast _ 2,← ENNReal.rpow_mul] at HT
      norm_num at HT
      simpa [actualOutputLp,ENNReal.rpow_ofNat] using HT
    have hConv (q : Q) : Tendsto (fun N=>actualFourierMultiplier (Tn N q) u) atTop
        (nhds (actualFourierMultiplier (T q) u)) := by
      apply actualMultiplier_tendsto_of_symbols _ _ A hA (fun _=>le_rfl) le_rfl
      filter_upwards with ξ
      by_cases hξ : ξ ∈ R
      · have H := honzikGridUnion_eventual (show ξ ∈ honzikOrthant σ from hξ)
        exact tendsto_const_nhds.congr' (H.mono (fun N hN=>by
          dsimp [Tn,T,honzikRestrictedSymbol]
          rw [indicator_of_mem hN,indicator_of_mem hξ]))
      · have H (N : ℕ) : ξ ∉ honzikGridUnion (J N) σ :=
          fun h=>hξ (honzikGridUnion_subset_orthant (J N) σ h)
        exact tendsto_const_nhds.congr' (Eventually.of_forall (fun N=>by
          dsimp [Tn,T,honzikRestrictedSymbol]
          rw [indicator_of_notMem (H N),indicator_of_notMem hξ]))
    exact actualFamily_bound_closed (fun N q=>actualFourierMultiplier (Tn N q) u)
      (fun q=>actualFourierMultiplier (T q) u) hConv _ hFinite
  · letI : IsEmpty Q := not_nonempty_iff.mp hQ
    simp [actualOutputLp]

end
end R411

