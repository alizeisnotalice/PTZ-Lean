import R411.HonzikDecay
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2400000

/-- Positive extended sums may include the root and every successive child. -/
lemma honzikTsum_zero_succ (f : ℕ→ℝ≥0∞) : f 0+(∑' k,f (k+1))=∑' k,f k := by
  rw [ENNReal.tsum_eq_iSup_nat,ENNReal.add_iSup,ENNReal.tsum_eq_iSup_nat' (tendsto_add_atTop_nat 1)]
  congr 1
  funext k
  rw [Finset.sum_range_succ']
  exact add_comm _ _

lemma honzikChoice_mul_integrable {n : ℕ} {w : DInput n} (hw : Integrable w)
    (v : DVec n) (L : ℝ) (hL : 0 < L) (k : ℕ) :
    Integrable (fun ξ=>honzikPhaseChoice L k (inner ℝ ξ v)*w ξ) :=
  hw.bdd_mul ((honzikPhaseChoice_continuous L k).comp (continuous_id.inner continuous_const)).aestronglyMeasurable
    ⟨1,fun ξ=>honzikPhaseChoice_norm_le hL k _⟩

def honzikChoiceOp {n : ℕ} (h : DVec n→ℂ) (v : DVec n) (L : ℝ) (k : ℕ) : DVec n→ℂ :=
  if k=0 then honzikSlideAvg h v L else honzikSlideDiff h v (L/(2:ℝ)^k)

lemma honzikChoiceOp_inverse {n : ℕ} {w : DInput n} (hw : Integrable w)
    (v : DVec n) (L : ℝ) (hL : 0 < L) (k : ℕ) :
    honzikChoiceOp (𝓕⁻ w) v L k=𝓕⁻ (fun ξ=>honzikPhaseChoice L k (inner ℝ ξ v)*w ξ) := by
  unfold honzikChoiceOp honzikPhaseChoice
  by_cases hk : k=0
  · simp_rw [if_pos hk]
    exact honzikSlideAvg_inverse hw v L hL
  · simp_rw [if_neg hk]
    exact honzikSlideDiff_inverse hw v _ (by positivity)

/-- Multiparameter physical receiver exactly equals the spectral product
Haar family energy over the full countable multiindex grid. Every term
is a true Fourier integral; the equality follows from actual Fubini
one-direction identities, including all coarse and fine choices. -/
theorem honzikProductEnergy_inverse {n : ℕ} {I : Type*} (s : Finset I) (hs : s.Nonempty)
    (m : ℕ) (v : Fin m→DVec n) (L : Fin m→ℝ) (hL : ∀ i,0 < L i)
    (w : I→DInput n) (hw : ∀ i,Integrable (w i)) :
    honzikProductEnergy s hs (List.ofFn (fun i=>(v i,L i))) (fun i=>𝓕⁻ (w i)) =
      ∑' k : Fin m→ℕ,honzikFamilyEnergy s hs
       (fun q=>𝓕⁻ (fun ξ=>(∏ i : Fin m,honzikPhaseChoice (L i) (k i) (inner ℝ ξ (v i)))*w q ξ)) := by
  induction m generalizing w with
  | zero =>
    rw [show List.ofFn (fun i : Fin 0=>(v i,L i))=[] by rfl,honzikProductEnergy]
    simp
  | succ m IH =>
    rw [List.ofFn_succ,honzikProductEnergy]
    let H (k : ℕ) := honzikProductEnergy s hs (List.ofFn (fun i : Fin m=>(v i.succ,L i.succ)))
      (fun q=>honzikChoiceOp (𝓕⁻ (w q)) (v 0) (L 0) k)
    change _ = _
    have hE : H 0+(∑' k : ℕ,H (k+1))=
        (honzikProductEnergy s hs (List.ofFn (fun i : Fin m=>(v i.succ,L i.succ)))
          (fun q=>honzikSlideAvg (𝓕⁻ (w q)) (v 0) (L 0)))+
        ∑' k : ℕ,honzikProductEnergy s hs (List.ofFn (fun i : Fin m=>(v i.succ,L i.succ)))
          (fun q=>honzikSlideDiff (𝓕⁻ (w q)) (v 0) (L 0/(2:ℝ)^(k+1))) := by
      simp [H,honzikChoiceOp]
    rw [← hE,honzikTsum_zero_succ]
    have hH (k : ℕ) : H k=∑' z : Fin m→ℕ,honzikFamilyEnergy s hs
        (fun q=>𝓕⁻ (fun ξ=>(∏ i : Fin m,honzikPhaseChoice (L i.succ) (z i) (inner ℝ ξ (v i.succ)))*
          (honzikPhaseChoice (L 0) k (inner ℝ ξ (v 0))*w q ξ))) := by
      unfold H
      simp_rw [honzikChoiceOp_inverse (hw _) _ _ (hL 0)]
      exact IH (fun i=>v i.succ) (fun i=>L i.succ) (fun i=>hL i.succ) _
        (fun q=>honzikChoice_mul_integrable (hw q) _ _ (hL 0) k)
    simp_rw [hH]
    rw [← ENNReal.tsum_prod,← (Fin.consEquiv (fun _ : Fin (m+1)=>ℕ)).tsum_eq]
    congr 1
    funext k
    obtain ⟨k,z⟩ := k
    congr 1
    funext q
    congr 1
    funext x
    congr 1
    funext ξ
    rw [Fin.prod_univ_succ]
    simp only [Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
    ring

/-- Product of independent multiplicative dyadic clock budgets. -/
lemma honzikTsum_decay_product (n : ℕ) (u : Fin n→ℤ) :
    (∑' k : Fin n→ℕ,ENNReal.ofReal (∏ i : Fin n,honzikDecay (u i-(k i:ℤ)))) ≤ (4:ℝ≥0∞)^n := by
  induction n with
  | zero => simp
  | succ n IH =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1)=>ℕ)).tsum_eq]
    let F (k : ℕ) (z : Fin n→ℕ) := ENNReal.ofReal (honzikDecay (u 0-(k:ℤ))) *
      ENNReal.ofReal (∏ i : Fin n,honzikDecay (u i.succ-(z i:ℤ)))
    have hEq : (∑' c : ℕ × (Fin n→ℕ),ENNReal.ofReal (∏ i : Fin (n+1),
        honzikDecay (u i-(((Fin.consEquiv (fun _ : Fin (n+1)=>ℕ)) c i):ℤ)))) =
        ∑' c : ℕ × (Fin n→ℕ),F c.1 c.2 := by
      congr 1
      funext c
      rw [Fin.prod_univ_succ]
      simp only [Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
      simp only [Fin.cons_succ,ENNReal.ofReal_mul (honzikDecay_nonneg _)]
      rfl
    rw [hEq,ENNReal.tsum_prod (f:=F)]
    unfold F
    simp_rw [ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right,pow_succ,mul_comm ((4:ℝ≥0∞)^n)]
    exact mul_le_mul' (honzikDecay_tsum _) (IH (fun i=>u i.succ))

/-- Weighted finite Cauchy–Schwarz for a maximum over arbitrarily many
labels. It pays the true sum of spectral interaction weights, not their
cardinality. -/
lemma honzikWeighted_maxSq {I J : Type*} (s : Finset I) (hs : s.Nonempty)
    (t : Finset J) (p : J→ℝ) (hp : ∀ j ∈ t,0 < p j) (g : J→I→ℂ) :
    honzikComplexMaxSq s hs (fun i=>∑ j ∈ t,g j i) ≤
      (∑ j ∈ t,p j)*(∑ j ∈ t,honzikComplexMaxSq s hs (g j)/p j) := by
  apply Finset.sup'_le hs
  intro i hi
  have hT := norm_sum_le (s:=t) (f:=fun j=>g j i)
  have hS := pow_le_pow_left₀ (norm_nonneg _) hT 2
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq t (fun j=>Real.sqrt (p j)) (fun j=>‖g j i‖/Real.sqrt (p j))
  have hEq : (∑ j ∈ t,Real.sqrt (p j)*(‖g j i‖/Real.sqrt (p j)))=∑ j ∈ t,‖g j i‖ := by
    apply Finset.sum_congr rfl
    intro j hj
    field_simp [Real.sqrt_ne_zero'.mpr (hp j hj)]
  rw [hEq] at hCS
  have h1 : (∑ j ∈ t,(Real.sqrt (p j))^2)=∑ j ∈ t,p j := by
    exact Finset.sum_congr rfl (fun j hj=>Real.sq_sqrt (hp j hj).le)
  have h2 : (∑ j ∈ t,(‖g j i‖/Real.sqrt (p j))^2)=∑ j ∈ t,‖g j i‖^2/p j := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [div_pow,Real.sq_sqrt (hp j hj).le]
  rw [h1,h2] at hCS
  exact hS.trans (hCS.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun j hj=>div_le_div_of_nonneg_right (Finset.le_sup' (fun q=>‖g j q‖^2) hi) (hp j hj).le))
    (Finset.sum_nonneg (fun j hj=>(hp j hj).le))))

/-- Integration of the weighted family max inequality. -/
lemma honzikWeighted_familyEnergy {n : ℕ} {I J : Type*} (s : Finset I) (hs : s.Nonempty)
    (t : Finset J) (p : J→ℝ) (hp : ∀ j ∈ t,0 < p j)
    (g : J→I→DVec n→ℂ) (hg : ∀ j ∈ t,∀ i,Continuous (g j i)) :
    honzikFamilyEnergy s hs (fun i x=>∑ j ∈ t,g j i x) ≤
      ENNReal.ofReal (∑ j ∈ t,p j)*(∑ j ∈ t,honzikFamilyEnergy s hs (g j)/ENNReal.ofReal (p j)) := by
  have hP (x : DVec n) := ENNReal.ofReal_le_ofReal (honzikWeighted_maxSq s hs t p hp (fun j i=>g j i x))
  have hN : 0 ≤ ∑ j ∈ t,p j := Finset.sum_nonneg (fun j hj=>(hp j hj).le)
  have hE (x : DVec n) :
      ENNReal.ofReal ((∑ j ∈ t,p j)*(∑ j ∈ t,honzikComplexMaxSq s hs (fun i=>g j i x)/p j)) =
      ENNReal.ofReal (∑ j ∈ t,p j)*(∑ j ∈ t,ENNReal.ofReal (honzikComplexMaxSq s hs (fun i=>g j i x))/ENNReal.ofReal (p j)) := by
    rw [ENNReal.ofReal_mul hN,ENNReal.ofReal_sum_of_nonneg (fun j hj=>div_nonneg (honzikComplexMaxSq_nonneg s hs _) (hp j hj).le)]
    congr 1
    exact Finset.sum_congr rfl (fun j hj=>ENNReal.ofReal_div_of_pos (hp j hj))
  have H := lintegral_mono (μ:=volume) (fun x=>(hP x).trans_eq (hE x))
  have hMeas (j : J) (hj : j ∈ t) :
      Measurable (fun x=>ENNReal.ofReal (honzikComplexMaxSq s hs (fun i=>g j i x))/ENNReal.ofReal (p j)) :=
    (honzikFamilyMax_measurable s hs (g j) (hg j hj)).div_const _
  rw [lintegral_const_mul _ (Finset.measurable_sum _ hMeas),lintegral_finset_sum _ hMeas] at H
  have hL (j : J) (hj : j ∈ t) :
      (∫⁻ x,ENNReal.ofReal (honzikComplexMaxSq s hs (fun i=>g j i x))/ENNReal.ofReal (p j)) =
      honzikFamilyEnergy s hs (g j)/ENNReal.ofReal (p j) := by
    simp_rw [div_eq_mul_inv]
    exact lintegral_mul_const _ (honzikFamilyMax_measurable s hs _ (hg j hj))
  exact H.trans_eq (by congr 1; exact Finset.sum_congr rfl hL)

lemma honzikBlockDensity_eq {n : ℕ} {a r : Fin n→ℝ} (ha : ∀ i,0 ≤ a i)
    (hs : ∑ i,a i=1) (hr : ∀ i,0 < r i) {σ : ℝ} (hσ : σ≠0) {A : ℝ}
    {m : ℝ→ℂ} (hm : ActualMikhlinCondition n A m)
    (w : DInput n) (hS : ∀ ξ ∉ honzikScaledBox r σ,w ξ=0) (ξ : DVec n) :
    m (honzikSimplexForm a ξ)*w ξ =
      (honzikScaledBlockSymbol a r ha hs hr σ hσ A m hm).m ξ*w ξ := by
  rw [honzikScaledBlockSymbol_apply]
  by_cases hξ : ξ ∈ honzikScaledBox r σ
  · rw [indicator_of_mem hξ]
  · rw [hS ξ hξ,mul_zero,mul_zero]

lemma honzikBlockDensity_integrable {n : ℕ} {a r : Fin n→ℝ} (ha : ∀ i,0 ≤ a i)
    (hs : ∑ i,a i=1) (hr : ∀ i,0 < r i) {σ : ℝ} (hσ : σ≠0) {A : ℝ}
    {m : ℝ→ℂ} (hm : ActualMikhlinCondition n A m)
    (w : DInput n) (hw : Integrable w) (hS : ∀ ξ ∉ honzikScaledBox r σ,w ξ=0) :
    Integrable (fun ξ=>m (honzikSimplexForm a ξ)*w ξ) := by
  simp_rw [honzikBlockDensity_eq ha hs hr hσ hm w hS]
  let T := honzikScaledBlockSymbol a r ha hs hr σ hσ A m hm
  exact hw.bdd_mul T.measurable.aestronglyMeasurable ⟨A,T.bound⟩

/-- Frequency input supported on a true signed anisotropic box. The local
family bound pays the actual box L² energy, with all coefficients and symbols
quantified. -/
theorem honzikScaledDensity_family (n : ℕ) :
    ∃ C : ℝ,0 < C ∧ ∀ {Q : Type} [Fintype Q] (s : Finset Q) (hsQ : s=Finset.univ) (hne : s.Nonempty)
      (a : Q→Fin n→ℝ) (ha : ∀ q i,0 ≤ a q i) (hs : ∀ q,∑ i,a q i=1)
      (r : Fin n→ℝ) (hr : ∀ i,0 < r i) (σ : ℝ) (hσ : σ≠0)
      (A : ℝ) (m : Q→ℝ→ℂ) (hm : ∀ q,ActualMikhlinCondition n A (m q))
      (w : DInput n) (hw : Integrable w) (hw2 : MemLp w 2 volume)
      (hS : ∀ ξ ∉ honzikScaledBox r σ,w ξ=0),
        honzikFamilyEnergy s hne (fun q=>𝓕⁻ (fun ξ=>m q (honzikSimplexForm (a q) ξ)*w ξ))
          ≤ ENNReal.ofReal (C*A^2)*ENNReal.ofReal (∫ ξ,‖w ξ‖^2) := by
  obtain ⟨C,hC,hBound⟩ := honzikScaledBlock_family n
  refine ⟨C,hC,?_⟩
  intro Q inst s hsQ hne a ha hs r hr σ hσ A m hm w hw hw2 hS
  let u := (actualFourierL2 n).symm (hw2.toLp w)
  let T (q : Q) := honzikScaledBlockSymbol (a q) r (ha q) (hs q) hr σ hσ A (m q) (hm q)
  have hE (q : Q) : (𝓕⁻ (fun ξ=>m q (honzikSimplexForm (a q) ξ)*w ξ))=ᵐ[volume] actualFourierMultiplier (T q) u := by
    have hI := honzikBlockDensity_integrable (ha q) (hs q) hr hσ (hm q) w hw hS
    have hL2 : MemLp (fun ξ=>m q (honzikSimplexForm (a q) ξ)*w ξ) 2 volume := by
      simp_rw [honzikBlockDensity_eq (ha q) (hs q) hr hσ (hm q) w hS]
      exact hw2.of_le_mul ((T q).measurable.aestronglyMeasurable.mul hw2.1)
        (Eventually.of_forall (fun ξ=>by rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((T q).bound ξ) (norm_nonneg _)))
    have H := honzikInverse_ae hI hL2
    have hEq : hL2.toLp _ = actualSymbolMul (T q) (actualFourierL2 n u) := by
      apply Lp.ext
      have hf : (actualFourierL2 n u : DVec n→ℂ)=ᵐ[volume] w := by
        unfold u
        rw [LinearIsometryEquiv.apply_symm_apply]
        exact hw2.coeFn_toLp
      filter_upwards [hL2.coeFn_toLp,actualSymbolMul_ae (T q) (actualFourierL2 n u),hf] with ξ h1 h2 h3
      rw [h1,h2,h3]
      exact honzikBlockDensity_eq (ha q) (hs q) hr hσ (hm q) w hS ξ
    rw [hEq] at H
    exact H
  have hLeft : honzikFamilyEnergy s hne (fun q=>𝓕⁻ (fun ξ=>m q (honzikSimplexForm (a q) ξ)*w ξ)) =
      ∫⁻ x : DVec n,(⨆ q : Q,‖actualFourierMultiplier (T q) u x‖ₑ)^2 := by
    unfold honzikFamilyEnergy
    apply lintegral_congr_ae
    filter_upwards [ae_all_iff.mpr hE] with x hx
    simp_rw [hx]
    subst s
    exact honzikMaxSq_iSup hne _
  rw [hLeft]
  have H := hBound a ha hs r hr σ hσ A m hm u
  have hU : ‖u‖^2=∫ ξ,‖w ξ‖^2 := by
    dsimp [u]
    rw [LinearIsometryEquiv.norm_map,actualL2_norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [hw2.coeFn_toLp] with ξ hξ
    rw [hξ]
  rw [← ENNReal.ofReal_pow (norm_nonneg u),hU] at H
  exact H

def honzikGridScale {n : ℕ} (j : Fin n→ℤ) (i : Fin n) : ℝ := (2:ℝ)^(j i)

lemma honzikGridScale_pos {n : ℕ} (j : Fin n→ℤ) (i : Fin n) : 0 < honzikGridScale j i := by
  unfold honzikGridScale
  positivity

def honzikGridBox {n : ℕ} (j : Fin n→ℤ) (σ : ℝ) := honzikScaledBox (honzikGridScale j) σ

lemma honzikGridBox_abs {n : ℕ} {j : Fin n→ℤ} {σ : ℝ} (hσ : σ=1 ∨ σ=(-1)) {ξ : DVec n}
    (hξ : ξ ∈ honzikGridBox j σ) (i : Fin n) :
    (2:ℝ)^(j i) ≤ |ξ i| ∧ |ξ i|≤2*(2:ℝ)^(j i) := by
  have hP := honzikGridScale_pos j i
  have h := hξ i
  change 1≤ξ i/(σ*honzikGridScale j i) ∧ ξ i/(σ*honzikGridScale j i)<2 at h
  rcases hσ with rfl|rfl
  · simp only [one_mul] at h
    have h1 := (le_div_iff₀ hP).1 h.1
    have h2 := (div_lt_iff₀ hP).1 h.2
    rw [one_mul] at h1
    rw [abs_of_nonneg (by linarith)]
    exact ⟨h1,h2.le⟩
  · simp only [neg_one_mul,div_neg_eq_neg_div] at h
    have h1 : 1≤(-ξ i)/honzikGridScale j i := by rw [neg_div]; exact h.1
    have h2 : (-ξ i)/honzikGridScale j i<2 := by rw [neg_div]; exact h.2
    have H1 := (le_div_iff₀ hP).1 h1
    have H2 := (div_lt_iff₀ hP).1 h2
    rw [one_mul] at H1
    rw [abs_of_nonpos (by linarith)]
    exact ⟨H1,H2.le⟩

def honzikGridInteraction {n : ℕ} (M : ℤ) (j : Fin n→ℤ) (k : Fin n→ℕ) : ℝ :=
  ∏ i : Fin n,honzikDecay (j i+M-(k i:ℤ))

lemma honzikGridInteraction_pos {n : ℕ} (M : ℤ) (j : Fin n→ℤ) (k : Fin n→ℕ) :
    0 < honzikGridInteraction M j k := Finset.prod_pos (fun _ _=>honzikDecay_pos _)

def honzikGridPhase {n : ℕ} (M : ℤ) (k : Fin n→ℕ) (ξ : DVec n) : ℂ :=
  ∏ i : Fin n,honzikPhaseChoice ((2:ℝ)^M) (k i) (ξ i)

lemma honzikGridPhase_continuous {n : ℕ} (M : ℤ) (k : Fin n→ℕ) :
    Continuous (honzikGridPhase M k) := by
  unfold honzikGridPhase
  exact continuous_finset_prod _ (fun i hi=>(honzikPhaseChoice_continuous _ _).comp (EuclideanSpace.proj i).continuous)

lemma honzikGridPhase_norm_le {n : ℕ} (M : ℤ) (k : Fin n→ℕ) (ξ : DVec n) :
    ‖honzikGridPhase M k ξ‖ ≤ 1 := by
  unfold honzikGridPhase
  rw [norm_prod]
  exact Finset.prod_le_one (fun _ _=>norm_nonneg _) (fun _ _=>honzikPhaseChoice_norm_le (by positivity) _ _)

lemma honzikGridPhase_decay {n : ℕ} (M : ℤ) (j : Fin n→ℤ) (k : Fin n→ℕ)
    (hM : ∀ i,0 ≤ j i+M) {σ : ℝ} (hσ : σ=1 ∨ σ=(-1)) {ξ : DVec n} (hξ : ξ ∈ honzikGridBox j σ) :
    ‖honzikGridPhase M k ξ‖ ≤ (2*Real.pi)^n*honzikGridInteraction M j k := by
  unfold honzikGridPhase honzikGridInteraction
  rw [norm_prod]
  calc
    _ ≤ ∏ i : Fin n,(2*Real.pi)*honzikDecay (j i+M-(k i:ℤ)) :=
      Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun i hi=>honzikPhaseChoice_decay M (j i) (hM i) (k i) _ (honzikGridBox_abs hσ hξ i))
    _ = _ := by rw [Finset.prod_mul_distrib]; simp

lemma honzikGridPhase_mul_integrable {n : ℕ} {w : DInput n} (hw : Integrable w) (M : ℤ) (k : Fin n→ℕ) :
    Integrable (fun ξ=>honzikGridPhase M k ξ*w ξ) :=
  hw.bdd_mul (honzikGridPhase_continuous M k).aestronglyMeasurable ⟨1,honzikGridPhase_norm_le M k⟩

lemma honzikGridPhase_mul_memLp {n : ℕ} {w : DInput n} (hw : MemLp w 2 volume) (M : ℤ) (k : Fin n→ℕ) :
    MemLp (fun ξ=>honzikGridPhase M k ξ*w ξ) 2 volume :=
  hw.of_le_mul ((honzikGridPhase_continuous M k).aestronglyMeasurable.mul hw.1)
    (Eventually.of_forall (fun ξ=>by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (honzikGridPhase_norm_le M k ξ) (norm_nonneg _)))

lemma honzikGridPhase_energy {n : ℕ} (M : ℤ) (j : Fin n→ℤ) (k : Fin n→ℕ)
    (hM : ∀ i,0 ≤ j i+M) {σ : ℝ} (hσ : σ=1 ∨ σ=(-1)) {w : DInput n} (hw : MemLp w 2 volume)
    (hS : ∀ ξ ∉ honzikGridBox j σ,w ξ=0) :
    (∫ ξ,‖honzikGridPhase M k ξ*w ξ‖^2) ≤
      ((2*Real.pi)^n*honzikGridInteraction M j k)^2*(∫ ξ,‖w ξ‖^2) := by
  rw [← integral_const_mul]
  apply integral_mono ((honzikGridPhase_mul_memLp hw M k).integrable_norm_pow (by norm_num : (2:ℕ)≠0))
    ((hw.integrable_norm_pow (by norm_num : (2:ℕ)≠0)).const_mul _)
  intro ξ
  dsimp only
  rw [norm_mul,mul_pow]
  by_cases hξ : ξ ∈ honzikGridBox j σ
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (honzikGridPhase_decay M j k hM hσ hξ) _) (sq_nonneg _)
  · simp [hS ξ hξ]

lemma honzikInverse_sum {n : ℕ} {J : Type*} (s : Finset J) (f : J→DInput n)
    (hf : ∀ j ∈ s,Integrable (f j)) (x : DVec n) :
    𝓕⁻ (fun ξ=>∑ j ∈ s,f j ξ) x=∑ j ∈ s,𝓕⁻ (f j) x := by
  simp only [Real.fourierIntegralInv_eq',smul_eq_mul,Finset.mul_sum]
  exact integral_finset_sum _ (fun j hj=>(hf j hj).bdd_mul
    ((honzikPhase_continuous.comp (continuous_id.inner continuous_const)).aestronglyMeasurable)
    ⟨1,fun ξ=>by change ‖honzikPhase _‖≤1; simp⟩)

lemma honzikTsum_finset_sum {J K : Type*} (s : Finset J) (f : J→K→ℝ≥0∞) :
    (∑' k,∑ j ∈ s,f j k)=∑ j ∈ s,∑' k,f j k := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj IH =>
    simp_rw [Finset.sum_insert hj,ENNReal.tsum_add,IH]

/-- The full finite dyadic grid spectral energy estimate. The constant pays
only product Schur row/column sums and not the number of blocks. -/
theorem honzikFiniteGrid_energy (n : ℕ) :
    ∃ D : ℝ,0 < D ∧ ∀ {Q : Type} [Fintype Q] (s : Finset Q) (hsQ : s=Finset.univ) (hne : s.Nonempty)
      (a : Q→Fin n→ℝ) (ha : ∀ q i,0 ≤ a q i) (hs : ∀ q,∑ i,a q i=1)
      (A : ℝ) (m : Q→ℝ→ℂ) (hm : ∀ q,ActualMikhlinCondition n A (m q))
      (J : Finset (Fin n→ℤ)) (M : ℤ) (hM : ∀ j ∈ J,∀ i,0 ≤ j i+M)
      (σ : ℝ) (hσ : σ=1 ∨ σ=(-1))
      (w : (Fin n→ℤ)→DInput n) (hw : ∀ j ∈ J,Integrable (w j))
      (hw2 : ∀ j ∈ J,MemLp (w j) 2 volume) (hS : ∀ j ∈ J,∀ ξ ∉ honzikGridBox j σ,w j ξ=0),
        (∑' k : Fin n→ℕ,honzikFamilyEnergy s hne (fun q=>𝓕⁻
          (fun ξ=>honzikGridPhase M k ξ*(∑ j ∈ J,m q (honzikSimplexForm (a q) ξ)*w j ξ)))) ≤
        ENNReal.ofReal (D*A^2)*(∑ j ∈ J,ENNReal.ofReal (∫ ξ,‖w j ξ‖^2)) := by
  obtain ⟨C,hC,hBound⟩ := honzikScaledDensity_family n
  let D := (4:ℝ)^n*(C*((2*Real.pi)^n)^2)*(4:ℝ)^n
  refine ⟨D,by dsimp [D]; positivity,?_⟩
  intro Q inst s hsQ hne a ha hs A m hm J M hM σ hσ w hw hw2 hS
  have hσ0 : σ≠0 := by rcases hσ with rfl|rfl <;> norm_num
  let p (j : Fin n→ℤ) (k : Fin n→ℕ) := honzikGridInteraction M j k
  let E (j : Fin n→ℤ) := ENNReal.ofReal (∫ ξ,‖w j ξ‖^2)
  let G (j : Fin n→ℤ) (k : Fin n→ℕ) (q : Q) := 𝓕⁻
    (fun ξ=>m q (honzikSimplexForm (a q) ξ)*(honzikGridPhase M k ξ*w j ξ))
  let C0 : ℝ := C*A^2*((2*Real.pi)^n)^2
  have hC0 : 0 ≤ C0 := by dsimp [C0]; positivity
  have hI (j : Fin n→ℤ) (hj : j ∈ J) (k : Fin n→ℕ) (q : Q) :
      Integrable (fun ξ=>m q (honzikSimplexForm (a q) ξ)*(honzikGridPhase M k ξ*w j ξ)) :=
    honzikBlockDensity_integrable (ha q) (hs q) (honzikGridScale_pos j) hσ0 (hm q) _
      (honzikGridPhase_mul_integrable (hw j hj) M k) (fun ξ hξ=>by change honzikGridPhase M k ξ*w j ξ=0; rw [hS j hj ξ hξ,mul_zero])
  have hG (j : Fin n→ℤ) (hj : j ∈ J) (k : Fin n→ℕ) :
      honzikFamilyEnergy s hne (G j k) ≤ ENNReal.ofReal C0*(ENNReal.ofReal (p j k))^2*E j := by
    have H := hBound s hsQ hne a ha hs (honzikGridScale j) (honzikGridScale_pos j) σ hσ0 A m hm
      (fun ξ=>honzikGridPhase M k ξ*w j ξ) (honzikGridPhase_mul_integrable (hw j hj) M k)
      (honzikGridPhase_mul_memLp (hw2 j hj) M k) (fun ξ hξ=>by change honzikGridPhase M k ξ*w j ξ=0; rw [hS j hj ξ hξ,mul_zero])
    have hE := honzikGridPhase_energy M j k (hM j hj) hσ (hw2 j hj) (hS j hj)
    refine H.trans ((mul_le_mul_left' (ENNReal.ofReal_le_ofReal hE) _).trans_eq ?_)
    dsimp [C0,p,E]
    rw [ENNReal.ofReal_mul (sq_nonneg _),mul_pow,ENNReal.ofReal_mul (sq_nonneg _),
      ENNReal.ofReal_pow (honzikGridInteraction_pos M j k).le,
      ENNReal.ofReal_mul (by positivity : 0 ≤ C*A^2)]
    ring
  have hK (k : Fin n→ℕ) :
      honzikFamilyEnergy s hne (fun q=>𝓕⁻ (fun ξ=>honzikGridPhase M k ξ*(∑ j ∈ J,m q (honzikSimplexForm (a q) ξ)*w j ξ))) ≤
        (4:ℝ≥0∞)^n*(ENNReal.ofReal C0)*(∑ j ∈ J,ENNReal.ofReal (p j k)*E j) := by
    have hEq (q : Q) (x : DVec n) :
        𝓕⁻ (fun ξ=>honzikGridPhase M k ξ*(∑ j ∈ J,m q (honzikSimplexForm (a q) ξ)*w j ξ)) x =
         ∑ j ∈ J,G j k q x := by
      rw [show (fun ξ=>honzikGridPhase M k ξ*(∑ j ∈ J,m q (honzikSimplexForm (a q) ξ)*w j ξ))=
          fun ξ=>∑ j ∈ J,m q (honzikSimplexForm (a q) ξ)*(honzikGridPhase M k ξ*w j ξ) by
        funext ξ
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring]
      exact honzikInverse_sum J _ (fun j hj=>hI j hj k q) x
    have hEqF : (fun q=>𝓕⁻ (fun ξ=>honzikGridPhase M k ξ*(∑ j ∈ J,m q (honzikSimplexForm (a q) ξ)*w j ξ)))=
        (fun q x=>∑ j ∈ J,G j k q x) := by funext q x; exact hEq q x
    rw [hEqF]
    have H := honzikWeighted_familyEnergy s hne J (fun j=>p j k) (fun j hj=>honzikGridInteraction_pos M j k)
      (fun j q=>G j k q) (fun j hj q=>honzikInverse_continuous (hI j hj k q))
    have hSum : ENNReal.ofReal (∑ j ∈ J,p j k) ≤ (4:ℝ≥0∞)^n := by
      have H := honzikDecay_prod_sum n J (fun i=>M-(k i:ℤ))
      have hE (j : Fin n→ℤ) : p j k=∏ i,honzikDecay (j i+(M-(k i:ℤ))) := by
        unfold p honzikGridInteraction
        apply Finset.prod_congr rfl
        intro i hi
        congr 1
        ring
      simp_rw [hE]
      refine (ENNReal.ofReal_le_ofReal H).trans_eq ?_
      rw [ENNReal.ofReal_pow (by norm_num),show ENNReal.ofReal (4:ℝ)=4 by norm_num]
    have hEach (j : Fin n→ℤ) (hj : j ∈ J) :
        honzikFamilyEnergy s hne (G j k)/ENNReal.ofReal (p j k) ≤
          ENNReal.ofReal C0*(ENNReal.ofReal (p j k)*E j) := by
      have hP0 := (ENNReal.ofReal_pos.mpr (honzikGridInteraction_pos M j k)).ne'
      refine (ENNReal.div_le_div_right (hG j hj k) _).trans_eq ?_
      rw [pow_two,show ENNReal.ofReal C0*(ENNReal.ofReal (p j k)*ENNReal.ofReal (p j k))*E j =
          (ENNReal.ofReal C0*(ENNReal.ofReal (p j k)*E j))*ENNReal.ofReal (p j k) by ring,
        ENNReal.mul_div_cancel_right hP0 ENNReal.ofReal_ne_top]
    refine H.trans ((mul_le_mul' hSum (Finset.sum_le_sum hEach)).trans_eq ?_)
    simp_rw [← Finset.mul_sum]
    ring
  refine (ENNReal.tsum_le_tsum hK).trans ?_
  simp_rw [ENNReal.tsum_mul_left,honzikTsum_finset_sum,ENNReal.tsum_mul_right]
  have hRow (j : Fin n→ℤ) : (∑' k : Fin n→ℕ,ENNReal.ofReal (p j k)) ≤ (4:ℝ≥0∞)^n :=
    honzikTsum_decay_product n (fun i=>j i+M)
  refine (mul_le_mul_left' (Finset.sum_le_sum (fun j hj=>mul_le_mul_right' (hRow j) (E j))) _).trans_eq ?_
  rw [← Finset.mul_sum,show (4:ℝ≥0∞)^n*ENNReal.ofReal C0*((4:ℝ≥0∞)^n*(∑ j ∈ J,E j)) =
    ((4:ℝ≥0∞)^n*ENNReal.ofReal C0*(4:ℝ≥0∞)^n)*(∑ j ∈ J,E j) by ring]
  congr 1
  dsimp [C0,D]
  simp only [← show ENNReal.ofReal (4:ℝ)=(4:ℝ≥0∞) by norm_num]
  rw [← ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 4),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

lemma honzikGrid_root_exists {n : ℕ} (J : Finset (Fin n→ℤ)) :
    ∃ M : ℤ,∀ j ∈ J,∀ i,0 ≤ j i+M := by
  let M : ℕ := ∑ j ∈ J,∑ i : Fin n,(j i).natAbs
  refine ⟨(M:ℤ),?_⟩
  intro j hj i
  have hI : (j i).natAbs≤∑ l : Fin n,(j l).natAbs :=
    Finset.single_le_sum (f:=fun l=>(j l).natAbs) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
  have hJ : ∑ l : Fin n,(j l).natAbs≤M :=
    Finset.single_le_sum (f:=fun g=>∑ l : Fin n,(g l).natAbs) (fun _ _=>Nat.zero_le _) hj
  have H := hI.trans hJ
  rcases Int.natAbs_eq (j i) with h|h <;> omega

lemma honzikGridPhase_coordinate {n : ℕ} (M : ℤ) (k : Fin n→ℕ) (ξ : DVec n) :
    (∏ i : Fin n,honzikPhaseChoice ((2:ℝ)^M) (k i) (inner ℝ ξ (EuclideanSpace.single i (1:ℝ)))) =
      honzikGridPhase M k ξ := by
  unfold honzikGridPhase
  simp [EuclideanSpace.inner_single_right]

/-- Full finite block family upper estimate, with the desired
(log N)^n squared cost. Actual root length exists for every finite set
of dyadic frequency blocks, including arbitrarily low or high blocks. -/
theorem honzikFiniteGrid_log (n : ℕ) :
    ∃ D : ℝ,0 < D ∧ ∀ {Q : Type} [Fintype Q] (s : Finset Q) (hsQ : s=Finset.univ) (hne : s.Nonempty)
      (a : Q→Fin n→ℝ) (ha : ∀ q i,0 ≤ a q i) (hs : ∀ q,∑ i,a q i=1)
      (A : ℝ) (m : Q→ℝ→ℂ) (hm : ∀ q,ActualMikhlinCondition n A (m q))
      (J : Finset (Fin n→ℤ)) (σ : ℝ) (hσ : σ=1∨σ=(-1))
      (w : (Fin n→ℤ)→DInput n) (hw : ∀ j ∈ J,Integrable (w j))
      (hw2 : ∀ j ∈ J,MemLp (w j) 2 volume) (hS : ∀ j ∈ J,∀ ξ ∉ honzikGridBox j σ,w j ξ=0),
        honzikFamilyEnergy s hne (fun q=>𝓕⁻
          (fun ξ=>∑ j ∈ J,m q (honzikSimplexForm (a q) ξ)*w j ξ)) ≤
        ENNReal.ofReal (D*A^2*(Real.log (2+(s.card:ℝ)))^n)*
          (∑ j ∈ J,ENNReal.ofReal (∫ ξ,‖w j ξ‖^2)) := by
  obtain ⟨D,hD,hBound⟩ := honzikFiniteGrid_energy n
  let K := (24/Real.log 2 : ℝ)
  have hK : 0 < K := by dsimp [K]; have := Real.log_pos (show 1 < (2:ℝ) by norm_num); positivity
  refine ⟨D*K^n,by positivity,?_⟩
  intro Q inst s hsQ hne a ha hs A m hm J σ hσ w hw hw2 hS
  obtain ⟨M,hM⟩ := honzikGrid_root_exists J
  let W (q : Q) (ξ : DVec n) := ∑ j ∈ J,m q (honzikSimplexForm (a q) ξ)*w j ξ
  have hσ0 : σ≠0 := by rcases hσ with rfl|rfl <;> norm_num
  have hI (q : Q) : Integrable (W q) := integrable_finset_sum _
      (fun j hj=>honzikBlockDensity_integrable (ha q) (hs q) (honzikGridScale_pos j) hσ0 (hm q) _ (hw j hj) (hS j hj))
  let v : Fin n→DVec n := fun i=>EuclideanSpace.single i 1
  let L : Fin n→ℝ := fun _=>(2:ℝ)^M
  let ds := List.ofFn (fun i : Fin n=>(v i,L i))
  have hds : ∀ d ∈ ds,0 < d.2 := by
    intro d hd
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp hd
    rw [← hi]
    exact zpow_pos (by norm_num : 0 < (2:ℝ)) _
  have HP := honzikProduct_logEnergy s hne ds hds (fun q=>𝓕⁻ (W q))
    (fun q=>honzikInverse_continuous (hI q))
  have HE := honzikProductEnergy_inverse s hne n v L (fun _=>by dsimp [L]; positivity) W hI
  have hEE : honzikProductEnergy s hne ds (fun q=>𝓕⁻ (W q)) =
      ∑' k : Fin n→ℕ,honzikFamilyEnergy s hne (fun q=>𝓕⁻ (fun ξ=>honzikGridPhase M k ξ*W q ξ)) := by
    rw [show ds=List.ofFn (fun i : Fin n=>(v i,L i)) by rfl,HE]
    simp_rw [show ∀ (k : Fin n→ℕ) (ξ : DVec n),
      (∏ i : Fin n,honzikPhaseChoice (L i) (k i) (inner ℝ ξ (v i)))=honzikGridPhase M k ξ from
        fun k ξ=>honzikGridPhase_coordinate M k ξ]
  rw [hEE,show ds.length=n by simp [ds]] at HP
  have HH := HP.trans (mul_le_mul_left' (hBound s hsQ hne a ha hs A m hm J M hM σ hσ w hw hw2 hS) _)
  have hLog : 0 ≤ Real.log (2+(s.card:ℝ)) := Real.log_nonneg (by linarith [show 0 ≤ (s.card:ℝ) by positivity])
  refine HH.trans_eq ?_
  rw [← ENNReal.ofReal_pow (mul_nonneg hK.le hLog),← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [mul_pow]
  ring

end
end R411

