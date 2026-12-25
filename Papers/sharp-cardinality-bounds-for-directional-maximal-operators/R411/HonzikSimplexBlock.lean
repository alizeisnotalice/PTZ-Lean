import R411.HonzikKernel
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2400000

def honzikUnitBump : ContDiffBump (3/2:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩

def honzikUnitCut (t : ℝ) : ℂ := (honzikUnitBump t:ℂ)

lemma honzikUnitCut_smooth : ContDiff ℝ (↑(⊤:ℕ∞)) honzikUnitCut :=
  Complex.ofRealCLM.contDiff.comp honzikUnitBump.contDiff

lemma honzikUnitCut_compact : HasCompactSupport honzikUnitCut :=
  honzikUnitBump.hasCompactSupport.comp_left Complex.ofReal_zero

lemma honzikUnitCut_one {t : ℝ} (ht : 1 ≤ t ∧ t ≤ 2) : honzikUnitCut t=1 := by
  unfold honzikUnitCut
  rw [honzikUnitBump.one_of_mem_closedBall]
  · norm_num
  · change dist t (3/2) ≤ 1/2
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith [ht.1,ht.2]

lemma honzikUnitCut_support {t : ℝ} (ht : honzikUnitCut t≠0) : 1/2 < t ∧ t < 5/2 := by
  have H : dist t (3/2:ℝ)<1 := by
    by_contra h
    exact ht (by unfold honzikUnitCut; rw [honzikUnitBump.zero_of_le_dist (by exact le_of_not_gt h)]; simp)
  rw [Real.dist_eq,abs_lt] at H
  constructor <;> linarith [H.1,H.2]

def honzikUnitProductCut {n : ℕ} (η : DVec n) : ℂ :=
  ∏ i : Fin n,honzikUnitCut (η i)

lemma honzikUnitProductCut_smooth (n : ℕ) : ContDiff ℝ (↑(⊤:ℕ∞)) (honzikUnitProductCut (n:=n)) :=
  contDiff_prod (fun i hi=>honzikUnitCut_smooth.comp (show ContDiff ℝ (↑(⊤:ℕ∞)) (fun y : DVec n=>y i) from (EuclideanSpace.proj (𝕜:=ℝ) i).contDiff))

lemma honzikUnitProductCut_one {n : ℕ} {η : DVec n} (hη : ∀ i,1 ≤ η i ∧ η i ≤ 2) :
    honzikUnitProductCut η=1 := by
  unfold honzikUnitProductCut
  exact Finset.prod_eq_one (fun i hi=>honzikUnitCut_one (hη i))

lemma honzikUnitProductCut_compact (n : ℕ) : HasCompactSupport (honzikUnitProductCut (n:=n)) := by
  apply HasCompactSupport.of_support_subset_isCompact (K:=closedBall (0:DVec n) (3*(n+1))) (isCompact_closedBall _ _)
  intro η hη
  have hN (i : Fin n) : honzikUnitCut (η i)≠0 := by
    intro h
    exact hη (Finset.prod_eq_zero (Finset.mem_univ i) h)
  have H (i : Fin n) : (η i)^2 ≤ 9 := by
    obtain ⟨h1,h2⟩ := honzikUnitCut_support (hN i)
    nlinarith [mul_nonneg (show 0 ≤ η i by linarith) (show 0 ≤ 3-η i by linarith)]
  rw [mem_closedBall,dist_zero_right,EuclideanSpace.norm_eq]
  have hS : ∑ i : Fin n,‖η i‖^2 ≤ 9*n := by
    calc
      _ = ∑ i : Fin n,(η i)^2 := by simp_rw [Real.norm_eq_abs,sq_abs]
      _ ≤ ∑ _i : Fin n,(9:ℝ) := Finset.sum_le_sum (fun i hi=>H i)
      _ = _ := by simp [mul_comm]
  apply (Real.sqrt_le_left (by positivity)).2
  nlinarith [show 0 ≤ (n:ℝ) by positivity]

/-- A single derivative seminorm controls every finite order of a fixed
smooth compact cutoff. -/
lemma honzikCut_bound {n : ℕ} {χ : DVec n→ℂ} (hχ : ContDiff ℝ (↑(⊤:ℕ∞)) χ)
    (hS : HasCompactSupport χ) (N : ℕ) :
    ∃ C : ℝ,0 < C ∧ ∀ k ≤ N,∀ ξ,‖iteratedFDeriv ℝ k χ ξ‖ ≤ C := by
  let F := honzikCompactSchwartz χ hχ hS
  let C : ℝ := 1+∑ j ∈ Finset.range (N+1),SchwartzMap.seminorm ℝ 0 j F
  have h0 : 0 ≤ ∑ j ∈ Finset.range (N+1),SchwartzMap.seminorm ℝ 0 j F :=
    Finset.sum_nonneg (fun i hi=>apply_nonneg _ _)
  refine ⟨C,by dsimp [C]; linarith,?_⟩
  intro k hk ξ
  have H := SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ F k ξ
  have HS : SchwartzMap.seminorm ℝ 0 k F ≤ ∑ j ∈ Finset.range (N+1),SchwartzMap.seminorm ℝ 0 j F :=
    Finset.single_le_sum (fun _ _=>apply_nonneg _ _) (Finset.mem_range.mpr (by omega))
  exact H.trans (HS.trans (by dsimp [C]; linarith))

lemma honzikScalarCut_bound (N : ℕ) :
    ∃ C : ℝ,0 < C ∧ ∀ k ≤ N,∀ t,‖iteratedFDeriv ℝ k honzikUnitCut t‖ ≤ C := by
  let F : 𝓢(ℝ,ℂ) := {
    toFun := honzikUnitCut
    smooth' := honzikUnitCut_smooth
    decay' := by
      intro k j
      have hCS := honzikUnitCut_compact.iteratedFDeriv (𝕜:=ℝ) j
      let G (x : ℝ) := ‖x‖^k*‖iteratedFDeriv ℝ j honzikUnitCut x‖
      have hG : Continuous G := (continuous_norm.pow k).mul
        ((honzikUnitCut_smooth.continuous_iteratedFDeriv (show (j:WithTop ℕ∞) ≤ (↑(⊤:ℕ∞)) by exact_mod_cast (le_top : (j:ℕ∞) ≤ ⊤))).norm)
      obtain ⟨D,hD⟩ := hCS.isCompact.exists_bound_of_continuousOn hG.continuousOn
      refine ⟨max D 0,?_⟩
      intro x
      change G x ≤ max D 0
      by_cases hx : x ∈ tsupport (iteratedFDeriv ℝ j honzikUnitCut)
      · have H := hD x hx
        rw [Real.norm_eq_abs,abs_of_nonneg (by dsimp [G]; positivity)] at H
        exact H.trans (le_max_left _ _)
      · have h0 : iteratedFDeriv ℝ j honzikUnitCut x=0 :=
          not_not.mp (fun hc=>hx (subset_closure (show x ∈ Function.support (iteratedFDeriv ℝ j honzikUnitCut) from hc)))
        simp [G,h0] }
  let C : ℝ := 1+∑ j ∈ Finset.range (N+1),SchwartzMap.seminorm ℝ 0 j F
  have h0 : 0 ≤ ∑ j ∈ Finset.range (N+1),SchwartzMap.seminorm ℝ 0 j F :=
    Finset.sum_nonneg (fun i hi=>apply_nonneg _ _)
  refine ⟨C,by dsimp [C]; linarith,?_⟩
  intro k hk x
  have H := SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ F k x
  have HS : SchwartzMap.seminorm ℝ 0 k F ≤ ∑ j ∈ Finset.range (N+1),SchwartzMap.seminorm ℝ 0 j F :=
    Finset.single_le_sum (fun _ _=>apply_nonneg _ _) (Finset.mem_range.mpr (by omega))
  exact H.trans (HS.trans (by dsimp [C]; linarith))

def honzikScalarWindow (m : ℝ→ℂ) (t : ℝ) := honzikUnitCut t*m t

lemma honzikScalarWindow_zero {m : ℝ→ℂ} {t : ℝ} (ht : t ≤ 1/2) :
    honzikScalarWindow m t=0 := by
  unfold honzikScalarWindow
  have h0 : honzikUnitCut t=0 := by
    by_contra h
    exact (not_lt_of_ge ht) (honzikUnitCut_support h).1
  rw [h0,zero_mul]

lemma honzikScalarWindow_smooth {n : ℕ} {m : ℝ→ℂ} {A : ℝ}
    (hm : ActualMikhlinCondition n A m) : ContDiff ℝ n (honzikScalarWindow m) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases h : 0 < t
  · exact (honzikUnitCut_smooth.of_le (by exact_mod_cast (le_top : (n:ℕ∞) ≤ ⊤))).contDiffAt.mul
      (hm.2.1.contDiffAt (Ioi_mem_nhds h))
  · apply (contDiffAt_const (c:=0)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds (show t < 1/2 by linarith)] with x hx
    exact honzikScalarWindow_zero hx.le

/-- Scalar window with every derivative uniformly bounded by A, on the
entire real line. This uses Mikhlin only at positive s≥1/2. -/
lemma honzikScalarWindow_bounds (n : ℕ) :
    ∃ C : ℝ,0 < C ∧ ∀ A m, ActualMikhlinCondition n A m →
      ∀ k ≤ n,∀ x,‖iteratedFDeriv ℝ k (honzikScalarWindow m) x‖ ≤ C*A := by
  obtain ⟨D,hD,hDB⟩ := honzikScalarCut_bound n
  let C := D*3^(n:ℕ)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro A m hm k hk x
  have hA := hm.2.2.2 0 (Nat.zero_le _) 1 (by norm_num)
  have hA0 : 0 ≤ A := by simpa using (norm_nonneg (iteratedDeriv 0 m 1)).trans (by simpa using hA)
  by_cases hx : 1/2 ≤ x
  · have h1 : 0 < x := by linarith
    have hh : ContDiffOn ℝ n honzikUnitCut (Ioi 0) :=
      (honzikUnitCut_smooth.of_le (by exact_mod_cast (le_top : (n:ℕ∞) ≤ ⊤))).contDiffOn
    have H := norm_iteratedFDerivWithin_mul_le hh hm.2.1 isOpen_Ioi.uniqueDiffOn h1
      (show (k:WithTop ℕ∞) ≤ n by exact_mod_cast hk)
    have hmem : x ∈ Ioi (0:ℝ) := h1
    simp_rw [iteratedFDerivWithin_of_isOpen _ isOpen_Ioi hmem] at H
    unfold honzikScalarWindow
    refine H.trans ?_
    have hM (j : ℕ) (hj : j ≤ n) : ‖iteratedFDeriv ℝ j m x‖ ≤ 2^j*A := by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      have H := hm.2.2.2 j hj x h1.ne'
      rw [abs_of_pos h1] at H
      have hP := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hx j
      have hQ := mul_le_mul_of_nonneg_right hP (norm_nonneg (iteratedDeriv j m x))
      have ht := hQ.trans H
      rw [div_pow,one_pow] at ht
      rw [mul_comm (2^j:ℝ) A]
      apply (div_le_iff₀ (show 0 < (2:ℝ)^j by positivity)).1
      simpa only [one_div,div_eq_mul_inv,one_mul,mul_comm] using ht
    calc
      _ ≤ ∑ i ∈ Finset.range (k+1),(k.choose i:ℝ)*D*(2^(k-i)*A) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hDB i (hi'.trans hk) x) (by positivity))
          (hM _ (by omega)) (norm_nonneg _) (by positivity)
      _ = D*A*∑ i ∈ Finset.range (k+1),(k.choose i:ℝ)*(1:ℝ)^i*2^(k-i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        simp
        ring
      _ = D*A*3^k := by
        rw [show (3:ℝ)=1+2 by norm_num,add_pow (1:ℝ) 2 k]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ ≤ C*A := by
        dsimp [C]
        have hK := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hk
        calc
          _ ≤ D*A*3^n := mul_le_mul_of_nonneg_left hK (by positivity)
          _ = _ := by ring
  · have hE : honzikScalarWindow m =ᶠ[nhds x] (0:ℝ→ℂ) := by
      filter_upwards [Iio_mem_nhds (lt_of_not_ge hx)] with y hy
      exact honzikScalarWindow_zero hy.le
    have hO : x ∈ Iio (1/2:ℝ) := lt_of_not_ge hx
    have hEq : EqOn (honzikScalarWindow m) (0:ℝ→ℂ) (Iio (1/2:ℝ)) :=
      fun y hy=>honzikScalarWindow_zero (le_of_lt hy)
    have HH := iteratedFDerivWithin_congr (𝕜:=ℝ) hEq hO k
    rw [iteratedFDerivWithin_of_isOpen k isOpen_Iio hO,
      iteratedFDerivWithin_of_isOpen k isOpen_Iio hO] at HH
    rw [HH]
    by_cases hk0 : k=0
    · subst k; simp; positivity
    · change ‖iteratedFDeriv ℝ k (fun _ : ℝ=>(0:ℂ)) x‖ ≤ C*A
      rw [iteratedFDeriv_const_of_ne hk0]; simp; positivity

def honzikSimplexForm {n : ℕ} (a : Fin n→ℝ) : DVec n→L[ℝ]ℝ :=
  ∑ i : Fin n,a i•EuclideanSpace.proj i

lemma honzikSimplexForm_apply {n : ℕ} (a : Fin n→ℝ) (η : DVec n) :
    honzikSimplexForm a η=∑ i,a i*η i := by
  simp [honzikSimplexForm,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]

lemma honzikCoordinate_norm_le {n : ℕ} (η : DVec n) (i : Fin n) : |η i| ≤ ‖η‖ := by
  have H := norm_inner_le_norm (𝕜:=ℝ) (EuclideanSpace.single i (1:ℝ)) η
  simpa [EuclideanSpace.inner_single_left,EuclideanSpace.norm_single,Real.norm_eq_abs] using H

lemma honzikSimplexForm_norm_le {n : ℕ} (a : Fin n→ℝ) (ha : ∀ i,0 ≤ a i)
    (hs : ∑ i,a i=1) : ‖honzikSimplexForm a‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro η
  rw [one_mul,honzikSimplexForm_apply,Real.norm_eq_abs]
  calc
    _ ≤ ∑ i,|a i*η i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i,a i*‖η‖ := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul,abs_of_nonneg (ha i)]
      exact mul_le_mul_of_nonneg_left (honzikCoordinate_norm_le η i) (ha i)
    _ = _ := by rw [← Finset.sum_mul,hs,one_mul]

lemma honzikSimplexForm_inUnit {n : ℕ} (a : Fin n→ℝ) (ha : ∀ i,0 ≤ a i)
    (hs : ∑ i,a i=1) {η : DVec n} (hη : ∀ i,1 ≤ η i ∧ η i ≤ 2) :
    1 ≤ honzikSimplexForm a η ∧ honzikSimplexForm a η ≤ 2 := by
  rw [honzikSimplexForm_apply]
  constructor
  · calc
      1 = ∑ i,a i*1 := by simpa using hs.symm
      _ ≤ _ := Finset.sum_le_sum (fun i hi=>mul_le_mul_of_nonneg_left (hη i).1 (ha i))
  · calc
      _ ≤ ∑ i,a i*2 := Finset.sum_le_sum (fun i hi=>mul_le_mul_of_nonneg_left (hη i).2 (ha i))
      _ = _ := by rw [← Finset.sum_mul,hs,one_mul]

/-- The localized normalized simplex symbol. Unlike the whole Marcinkiewicz
class the positive coefficient form has uniformly bounded FULL derivatives,
including repeated coordinate derivatives. -/
def honzikSimplexWindow {n : ℕ} (a : Fin n→ℝ) (m : ℝ→ℂ) (η : DVec n) : ℂ :=
  honzikUnitProductCut η*honzikScalarWindow m (honzikSimplexForm a η)

lemma honzikSimplexWindow_smooth {n : ℕ} (a : Fin n→ℝ) {m : ℝ→ℂ} {A : ℝ}
    (hm : ActualMikhlinCondition n A m) : ContDiff ℝ n (honzikSimplexWindow a m) :=
  ((honzikUnitProductCut_smooth n).of_le (by exact_mod_cast (le_top : (n:ℕ∞) ≤ ⊤))).mul
    ((honzikScalarWindow_smooth hm).comp (honzikSimplexForm a).contDiff)

lemma honzikSimplexWindow_compact {n : ℕ} (a : Fin n→ℝ) (m : ℝ→ℂ) :
    HasCompactSupport (honzikSimplexWindow a m) :=
  (honzikUnitProductCut_compact n).mul_right

lemma honzikSimplexWindow_agrees {n : ℕ} (a : Fin n→ℝ) (ha : ∀ i,0 ≤ a i)
    (hs : ∑ i,a i=1) {m : ℝ→ℂ} {η : DVec n} (hη : ∀ i,1 ≤ η i ∧ η i ≤ 2) :
    honzikSimplexWindow a m η = m (honzikSimplexForm a η) := by
  unfold honzikSimplexWindow honzikScalarWindow
  rw [honzikUnitProductCut_one hη,honzikUnitCut_one (honzikSimplexForm_inUnit a ha hs hη),
    one_mul,one_mul]

lemma honzikSimplexWindow_deriv_bound (n : ℕ) :
    ∃ D : ℝ,0 < D ∧ ∀ (A : ℝ) (m : ℝ→ℂ) (hm : ActualMikhlinCondition n A m)
      (a : Fin n→ℝ) (ha : ∀ i,0 ≤ a i) (hs : ∑ i,a i=1)
      (k : ℕ),k ≤ n→∀ η,‖iteratedFDeriv ℝ k (honzikSimplexWindow a m) η‖ ≤ D*A := by
  obtain ⟨C,hC,hCB⟩ := honzikScalarWindow_bounds n
  obtain ⟨E,hE,hEB⟩ := honzikCut_bound (honzikUnitProductCut_smooth n) (honzikUnitProductCut_compact n) n
  let D := C*E*(2:ℝ)^n
  refine ⟨D,by dsimp [D]; positivity,?_⟩
  intro A m hm a ha hs k hk η
  have hA : 0 ≤ A := by
    have H := hm.2.2.2 0 (Nat.zero_le _) 1 (by norm_num)
    have h : 0 ≤ |(1:ℝ)| ^ 0*‖iteratedDeriv 0 m 1‖ := by positivity
    exact h.trans H
  let L := honzikSimplexForm a
  have hL : ‖L‖ ≤ 1 := honzikSimplexForm_norm_le a ha hs
  have hcomp (j : ℕ) (hj : j ≤ n) :
      ‖iteratedFDeriv ℝ j (honzikScalarWindow m ∘ L) η‖ ≤ C*A := by
    rw [L.iteratedFDeriv_comp_right (honzikScalarWindow_smooth hm) η (by exact_mod_cast hj)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    calc
      _ ≤ C*A*1 := mul_le_mul (hCB A m hm j hj _) (pow_le_one₀ (norm_nonneg _) hL) (by positivity) (by positivity)
      _ = _ := by ring
  have H := norm_iteratedFDeriv_mul_le
    ((honzikUnitProductCut_smooth n).of_le (show (n:WithTop ℕ∞) ≤ (↑(⊤:ℕ∞)) by exact_mod_cast (le_top : (n:ℕ∞) ≤ ⊤)))
    ((honzikScalarWindow_smooth hm).comp L.contDiff) η
    (show (k:WithTop ℕ∞) ≤ n by exact_mod_cast hk)
  unfold honzikSimplexWindow
  refine H.trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (k+1),(k.choose i:ℝ)*E*(C*A) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hEB i (hi'.trans hk) η) (by positivity))
        (hcomp _ (by omega)) (norm_nonneg _) (by positivity)
    _ = E*(C*A)*∑ i ∈ Finset.range (k+1),(k.choose i:ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = E*(C*A)*2^k := by
      rw [show (2:ℝ)=1+1 by norm_num,add_pow (1:ℝ) 1 k]
      simp [mul_comm]
    _ ≤ D*A := by
      dsimp [D]
      have H := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk
      nlinarith [mul_le_mul_of_nonneg_left H (show 0 ≤ E*(C*A) by positivity)]

lemma honzikMixedBasis_norm {n : ℕ} (S : Finset (Fin n)) (i : Fin S.card) :
    ‖honzikMixedBasis S i‖=1 := by
  unfold honzikMixedBasis
  rw [EuclideanSpace.norm_single,norm_one]

lemma honzikSimplexWindow_component_bound {n : ℕ} {D A : ℝ}
    {a : Fin n→ℝ} {m : ℝ→ℂ}
    (hDeriv : ∀ k ≤ n,∀ η,‖iteratedFDeriv ℝ k (honzikSimplexWindow a m) η‖ ≤ D*A)
    (S : Finset (Fin n)) (η : DVec n) :
    ‖(iteratedFDeriv ℝ S.card (honzikSimplexWindow a m) η) (honzikMixedBasis S)‖ ≤ D*A := by
  have H := (iteratedFDeriv ℝ S.card (honzikSimplexWindow a m) η).le_opNorm (honzikMixedBasis S)
  simp only [honzikMixedBasis_norm,Finset.prod_const_one,mul_one] at H
  exact H.trans (hDeriv S.card (by simpa using S.card_le_univ) η)

lemma honzikSimplexWindow_component_integral {n : ℕ} {D A : ℝ} {a : Fin n→ℝ} {m : ℝ→ℂ}
    (hm : ActualMikhlinCondition n A m)
    (hDeriv : ∀ k ≤ n,∀ η,‖iteratedFDeriv ℝ k (honzikSimplexWindow a m) η‖ ≤ D*A)
    (S : Finset (Fin n)) :
    (∫ η,‖(iteratedFDeriv ℝ S.card (honzikSimplexWindow a m) η) (honzikMixedBasis S)‖^2) ≤
       (D*A)^2*(volume (tsupport (honzikUnitProductCut (n:=n)))).toReal := by
  let b := honzikSimplexWindow a m
  let K := tsupport (honzikUnitProductCut (n:=n))
  have hK := (honzikUnitProductCut_compact n).isCompact
  have hKs : MeasurableSet K := hK.measurableSet
  have hKfinite : volume K<⊤ := hK.measure_lt_top
  have hS : tsupport (iteratedFDeriv ℝ S.card b) ⊆ K :=
    (tsupport_iteratedFDeriv_subset S.card).trans tsupport_mul_subset_left
  have hC := honzikDerivativeComponent_continuous (honzikSimplexWindow_smooth a hm)
      (show S.card ≤ n by simpa using S.card_le_univ) (honzikMixedBasis S)
  have hComp := honzikDerivativeComponent_support (honzikSimplexWindow_compact a m) (honzikMixedBasis S)
  have hInt : Integrable (fun η=>‖(iteratedFDeriv ℝ S.card b η) (honzikMixedBasis S)‖^2) :=
    (hC.memLp_of_hasCompactSupport (p:=2) hComp).integrable_norm_pow (by norm_num)
  have hInd : Integrable (K.indicator (fun _=>(D*A)^2)) := (integrableOn_const hKfinite.ne).integrable_indicator hKs
  calc
    _ ≤ ∫ η,K.indicator (fun _=>(D*A)^2) η := by
      apply integral_mono hInt hInd
      intro η
      by_cases hη : η ∈ K
      · rw [indicator_of_mem hη]
        exact pow_le_pow_left₀ (norm_nonneg _) (honzikSimplexWindow_component_bound hDeriv S η) _
      · rw [indicator_of_notMem hη]
        have h0 : iteratedFDeriv ℝ S.card b η=0 := not_not.mp
          (fun hc=>hη (hS (subset_closure (show η ∈ Function.support (iteratedFDeriv ℝ S.card b) from hc))))
        simp [b,h0]
    _ = _ := by rw [integral_indicator hKs,integral_const]; simp [K,measureReal_def,smul_eq_mul,mul_comm]

/-- Uniform normalized block kernel energy O_n(A²), for every simplex
coefficient vector, with no dependence on the number of family labels. -/
theorem honzikSimplexWindow_kernel_bound (n : ℕ) :
    ∃ B : ℝ,0 < B ∧ ∀ A m,ActualMikhlinCondition n A m →
      ∀ (a : Fin n→ℝ), (∀ i,0 ≤ a i) → (∑ i,a i=1) →
        (∫ y,honzikKernelWeight y*‖𝓕⁻ (honzikSimplexWindow a m) y‖^2) ≤ B*A^2 := by
  obtain ⟨D,hD,hDB⟩ := honzikSimplexWindow_deriv_bound n
  let V := (volume (tsupport (honzikUnitProductCut (n:=n)))).toReal
  let C := ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,((2*Real.pi)^(2*S.card))⁻¹
  let B := 1+C*D^2*V
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨B,by dsimp [B]; positivity,?_⟩
  intro A m hm a ha hs
  rw [(honzikKernelWeight_energy (honzikSimplexWindow_smooth a hm) (honzikSimplexWindow_compact a m)).2]
  calc
    _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
       ((2*Real.pi)^(2*S.card))⁻¹ * ((D*A)^2*V) :=
      Finset.sum_le_sum (fun S hS=>mul_le_mul_of_nonneg_left
        (honzikSimplexWindow_component_integral hm (hDB A m hm a ha hs) S) (by positivity))
    _ = C*((D*A)^2*V) := by unfold C; rw [Finset.sum_mul]
    _ ≤ B*A^2 := by dsimp [B]; nlinarith [sq_nonneg A]

def honzikUnitBox (n : ℕ) : Set (DVec n) := {ξ | ∀ i,1 ≤ ξ i ∧ ξ i < 2}

lemma honzikUnitBox_measurable (n : ℕ) : MeasurableSet (honzikUnitBox n) := by
  rw [show honzikUnitBox n=⋂ i : Fin n,{ξ : DVec n|1 ≤ ξ i ∧ ξ i < 2} by ext ξ; simp [honzikUnitBox]]
  exact MeasurableSet.iInter (fun i=> (measurableSet_le measurable_const (EuclideanSpace.proj i).continuous.measurable).inter
    (measurableSet_lt (EuclideanSpace.proj i).continuous.measurable measurable_const))

lemma honzikUnitBox_finite (n : ℕ) : volume (honzikUnitBox n) < ⊤ := by
  have H : honzikUnitBox n ⊆ closedBall (0:DVec n) (3*(n+1)) := by
    intro ξ hξ
    have hT (i : Fin n) : (ξ i)^2 ≤ 9 := by
      obtain ⟨h1,h2⟩ := hξ i
      nlinarith [mul_nonneg (show 0 ≤ ξ i by linarith) (show 0 ≤ 3-ξ i by linarith)]
    rw [mem_closedBall,dist_zero_right,EuclideanSpace.norm_eq]
    have hS : ∑ i : Fin n,‖ξ i‖^2 ≤ 9*n := by
      calc
        _ = ∑ i : Fin n,(ξ i)^2 := by simp_rw [Real.norm_eq_abs,sq_abs]
        _ ≤ ∑ _i : Fin n,(9:ℝ) := Finset.sum_le_sum (fun i hi=>hT i)
        _ = _ := by simp [mul_comm]
    exact (Real.sqrt_le_left (by positivity)).2 (by nlinarith [show 0 ≤ (n:ℝ) by positivity])
  exact (measure_mono H).trans_lt ((isCompact_closedBall _ _).measure_lt_top)

def honzikUnitBlockSymbol {n : ℕ} (a : Fin n→ℝ) (ha : ∀ i,0 ≤ a i)
    (hs : ∑ i,a i=1) (A : ℝ) (m : ℝ→ℂ) (hm : ActualMikhlinCondition n A m) : ActualSymbol n where
  m := (honzikUnitBox n).indicator (fun ξ=>m (honzikSimplexForm a ξ))
  C := A
  measurable := (hm.1.comp (honzikSimplexForm a).continuous.measurable).indicator (honzikUnitBox_measurable n)
  bound ξ := by
    have h0 : 0 ≤ A := by
      have H := hm.2.2.2 0 (Nat.zero_le _) 1 (by norm_num)
      exact (norm_nonneg (m 1)).trans (by simpa using H)
    by_cases hξ : ξ ∈ honzikUnitBox n
    · rw [indicator_of_mem hξ]
      have hT := honzikSimplexForm_inUnit a ha hs (fun i=>⟨(hξ i).1,(hξ i).2.le⟩)
      have H := hm.2.2.2 0 (Nat.zero_le _) (honzikSimplexForm a ξ) (by linarith [hT.1])
      simpa using H
    · rw [indicator_of_notMem hξ,norm_zero]
      exact h0

lemma honzikMaxSq_iSup {I : Type*} [Fintype I] (hs : (Finset.univ : Finset I).Nonempty) (f : I→ℂ) :
    ENNReal.ofReal (honzikComplexMaxSq Finset.univ hs f) = (⨆ i,‖f i‖ₑ)^2 := by
  obtain ⟨i,hi,hMax⟩ := Finset.exists_mem_eq_sup' hs (fun i=>‖f i‖^2)
  change ENNReal.ofReal (Finset.univ.sup' hs (fun i=>‖f i‖^2))=_
  rw [hMax,ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]
  have H : (⨆ j,‖f j‖ₑ)=‖f i‖ₑ := by
    apply le_antisymm _ (le_iSup (fun j=>‖f j‖ₑ) i)
    apply iSup_le
    intro j
    have hJ := Finset.le_sup' (fun j=>‖f j‖^2) (Finset.mem_univ j)
    rw [hMax] at hJ
    have h := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hJ
    exact (by simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal h)
  rw [H]

/-- Actual normalized dyadic box spectral projection family. The proof uses
the compact C^n receiver and real indicator-restricted L¹∩L² input, rather
than assuming the frequency cutoff or a finite-dimensional proxy. -/
theorem honzikUnitBlock_family (n : ℕ) :
    ∃ C : ℝ,0 < C ∧ ∀ {Q : Type} [Fintype Q] (a : Q→Fin n→ℝ)
      (ha : ∀ q i,0 ≤ a q i) (hs : ∀ q,∑ i,a q i=1) (A : ℝ) (m : Q→ℝ→ℂ)
      (hm : ∀ q,ActualMikhlinCondition n A (m q)) (u : ActualL2 n),
        (∫⁻ x : DVec n,(⨆ q : Q,‖actualFourierMultiplier (honzikUnitBlockSymbol (a q) (ha q) (hs q) A (m q) (hm q)) u x‖ₑ)^2) ≤
          ENNReal.ofReal (C*A^2)*ENNReal.ofReal ‖u‖^2 := by
  obtain ⟨B,hB,hBound⟩ := honzikSimplexWindow_kernel_bound n
  let C := B*Real.pi^n
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro Q inst a ha hs A m hm u
  by_cases hQ : Nonempty Q
  · let s : Finset Q := Finset.univ
    have hNE : s.Nonempty := Finset.univ_nonempty_iff.2 hQ
    let w := (honzikUnitBox n).indicator (fun ξ=>actualFourierL2 n u ξ)
    have hw2 : MemLp w 2 volume := (Lp.memLp (actualFourierL2 n u)).indicator (honzikUnitBox_measurable n)
    have hw1 : Integrable w := by
      unfold w
      rw [integrable_indicator_iff (honzikUnitBox_measurable n)]
      change Integrable _ (volume.restrict (honzikUnitBox n))
      letI : IsFiniteMeasure (volume.restrict (honzikUnitBox n)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact honzikUnitBox_finite n⟩
      exact ((Lp.memLp (actualFourierL2 n u)).restrict _).integrable (by norm_num)
    let b (q : Q) := honzikSimplexWindow (a q) (m q)
    let T (q : Q) := honzikUnitBlockSymbol (a q) (ha q) (hs q) A (m q) (hm q)
    have hA : 0 ≤ A := (T hQ.some).C_nonneg
    have hE (q : Q) : (𝓕⁻ (fun ξ=>b q ξ*w ξ)) =ᵐ[volume] actualFourierMultiplier (T q) u := by
      have he (ξ : DVec n) : b q ξ*w ξ=(T q).m ξ*actualFourierL2 n u ξ := by
        by_cases hξ : ξ ∈ honzikUnitBox n
        · rw [show b q ξ=m q (honzikSimplexForm (a q) ξ) from honzikSimplexWindow_agrees
              (a q) (ha q) (hs q) (fun i=>⟨(hξ i).1,(hξ i).2.le⟩)]
          simp [w,T,honzikUnitBlockSymbol,hξ]
        · simp [w,T,honzikUnitBlockSymbol,hξ]
      have hI : Integrable (fun ξ=>b q ξ*w ξ) := hw1.bdd_mul
        ((honzikSimplexWindow_smooth (a q) (hm q)).continuous.aestronglyMeasurable)
        (by
          obtain ⟨D,hD,hDB⟩ := honzikSimplexWindow_deriv_bound n
          exact ⟨D*A,fun ξ=>by simpa only [norm_iteratedFDeriv_zero] using hDB A (m q) (hm q) (a q) (ha q) (hs q) 0 (Nat.zero_le _) ξ⟩)
      have hL2 : MemLp (fun ξ=>b q ξ*w ξ) 2 volume := by simp_rw [he]; exact actualSymbol_mul_memLp (T q) (actualFourierL2 n u)
      have H := honzikInverse_ae hI hL2
      have hEq : hL2.toLp (fun ξ=>b q ξ*w ξ)=actualSymbolMul (T q) (actualFourierL2 n u) := by
        apply Lp.ext
        filter_upwards [hL2.coeFn_toLp,actualSymbolMul_ae (T q) (actualFourierL2 n u)] with ξ h1 h2
        rw [h1,h2,he]
      rw [hEq] at H
      exact H
    have H := honzikKernelFamily_bound s hNE b (fun q hq=>honzikSimplexWindow_smooth (a q) (hm q))
      (fun q hq=>honzikSimplexWindow_compact _ _) (B*A^2) (by positivity)
      (fun q hq=>hBound A (m q) (hm q) (a q) (ha q) (hs q)) hw1 hw2
    have hLeft : honzikFamilyEnergy s hNE (fun q=>𝓕⁻ (fun ξ=>b q ξ*w ξ)) =
        ∫⁻ x : DVec n,(⨆ q : Q,‖actualFourierMultiplier (T q) u x‖ₑ)^2 := by
      unfold honzikFamilyEnergy
      apply lintegral_congr_ae
      filter_upwards [ae_all_iff.mpr hE] with x hx
      simp_rw [hx]
      exact honzikMaxSq_iSup hNE _
    rw [hLeft] at H
    have hEnergy : (∫ ξ,‖w ξ‖^2) ≤ ‖u‖^2 := by
      have H := (actualL2_norm_sq_integral (actualFourierL2 n u))
      rw [(actualFourierL2 n).norm_map] at H
      rw [H]
      apply integral_mono (hw2.integrable_norm_pow (by norm_num : (2:ℕ)≠0))
        ((Lp.memLp (actualFourierL2 n u)).integrable_norm_pow (by norm_num : (2:ℕ)≠0))
      intro ξ
      by_cases hξ : ξ ∈ honzikUnitBox n <;> simp [w,hξ,sq_nonneg]
    rw [show B*A^2*Real.pi^n=C*A^2 by dsimp [C]; ring] at H
    refine H.trans ?_
    rw [← ENNReal.ofReal_pow (norm_nonneg u)]
    exact mul_le_mul_left' (ENNReal.ofReal_le_ofReal hEnergy) _
  · letI : IsEmpty Q := not_nonempty_iff.mp hQ
    simp

def honzikDiagonal {n : ℕ} (r : Fin n→ℝ) (hr : ∀ i,r i≠0) : ActualLinearChange n :=
  (EuclideanSpace.equiv (Fin n) ℝ).trans
    (((LinearEquiv.piCongrRight (fun i=>LinearEquiv.smulOfNeZero ℝ ℝ (r i) (hr i)) : (Fin n→ℝ)≃ₗ[ℝ](Fin n→ℝ)).toContinuousLinearEquiv).trans
      (EuclideanSpace.equiv (Fin n) ℝ).symm)

lemma honzikDiagonal_apply {n : ℕ} (r : Fin n→ℝ) (hr : ∀ i,r i≠0)
    (ξ : DVec n) (i : Fin n) : honzikDiagonal r hr ξ i=r i*ξ i := rfl

def honzikScaledBox {n : ℕ} (r : Fin n→ℝ) (σ : ℝ) : Set (DVec n) :=
  {ξ | ∀ i,1 ≤ ξ i/(σ*r i) ∧ ξ i/(σ*r i) < 2}

lemma honzikScaledBox_preimage {n : ℕ} (r : Fin n→ℝ) (hr : ∀ i,0 < r i) {σ : ℝ} (hσ : σ≠0) :
    honzikScaledBox r σ =
      (honzikDiagonal (fun i=>(σ*r i)⁻¹) (fun i=>inv_ne_zero (mul_ne_zero hσ (hr i).ne'))) ⁻¹' honzikUnitBox n := by
  ext ξ
  simp only [honzikScaledBox,honzikUnitBox,mem_setOf_eq,mem_preimage,honzikDiagonal_apply,div_eq_mul_inv,mul_comm]

lemma honzikScaleMass_pos {n : ℕ} (a r : Fin n→ℝ) (ha : ∀ i,0 ≤ a i)
    (hs : ∑ i,a i=1) (hr : ∀ i,0 < r i) : 0 < ∑ i,a i*r i := by
  have hN (i : Fin n) : 0 ≤ a i*r i := mul_nonneg (ha i) (hr i).le
  by_contra h
  have h0 : ∑ i,a i*r i=0 := le_antisymm (le_of_not_gt h) (Finset.sum_nonneg (fun i hi=>hN i))
  have H (i : Fin n) : a i=0 := by
    have h := Finset.single_le_sum (fun j hj=>hN j) (Finset.mem_univ i)
    rw [h0] at h
    exact (mul_eq_zero.mp (le_antisymm h (hN i))).resolve_right (hr i).ne'
  simp_rw [H] at hs
  simp at hs

def honzikScaledWeights {n : ℕ} (a r : Fin n→ℝ) (i : Fin n) : ℝ :=
  a i*r i/(∑ j,a j*r j)

lemma honzikScaledWeights_nonneg {n : ℕ} (a r : Fin n→ℝ) (ha : ∀ i,0 ≤ a i)
    (hs : ∑ i,a i=1) (hr : ∀ i,0 < r i) (i : Fin n) : 0 ≤ honzikScaledWeights a r i :=
  div_nonneg (mul_nonneg (ha i) (hr i).le) (honzikScaleMass_pos a r ha hs hr).le

lemma honzikScaledWeights_sum {n : ℕ} (a r : Fin n→ℝ) (ha : ∀ i,0 ≤ a i)
    (hs : ∑ i,a i=1) (hr : ∀ i,0 < r i) : ∑ i,honzikScaledWeights a r i=1 := by
  unfold honzikScaledWeights
  rw [← Finset.sum_div,div_self (honzikScaleMass_pos a r ha hs hr).ne']

lemma honzikScaledForm_equal {n : ℕ} (a r : Fin n→ℝ) (ha : ∀ i,0 ≤ a i)
    (hs : ∑ i,a i=1) (hr : ∀ i,0 < r i) {σ : ℝ} (hσ : σ≠0) (ξ : DVec n) :
    (σ*(∑ j,a j*r j))*honzikSimplexForm (honzikScaledWeights a r)
      (honzikDiagonal (fun i=>(σ*r i)⁻¹) (fun i=>inv_ne_zero (mul_ne_zero hσ (hr i).ne')) ξ)=honzikSimplexForm a ξ := by
  simp_rw [honzikSimplexForm_apply,honzikScaledWeights,honzikDiagonal_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  field_simp [hσ,(hr i).ne',(honzikScaleMass_pos a r ha hs hr).ne']
  rw [← Finset.mul_sum]
  ring

def honzikScaledBlockSymbol {n : ℕ} (a r : Fin n→ℝ) (ha : ∀ i,0 ≤ a i)
    (hs : ∑ i,a i=1) (hr : ∀ i,0 < r i) (σ : ℝ) (hσ : σ≠0)
    (A : ℝ) (m : ℝ→ℂ) (hm : ActualMikhlinCondition n A m) : ActualSymbol n :=
  actualPulledSymbol
    (honzikDiagonal (fun i=>(σ*r i)⁻¹) (fun i=>inv_ne_zero (mul_ne_zero hσ (hr i).ne')))
    (honzikUnitBlockSymbol (honzikScaledWeights a r) (honzikScaledWeights_nonneg a r ha hs hr)
      (honzikScaledWeights_sum a r ha hs hr) A (fun t=>m ((σ*(∑ j,a j*r j))*t))
      (actualMikhlin_rescale hm (mul_ne_zero hσ (honzikScaleMass_pos a r ha hs hr).ne')))

lemma honzikScaledBlockSymbol_apply {n : ℕ} (a r : Fin n→ℝ) (ha : ∀ i,0 ≤ a i)
    (hs : ∑ i,a i=1) (hr : ∀ i,0 < r i) (σ : ℝ) (hσ : σ≠0)
    (A : ℝ) (m : ℝ→ℂ) (hm : ActualMikhlinCondition n A m) (ξ : DVec n) :
    (honzikScaledBlockSymbol a r ha hs hr σ hσ A m hm).m ξ =
      (honzikScaledBox r σ).indicator (fun ξ=>m (honzikSimplexForm a ξ)) ξ := by
  unfold honzikScaledBlockSymbol actualPulledSymbol honzikUnitBlockSymbol
  simp only
  rw [honzikScaledBox_preimage r hr hσ]
  by_cases H : honzikDiagonal (fun i=>(σ*r i)⁻¹) (fun i=>inv_ne_zero (mul_ne_zero hσ (hr i).ne')) ξ ∈ honzikUnitBox n
  · rw [indicator_of_mem H,indicator_of_mem (show ξ ∈ _ from H),honzikScaledForm_equal (a:=a) (r:=r) ha hs hr hσ ξ]
  · rw [indicator_of_notMem H,indicator_of_notMem (show ξ ∉ _ from H)]

/-- Uniform scaled-box L² family bound, actual anisotropic determinant and
negative scalar symbols handled by the established multiplier conjugacy. -/
theorem honzikScaledBlock_family (n : ℕ) :
    ∃ C : ℝ,0 < C ∧ ∀ {Q : Type} [Fintype Q] (a : Q→Fin n→ℝ)
      (ha : ∀ q i,0 ≤ a q i) (hs : ∀ q,∑ i,a q i=1)
      (r : Fin n→ℝ) (hr : ∀ i,0 < r i) (σ : ℝ) (hσ : σ≠0)
      (A : ℝ) (m : Q→ℝ→ℂ) (hm : ∀ q,ActualMikhlinCondition n A (m q)) (u : ActualL2 n),
        (∫⁻ x : DVec n,(⨆ q : Q,‖actualFourierMultiplier (honzikScaledBlockSymbol (a q) r (ha q) (hs q) hr σ hσ A (m q) (hm q)) u x‖ₑ)^2) ≤
          ENNReal.ofReal (C*A^2)*ENNReal.ofReal ‖u‖^2 := by
  obtain ⟨C,hC,hUnit⟩ := honzikUnitBlock_family n
  refine ⟨C,hC,?_⟩
  intro Q inst a ha hs r hr σ hσ A m hm u
  let D := honzikDiagonal (fun i=>(σ*r i)⁻¹) (fun i=>inv_ne_zero (mul_ne_zero hσ (hr i).ne'))
  let s (q : Q) := honzikUnitBlockSymbol (honzikScaledWeights (a q) r)
    (honzikScaledWeights_nonneg (a q) r (ha q) (hs q) hr) (honzikScaledWeights_sum (a q) r (ha q) (hs q) hr)
    A (fun t=>m q ((σ*(∑ j,a q j*r j))*t))
    (actualMikhlin_rescale (hm q) (mul_ne_zero hσ (honzikScaleMass_pos (a q) r (ha q) (hs q) hr).ne'))
  have hP (u : ActualL2 n) : (∫⁻ x,(⨆ q : Q,‖actualFourierMultiplier (s q) u x‖ₑ)^2) ≤ 
      ENNReal.ofReal (C*A^2)*(∫⁻ x,‖u x‖ₑ^2) := by
    rw [← actualL2_norm_sq_energy,ENNReal.ofReal_pow (norm_nonneg u)]
    exact hUnit (fun q=>honzikScaledWeights (a q) r)
      (fun q=>honzikScaledWeights_nonneg (a q) r (ha q) (hs q) hr)
      (fun q=>honzikScaledWeights_sum (a q) r (ha q) (hs q) hr)
      A _ (fun q=>actualMikhlin_rescale (hm q) (mul_ne_zero hσ (honzikScaleMass_pos (a q) r (ha q) (hs q) hr).ne')) u
  have H := actual_symbol_family_coordinate_bound D s _ hP u
  rw [← actualL2_norm_sq_energy,ENNReal.ofReal_pow (norm_nonneg u)] at H
  exact H

end
end R411

