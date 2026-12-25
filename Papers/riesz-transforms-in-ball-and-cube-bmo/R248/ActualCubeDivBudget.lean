import R248.ActualCubeFlux
import R248.ActualCubeCurvatureBudget

/-! The true finite-dimensional real vector divergence inequality, derived
from the verified pairwise weighted adjoint identities and the elementary
matrix contraction. Complexification is separate. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2000000

theorem matrix_swap_le_square {d:ℕ} (a:Fin d→Fin d→ℝ):
    ∑ i,∑ j,a i j*a j i≤∑ i,∑ j,(a i j)^2:=by
  have H:∀ i j,2*(a i j*a j i)≤(a i j)^2+(a j i)^2:=fun i j=>by nlinarith [sq_nonneg (a i j-a j i)]
  have hS:=Finset.sum_le_sum (s:=Finset.univ) (fun (i:Fin d) _=>
    Finset.sum_le_sum (s:=Finset.univ) (fun (j:Fin d) _=>H i j))
  simp only [←Finset.mul_sum,Finset.sum_add_distrib] at hS
  have hEq:(∑ i,∑ j,(a j i)^2)=(∑ i,∑ j,(a i j)^2):=Finset.sum_comm
  rw [hEq] at hS
  linarith

theorem CubeGrowth.sum {d k:ℕ} {α:Type*} (s:Finset α) (f:α→R245.HeatSpace d→ℝ)
    (h:∀ i∈s,CubeGrowth k (f i)):CubeGrowth k (fun x=>∑ i∈s,f i x):=by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using (cubeGrowth_bounded (M:=0) (f:=fun (_:R245.HeatSpace d)=>0)
      measurable_const le_rfl (fun _=>by norm_num)).mono (Nat.zero_le k)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih (fun j hj=>h j (Finset.mem_insert_of_mem hj)))

def cubeDivergence {d:ℕ} (t:ℝ) (q:Fin d→R245.HeatSpace d→ℝ) (x:R245.HeatSpace d):ℝ:=
    ∑ i,R245.heatR_DK t (cubeInput (q i)) i x

def cubeDivDensity {d:ℕ} (t:ℝ) (q:Fin d→R245.HeatSpace d→ℝ) (x:R245.HeatSpace d):ℝ≥0∞:=
    ENNReal.ofReal ((cubeDivergence t q x)^2/cubeDensity t x)

def cubeGradDensity {d:ℕ} (t:ℝ) (q:R245.HeatSpace d→ℝ) (i:Fin d) (x:R245.HeatSpace d):ℝ≥0∞:=
    ENNReal.ofReal (cubeDensity t x*(cubePostD t q i x)^2)

theorem cubeDivergence_weighted_eq {n:ℕ} {t:ℝ} (ht:0<t)
    (q:Fin (n+1)→R245.HeatSpace (n+1)→ℝ) (hq:∀ i,Measurable (q i))
    {M:ℝ} (hM:0≤M) (hb:∀ i x,|q i x|≤M) (x:R245.HeatSpace (n+1)):
    (cubeDivergence t q x)^2/cubeDensity t x=
      cubeDensity t x*(∑ i,cubeAdjoint t (q i) i x)^2:=by
  unfold cubeDivergence
  have H:∀ i:Fin (n+1),R245.heatR_DK t (cubeInput (q i)) i x= -cubeDensity t x*cubeAdjoint t (q i) i x:=fun i=>cubeNumerator_DK_neg_adjoint ht i (hq i) hM (hb i) x
  simp_rw [H]
  rw [←Finset.mul_sum]
  field_simp [(cubeDensity_pos ht x).ne']; ring

theorem cubeDivergence_weighted_integral {n:ℕ} {t:ℝ} (ht:0<t)
    (q:Fin (n+1)→R245.HeatSpace (n+1)→ℝ) (hq:∀ i,Measurable (q i))
    {M:ℝ} (hM:0≤M) (hb:∀ i x,|q i x|≤M):
    ∫ x,(cubeDivergence t q x)^2/cubeDensity t x=
      (∑ i,∑ j,∫ x,cubeDensity t x*cubePostD t (q i) j x*cubePostD t (q j) i x)+
      (∑ i,∫ x,cubeDensity t x*posteriorCurvature t (x i)*(cubePosterior t (q i) x)^2):=by
  let w:=cubeDensity (d:=n+1) t
  let a:=fun i:Fin (n+1)=>cubeAdjoint t (q i) i
  let b:=fun i j:Fin (n+1)=>cubePostD t (q i) j
  let c:=fun i:Fin (n+1)=>cubePosterior t (q i)
  have hA (i:Fin (n+1)):CubeGrowth 1 (a i):=cubeAdjoint_growth ht i (hq i) hM (hb i)
  have hB (i j:Fin (n+1)):CubeGrowth 0 (b i j):=cubePostD_growth ht j (hq i) hM (hb i)
  have hI (i j:Fin (n+1)):Integrable (fun x=>w x*a i x*a j x):=by
    apply (((hA i).mul (hA j)).integrable (by decide) ht).congr
    exact Eventually.of_forall fun x=>by dsimp [w];ring
  have hSI (i:Fin (n+1)):Integrable (fun x=>∑ j,w x*a i x*a j x):=
    integrable_finset_sum _ (fun j _=>hI i j)
  have hEq:∀ x:R245.HeatSpace (n+1),w x*(∑ i,a i x)^2=∑ i,∑ j,w x*a i x*a j x:=by
    intro x
    rw [pow_two,Finset.sum_mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _;ring
  calc
    _=∫ x,w x*(∑ i,a i x)^2:=integral_congr_ae (Eventually.of_forall (cubeDivergence_weighted_eq ht q hq hM hb))
    _=∑ i,∑ j,∫ x,w x*a i x*a j x:=by
      simp_rw [hEq]
      rw [integral_finset_sum _ (fun i _=>hSI i)]
      apply Finset.sum_congr rfl
      intro i _
      exact integral_finset_sum _ (fun j _=>hI i j)
    _=_:=by
      have hP:∀ i j:Fin (n+1),(∫ x,w x*a i x*a j x)=
          (∫ x,w x*b i j x*b j i x)+(if i=j then ∫ x,w x*posteriorCurvature t (x j)*c i x*c j x else 0):=
        fun i j=>cubeAdjoint_pair_identity ht i j (hq i) (hq j) hM (hb i) (hb j)
      simp_rw [hP,Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single i]
      · simp only [if_pos rfl]
        apply integral_congr_ae
        exact Eventually.of_forall fun x=>by dsimp [w,c];ring
      · intro j hj hji
        simp [Ne.symm hji]
      · intro hi;exact (hi (Finset.mem_univ i)).elim

theorem cubeDivergence_weighted_real_le {n:ℕ} {t:ℝ} (ht:0<t)
    (q:Fin (n+1)→R245.HeatSpace (n+1)→ℝ) (hq:∀ i,Measurable (q i))
    {M:ℝ} (hM:0≤M) (hb:∀ i x,|q i x|≤M):
    ∫ x,(cubeDivergence t q x)^2/cubeDensity t x≤
      (∑ i,∑ j,∫ x,cubeDensity t x*(cubePostD t (q i) j x)^2)+
      (∑ i,∫ x,cubeDensity t x*posteriorCurvature t (x i)*(cubePosterior t (q i) x)^2):=by
  rw [cubeDivergence_weighted_integral ht q hq hM hb]
  apply add_le_add_right
  let w:=cubeDensity (d:=n+1) t
  let b:=fun i j:Fin (n+1)=>cubePostD t (q i) j
  have hB (i j:Fin (n+1)):CubeGrowth 0 (b i j):=cubePostD_growth ht j (hq i) hM (hb i)
  have hI (i j:Fin (n+1)):Integrable (fun x=>w x*b i j x*b j i x):=by
    apply (((hB i j).mul (hB j i)).integrable (by decide) ht).congr
    exact Eventually.of_forall fun x=>by dsimp [w];ring
  have hJ (i j:Fin (n+1)):Integrable (fun x=>w x*(b i j x)^2):=by
    simpa only [pow_two] using ((hB i j).mul (hB i j)).integrable (by decide) ht
  change (∑ i,∑ j,∫ x,w x*b i j x*b j i x)≤(∑ i,∑ j,∫ x,w x*(b i j x)^2)
  have hL:∀ i:Fin (n+1),(∑ j,∫ x,w x*b i j x*b j i x)=∫ x,∑ j,w x*b i j x*b j i x:=fun i=>(integral_finset_sum _ (fun j _=>hI i j)).symm
  have hR:∀ i:Fin (n+1),(∑ j,∫ x,w x*(b i j x)^2)=∫ x,∑ j,w x*(b i j x)^2:=fun i=>(integral_finset_sum _ (fun j _=>hJ i j)).symm
  -- Use the pointwise matrix estimate after moving the finite sums.
  have eL:(∑ i,∑ j,∫ x,w x*b i j x*b j i x)=∫ x,∑ i,∑ j,w x*b i j x*b j i x:=by
    simp_rw [hL]
    exact (integral_finset_sum _ (fun i _=>integrable_finset_sum _ (fun j _=>hI i j))).symm
  have eR:(∑ i,∑ j,∫ x,w x*(b i j x)^2)=∫ x,∑ i,∑ j,w x*(b i j x)^2:=by
    simp_rw [hR]
    exact (integral_finset_sum _ (fun i _=>integrable_finset_sum _ (fun j _=>hJ i j))).symm
  have H: (∫ x,∑ i,∑ j,w x*b i j x*b j i x)≤(∫ x,∑ i,∑ j,w x*(b i j x)^2):=by
    apply integral_mono (integrable_finset_sum _ (fun i _=>integrable_finset_sum _ (fun j _=>hI i j)))
      (integrable_finset_sum _ (fun i _=>integrable_finset_sum _ (fun j _=>hJ i j)))
    intro x
    have e:∀ i j:Fin (n+1),w x*b i j x*b j i x=w x*(b i j x*b j i x):=fun i j=>by ring
    simp_rw [e,←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (matrix_swap_le_square (fun i j=>b i j x)) (cubeDensity_pos ht x).le
  -- The preceding rewritten goal is equivalent to the displayed sum inequality.
  exact eL.trans_le (H.trans_eq eR.symm)

theorem cubeDivergence_weighted_lintegral_le {n:ℕ} {t:ℝ} (ht:0<t)
    (q:Fin (n+1)→R245.HeatSpace (n+1)→ℝ) (hq:∀ i,Measurable (q i))
    {M:ℝ} (hM:0≤M) (hb:∀ i x,|q i x|≤M):
    ∫⁻ x,cubeDivDensity t q x≤
      (∑ i,∑ j,∫⁻ x,cubeGradDensity t (q i) j x)+
      (∑ i,∫⁻ x,cubeCurvatureDensity t i (q i) x):=by
  let a:=fun i:Fin (n+1)=>cubeAdjoint t (q i) i
  have hAa:CubeGrowth 1 (fun x=>∑ i,a i x):=CubeGrowth.sum _ a (fun i _=>cubeAdjoint_growth ht i (hq i) hM (hb i))
  have hDI:Integrable (fun x=>(cubeDivergence t q x)^2/cubeDensity t x):=by
    apply ((hAa.mul hAa).integrable (by decide) ht).congr
    exact Eventually.of_forall fun x=>by dsimp only; rw [cubeDivergence_weighted_eq ht q hq hM hb];dsimp [a];ring
  have hI (i j:Fin (n+1)):Integrable (fun x=>cubeDensity t x*(cubePostD t (q i) j x)^2):=by
    have H:=cubePostD_growth ht j (hq i) hM (hb i)
    simpa only [pow_two] using (H.mul H).integrable (by decide) ht
  have hJ (i:Fin (n+1)):Integrable (fun x=>cubeDensity t x*posteriorCurvature t (x i)*(cubePosterior t (q i) x)^2):=by
    have H:=cubePosterior_growth ht (hq i) hM (hb i)
    apply (((cubeCurvature_growth ht i).mul (H.mul H)).integrable (by decide) ht).congr
    exact Eventually.of_forall fun x=>by dsimp only;ring
  unfold cubeDivDensity cubeGradDensity cubeCurvatureDensity
  rw [←ofReal_integral_eq_lintegral_ofReal hDI (Eventually.of_forall fun x=>div_nonneg (sq_nonneg _) (cubeDensity_pos ht x).le)]
  have hEI:∀ i j:Fin (n+1),(∫⁻ x,ENNReal.ofReal (cubeDensity t x*(cubePostD t (q i) j x)^2))=
      ENNReal.ofReal (∫ x,cubeDensity t x*(cubePostD t (q i) j x)^2):=fun i j=>
    (ofReal_integral_eq_lintegral_ofReal (hI i j) (Eventually.of_forall fun x=>mul_nonneg (cubeDensity_pos ht x).le (sq_nonneg _))).symm
  have hEJ:∀ i:Fin (n+1),(∫⁻ x,ENNReal.ofReal (cubeDensity t x*posteriorCurvature t (x i)*(cubePosterior t (q i) x)^2))=
      ENNReal.ofReal (∫ x,cubeDensity t x*posteriorCurvature t (x i)*(cubePosterior t (q i) x)^2):=fun i=>
    (ofReal_integral_eq_lintegral_ofReal (hJ i) (Eventually.of_forall fun x=>mul_nonneg (mul_nonneg (cubeDensity_pos ht x).le (posteriorCurvature_nonneg ht _)) (sq_nonneg _))).symm
  simp_rw [hEI,hEJ]
  have hNi:∀ i j:Fin (n+1),0≤ ∫ x,cubeDensity t x*(cubePostD t (q i) j x)^2:=fun i j=>
    integral_nonneg fun x=>mul_nonneg (cubeDensity_pos ht x).le (sq_nonneg _)
  have hNj:∀ i:Fin (n+1),0≤ ∫ x,cubeDensity t x*posteriorCurvature t (x i)*(cubePosterior t (q i) x)^2:=fun i=>
    integral_nonneg fun x=>mul_nonneg (mul_nonneg (cubeDensity_pos ht x).le (posteriorCurvature_nonneg ht _)) (sq_nonneg _)
  simp_rw [←ENNReal.ofReal_sum_of_nonneg (fun j _=>hNi _ j)]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>hNj i),←ENNReal.ofReal_sum_of_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>hNi i j)),
    ←ENNReal.ofReal_add (Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>hNi i j))) (Finset.sum_nonneg (fun i _=>hNj i))]
  exact ENNReal.ofReal_le_ofReal (cubeDivergence_weighted_real_le ht q hq hM hb)

end
end R248.Actual
