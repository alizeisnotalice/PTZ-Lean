import R324.ActualGaussianPathJump
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2300000

def runningAbsMax (a:ℕ→ℝ):ℕ→ℝ
  | 0=>|a 0|
  | k+1=>max (runningAbsMax a k) |a (k+1)|
def runningAbsIncrement (a:ℕ→ℝ):ℕ→ℝ
  | 0=>|a 0|
  | k+1=>runningAbsMax a (k+1)-runningAbsMax a k
def maxPayCoeff (a:ℕ→ℝ)(k:ℕ):ℝ:=runningAbsIncrement a k*(if 0≤a k then 1 else -1)

lemma runningAbsMax_nonneg (a:ℕ→ℝ)(k:ℕ):0≤runningAbsMax a k:=by
  induction k with
  | zero=>exact abs_nonneg _
  | succ k ih=>exact ih.trans (le_max_left _ _)
lemma runningAbsMax_le (a:ℕ→ℝ){M:ℝ}(hM:∀k,|a k|≤M)(k:ℕ):runningAbsMax a k≤M:=by
  induction k with
  | zero=>exact hM _
  | succ k ih=>exact max_le ih (hM _)
lemma runningAbsMax_ge (a:ℕ→ℝ){j k:ℕ}(hjk:j≤k):|a j|≤runningAbsMax a k:=by
  induction k with
  | zero=>
    have h:j=0:=by omega
    subst j
    exact le_rfl
  | succ k ih=>
    by_cases h:j=k+1
    · subst j;exact le_max_right _ _
    · exact (ih (by omega)).trans (le_max_left _ _)
lemma runningAbsIncrement_nonneg (a:ℕ→ℝ)(k:ℕ):0≤runningAbsIncrement a k:=by
  cases k with
  | zero=>exact abs_nonneg _
  | succ k=>exact sub_nonneg.mpr (le_max_left _ _)
lemma runningAbsIncrement_le (a:ℕ→ℝ)(k:ℕ):runningAbsIncrement a k≤runningAbsMax a k:=by
  cases k with
  | zero=>exact le_rfl
  | succ k=>exact sub_le_self _ (runningAbsMax_nonneg _ _)
lemma maxPayCoeff_abs (a:ℕ→ℝ)(k:ℕ):|maxPayCoeff a k|=runningAbsIncrement a k:=by
  unfold maxPayCoeff
  rw [abs_mul,abs_of_nonneg (runningAbsIncrement_nonneg _ _)]
  split_ifs <;> simp
lemma maxPayCoeff_mul (a:ℕ→ℝ)(k:ℕ):maxPayCoeff a k*a k=runningAbsIncrement a k*|a k|:=by
  unfold maxPayCoeff
  split_ifs with h
  · rw [abs_of_nonneg h,mul_one]
  · rw [abs_of_neg (lt_of_not_ge h)];ring
lemma runningAbsIncrement_sum (a:ℕ→ℝ)(k:ℕ):∑j∈Finset.range (k+1),runningAbsIncrement a j=runningAbsMax a k:=by
  induction k with
  | zero=>simp [runningAbsIncrement,runningAbsMax]
  | succ k ih=>
    rw [Finset.sum_range_succ,ih,runningAbsIncrement]
    ring
lemma runningAbsMax_sq_payment (a:ℕ→ℝ)(k:ℕ):
    (runningAbsMax a k)^2≤2*∑j∈Finset.range (k+1),runningAbsIncrement a j*|a j|:=by
  induction k with
  | zero=>simp [runningAbsMax,runningAbsIncrement];nlinarith only [sq_nonneg (a 0)]
  | succ k ih=>
    rw [Finset.sum_range_succ,mul_add,show runningAbsMax a (k+1)=max (runningAbsMax a k) |a (k+1)| by rfl]
    by_cases h:|a (k+1)|≤runningAbsMax a k
    · rw [max_eq_left h,runningAbsIncrement,runningAbsMax,max_eq_left h,sub_self,zero_mul,mul_zero,add_zero]
      exact ih
    · rw [max_eq_right (le_of_not_ge h),runningAbsIncrement,runningAbsMax,max_eq_right (le_of_not_ge h)]
      nlinarith only [ih,sq_nonneg (|a (k+1)|-runningAbsMax a k)]

lemma runningAbsMax_prefix_congr {a b:ℕ→ℝ}(k:ℕ)(h:∀j≤k,a j=b j):
    runningAbsMax a k=runningAbsMax b k:=by
  induction k with
  | zero=>simp [runningAbsMax,h 0 le_rfl]
  | succ k ih=>rw [runningAbsMax,runningAbsMax,h (k+1) le_rfl,ih fun j hj=>h j (hj.trans (Nat.le_succ _))]
lemma maxPayCoeff_prefix_congr {a b:ℕ→ℝ}(k:ℕ)(h:∀j≤k,a j=b j):
    maxPayCoeff a k=maxPayCoeff b k:=by
  unfold maxPayCoeff
  rw [h k le_rfl]
  cases k with
  | zero=>simp [runningAbsIncrement,h 0 le_rfl]
  | succ k=>rw [runningAbsIncrement,runningAbsIncrement,runningAbsMax_prefix_congr (k+1) h,
    runningAbsMax_prefix_congr k (fun j hj=>h j (hj.trans (Nat.le_succ _)))]

variable {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:ℕ→X→ℝ}
lemma runningAbsMax_measurable (hm:∀k,Measurable (f k))(k:ℕ):
    Measurable (fun x=>runningAbsMax (fun j=>f j x) k):=by
  induction k with
  | zero=>exact (hm 0).abs
  | succ k ih=>exact ih.max (hm (k+1)).abs
lemma runningAbsIncrement_measurable (hm:∀k,Measurable (f k))(k:ℕ):
    Measurable (fun x=>runningAbsIncrement (fun j=>f j x) k):=by
  cases k with
  | zero=>exact (hm 0).abs
  | succ k=>exact (runningAbsMax_measurable hm (k+1)).sub (runningAbsMax_measurable hm k)
lemma maxPayCoeff_measurable (hm:∀k,Measurable (f k))(k:ℕ):
    Measurable (fun x=>maxPayCoeff (fun j=>f j x) k):=
  (runningAbsIncrement_measurable hm k).mul (Measurable.ite (measurableSet_le measurable_const (hm k)) measurable_const measurable_const)
lemma runningAbsMax_integrable (hm:∀k,Measurable (f k))(hf:∀k,Integrable (f k) μ)(k:ℕ):
    Integrable (fun x=>runningAbsMax (fun j=>f j x) k) μ:=by
  induction k with
  | zero=>exact (hf 0).abs
  | succ k ih=>
    apply ((ih).add (hf (k+1)).abs).mono'
    · exact (runningAbsMax_measurable hm (k+1)).aestronglyMeasurable
    · apply Eventually.of_forall
      intro x
      change ‖max (runningAbsMax (fun j=>f j x) k) |f (k+1) x|‖≤_
      rw [Real.norm_of_nonneg ((runningAbsMax_nonneg _ _).trans (le_max_left _ _))]
      exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (runningAbsMax_nonneg _ _))

/-- Doob L² maximal inequality from literal predictable signed payments.
Only cross-orthogonality of each bounded prefix coefficient against
later increments is required; valid on a possibly infinite measure
space and with actual signed real process. -/
theorem actual_predictable_max_L2 (hm:∀k,Measurable (f k))(hf:∀k,Integrable (f k) μ)
    {M:ℝ}(hM:∀k x,|f k x|≤M)(N:ℕ)
    (hCross:∀k j,k≤j→(∫x,maxPayCoeff (fun i=>f i x) k*(f (j+1) x-f j x) ∂μ)=0):
    (∫⁻x,ENNReal.ofReal ((runningAbsMax (fun i=>f i x) N)^2) ∂μ)≤
      4*(∫⁻x,ENNReal.ofReal ((f N x)^2) ∂μ):=by
  let a:=fun x k=>f k x
  let G:=fun x=>runningAbsMax (a x) N
  let D:=fun k x=>runningAbsIncrement (a x) k
  let B:=fun k x=>maxPayCoeff (a x) k
  have hGI:Integrable G μ:=runningAbsMax_integrable hm hf N
  have hM':∀x,|G x|≤M:=fun x=>by unfold G;rw [abs_of_nonneg (runningAbsMax_nonneg _ _)];exact runningAbsMax_le _ (fun k=>hM k x) _
  have hG2:Integrable (fun x=>(G x)^2) μ:=integrable_sq_of_bounded hGI hM'
  have hF2:Integrable (fun x=>(f N x)^2) μ:=integrable_sq_of_bounded (hf N) (hM N)
  have hB:∀k x,|B k x|≤M:=fun k x=>by rw [show |B k x|=D k x from maxPayCoeff_abs _ _];exact (runningAbsIncrement_le _ _).trans (runningAbsMax_le _ (fun j=>hM j x) _)
  have hBI:∀k j,Integrable (fun x=>B k x*f j x) μ:=fun k j=>by
    simpa only [mul_comm] using (hf j).bdd_mul (maxPayCoeff_measurable hm k).aestronglyMeasurable
      ⟨M,fun x=>by simpa only [Real.norm_eq_abs] using hB k x⟩
  have hPay:∀k j,k≤j→(∫x,B k x*f k x ∂μ)=∫x,B k x*f j x ∂μ:=by
    intro k j hj
    obtain ⟨l,rfl⟩:=Nat.exists_eq_add_of_le hj
    induction l with
    | zero=>simp
    | succ l ih=>
      rw [show k+(l+1)=k+l+1 by omega,ih (by omega)]
      have h:=hCross k (k+l) (by omega)
      simp_rw [mul_sub] at h
      rw [integral_sub (hBI _ _) (hBI _ _),sub_eq_zero] at h
      exact h.symm
  have hD:∀k,Integrable (fun x=>D k x*|f k x|) μ:=fun k=>(hBI k k).congr
    (Eventually.of_forall fun x=>maxPayCoeff_mul _ _)
  have hGprod:Integrable (fun x=>G x*|f N x|) μ:=by
    simpa only [mul_comm] using (hf N).abs.bdd_mul (runningAbsMax_measurable hm N).aestronglyMeasurable
      ⟨M,fun x=>by simpa only [Real.norm_eq_abs] using hM' x⟩
  have h1:(∫x,G x^2 ∂μ)≤2*∑k∈Finset.range (N+1),∫x,D k x*|f k x| ∂μ:=by
    rw [←integral_finset_sum _ (fun k _=>hD k),←integral_const_mul]
    exact integral_mono hG2 ((integrable_finset_sum _ (fun k _=>hD k)).const_mul 2)
      (fun x=>runningAbsMax_sq_payment (a x) N)
  have h2:∑k∈Finset.range (N+1),(∫x,D k x*|f k x| ∂μ)≤∫x,G x*|f N x| ∂μ:=by
    have hEq:∀k,(∫x,D k x*|f k x| ∂μ)=∫x,B k x*f k x ∂μ:=fun k=>integral_congr_ae (Eventually.of_forall fun x=>(maxPayCoeff_mul _ _).symm)
    simp_rw [hEq]
    have hEqPay:∀k∈Finset.range (N+1),(∫x,B k x*f k x ∂μ)=∫x,B k x*f N x ∂μ:=fun k hk=>hPay k N (by have h:=Finset.mem_range.mp hk;omega)
    rw [Finset.sum_congr rfl hEqPay,←integral_finset_sum _ (fun k _=>hBI k N)]
    apply integral_mono (integrable_finset_sum _ (fun k _=>hBI k N)) hGprod
    intro x
    calc
      _≤∑k∈Finset.range (N+1),|B k x| * |f N x|:=Finset.sum_le_sum (fun k _=>by rw [←abs_mul];exact le_abs_self _)
      _=(∑k∈Finset.range (N+1),D k x) * |f N x|:=by unfold B D;simp_rw [maxPayCoeff_abs];rw [Finset.sum_mul]
      _=_:=by rw [show (∑k∈Finset.range (N+1),D k x)=G x from runningAbsIncrement_sum _ _]
  have h3:(∫x,2*(G x*|f N x|) ∂μ)≤∫x,(1/2:ℝ)*G x^2+2*(f N x)^2 ∂μ:=by
    apply integral_mono (hGprod.const_mul 2) ((hG2.const_mul (1/2)).add (hF2.const_mul 2))
    intro x
    change 2*(G x * |f N x|)≤(1/2:ℝ)*G x^2+2*(f N x)^2
    nlinarith only [sq_nonneg (G x-2*|f N x|),sq_abs (f N x)]
  rw [integral_const_mul,integral_add (hG2.const_mul _) (hF2.const_mul _),integral_const_mul,integral_const_mul] at h3
  have h4:(∫x,G x^2 ∂μ)≤4*∫x,(f N x)^2 ∂μ:=by nlinarith only [h1,h2,h3]
  rw [←ofReal_integral_eq_lintegral_ofReal hG2 (Eventually.of_forall fun _=>sq_nonneg _),
    ←ofReal_integral_eq_lintegral_ofReal hF2 (Eventually.of_forall fun _=>sq_nonneg _),
    ←ENNReal.ofReal_ofNat (n:=4),←ENNReal.ofReal_mul (by norm_num:0≤(4:ℝ))]
  exact ENNReal.ofReal_le_ofReal h4
end
end R324
