import Gilbert.OneLevelGap
noncomputable section
open scoped RealInnerProductSpace BigOperators
namespace GS.EqualLadder
def cat {q : ℕ} (r : ℝ) (w : Space q) : Space (q+1) :=
  (EuclideanSpace.equiv (Fin (q+1)) ℝ).symm (Fin.cases r (fun j => w j))
@[simp] lemma cat_zero {q : ℕ} (r : ℝ) (w : Space q) : cat r w 0=r := rfl
@[simp] lemma cat_succ {q : ℕ} (r : ℝ) (w : Space q) (i:Fin q) : cat r w i.succ = w i := rfl
theorem cat_norm {q:ℕ} (r:ℝ) (w:Space q) : ‖cat r w‖^2=r^2+‖w‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_succ,PiLp.norm_sq_eq_of_L2]
  simp only [cat_zero,cat_succ,Real.norm_eq_abs,sq_abs]
theorem cat_add {q:ℕ} (a b:ℝ) (u v:Space q) : cat a u+cat b v=cat (a+b) (u+v) := by
  ext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
theorem cat_smul {q:ℕ} (c a:ℝ) (u:Space q) : c • cat a u=cat (c*a) (c • u) := by
  ext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
theorem cat_eq_zero {q:ℕ} : cat 0 (0:Space q)=0 := by
  ext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
theorem cat_sum {α:Type*} {q:ℕ} (I:Finset α) (a:α→ℝ) (w:α→Space q) :
    ∑ i∈I,cat (a i) (w i)=cat (∑ i∈I,a i) (∑ i∈I,w i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [cat_eq_zero]
  | insert i I hi ih => simp only [Finset.sum_insert hi,ih,cat_add]
theorem cat_injective_right {q:ℕ} (a:ℝ) : Function.Injective (cat (q:=q) a) := by
  intro u v h
  ext i; exact congrArg (fun x:Space (q+1) => x i.succ) h

def latitude {q : ℕ} (b:ℝ) (w:Space q) := cat b (Real.sqrt (1-b^2) • w)
theorem latitude_norm {q:ℕ} {b:ℝ} (h:0≤1-b^2) {w:Space q} (unit:‖w‖=1) : ‖latitude b w‖=1 := by
  have eq := cat_norm b (Real.sqrt (1-b^2) • w)
  rw [norm_smul,unit,mul_one,Real.norm_eq_abs,sq_abs,Real.sq_sqrt h] at eq
  change ‖cat b (Real.sqrt (1-b^2) • w)‖=1
  nlinarith [norm_nonneg (cat b (Real.sqrt (1-b^2) • w))]
theorem latitude_sum {q:ℕ} {α:Type*} (w:α→Space q) (b:ℝ) (I:Finset α) :
    (∑ i∈I,latitude b (w i))=cat ((I.card:ℝ)*b) (Real.sqrt (1-b^2) • ∑ i∈I,w i) := by
  simp only [latitude,cat_sum,Finset.sum_const,nsmul_eq_mul,Finset.smul_sum]
theorem latitude_budget {q:ℕ} {α:Type*} (w:α→Space q) {b:ℝ} (b1:0≤1-b^2) (I:Finset α) :
    ‖∑ i∈I,latitude b (w i)‖^2=((I.card:ℝ)*b)^2+(1-b^2)*‖∑ i∈I,w i‖^2 := by
  rw [latitude_sum,cat_norm,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow (Real.sqrt _),Real.sq_sqrt b1]
end GS.EqualLadder
