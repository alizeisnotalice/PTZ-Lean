import R427.ActualMatrixSharp
import Mathlib.Logic.Denumerable
namespace R427
open Set Filter Complex Finset Metric Topology MeasureTheory AddCircle
open scoped BigOperators ComplexInnerProductSpace ENNReal
noncomputable section
set_option maxHeartbeats 2000000

/-- A genuinely countable multiset of positive scales. -/
abbrev InfiniteIndex (ψ : MonotoneWeight) := Σ j : ℕ, Fin (multBlock ψ (j+1))

def infiniteEnum (ψ : MonotoneWeight) (hp : ∀ t,0≤t→0<ψ t) : ℕ≃InfiniteIndex ψ := by
  have hm : ∀ j : ℕ,0<multBlock ψ (j+1) := by
    intro j
    by_contra! H
    have hh := multBlock_mul_sq_ge_one ψ (j:=j+1) (hp _ (by positivity))
    rw [show multBlock ψ (j+1)=0 by omega] at hh
    norm_num at hh
  let f : ℕ→InfiniteIndex ψ := fun j=>⟨j,⟨0,hm j⟩⟩
  letI : Infinite (InfiniteIndex ψ) := Infinite.of_injective f (fun i j h=>congrArg Sigma.fst h)
  exact Classical.choice nonempty_equiv_of_countable

def infL (ψ : MonotoneWeight) (hp : ∀ t,0≤t→0<ψ t) (i : ℕ) : ℝ :=
  (((infiniteEnum ψ hp i).1+1:ℕ):ℝ)
def infQ (ψ : MonotoneWeight) (hp : ∀ t,0≤t→0<ψ t) (i : ℕ) : ℝ := ψ (2*infL ψ hp i+1)
def infDelta (ψ : MonotoneWeight) (hp : ∀ t,0≤t→0<ψ t) (i : ℕ) : ℝ := Real.exp (-infL ψ hp i)
def infN (ψ : MonotoneWeight) (hp : ∀ t,0≤t→0<ψ t) : ℕ→ℕ := separatedDegree (infL ψ hp)
lemma infL_pos (ψ : MonotoneWeight) (hp : ∀ t,0≤t→0<ψ t) (i : ℕ) : 0< infL ψ hp i := by unfold infL; positivity
lemma infQ_pos (ψ : MonotoneWeight) (hp : ∀ t,0≤t→0<ψ t) (i : ℕ) : 0< infQ ψ hp i :=
  hp _ (by linarith [infL_pos ψ hp i])
lemma infDelta_pos (ψ : MonotoneWeight) (hp : ∀ t,0≤t→0<ψ t) (i : ℕ) : 0< infDelta ψ hp i := Real.exp_pos _
lemma infDelta_le_one (ψ : MonotoneWeight) (hp : ∀ t,0≤t→0<ψ t) (i : ℕ) : infDelta ψ hp i≤1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (infL_pos ψ hp i).le)
lemma infN_ge_two (ψ : MonotoneWeight) (hp : ∀ t,0≤t→0<ψ t) (i : ℕ) : 2≤ infN ψ hp i := separatedDegree_ge_two _ _
lemma infN_strict (ψ : MonotoneWeight) (hp : ∀ t,0≤t→0<ψ t) : StrictMono (infN ψ hp) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have H := separatedDegree_step (infL ψ hp) (infL_pos ψ hp) i
  have H' : (1:ℝ)<4*(infL ψ hp (i+1)+(i+1:ℕ)+1) := by
    linarith [infL_pos ψ hp (i+1), show (0:ℝ)≤(i+1:ℕ) by positivity]
  have hpos : (0:ℝ)< infN ψ hp i := by exact_mod_cast (show 0< infN ψ hp i from (by linarith [infN_ge_two ψ hp i]))
  change 4*(infN ψ hp i:ℝ)*(infL ψ hp (i+1)+(i+1:ℕ)+1)≤(infN ψ hp (i+1):ℝ) at H
  exact_mod_cast (lt_of_lt_of_le (by nlinarith [mul_pos hpos (sub_pos.mpr H')]) H :
    (infN ψ hp i:ℝ)< infN ψ hp (i+1))

lemma infQ_not_summable (ψ : MonotoneWeight) (hp : ∀ t,0≤t→0<ψ t) :
    ¬ Summable (fun i=>infQ ψ hp i^2) := by
  intro H
  let f : InfiniteIndex ψ→ℝ := fun j=>ψ (2*((j.1+1:ℕ):ℝ)+1)^2
  have hS : Summable f := (infiniteEnum ψ hp).summable_iff.mp H
  have hB : Summable (fun j : ℕ=>(multBlock ψ (j+1):ℝ)*ψ (2*((j+1:ℕ):ℝ)+1)^2) := by
    simpa [f,tsum_fintype, Finset.sum_const,nsmul_eq_mul] using hS.sigma
  have hT := hB.tendsto_atTop_zero.eventually (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))
  obtain ⟨j,hj⟩ := hT.exists
  exact (not_lt_of_ge (multBlock_mul_sq_ge_one ψ (j:=j+1) (hp _ (by positivity)))) hj

lemma infDeltaQ_summable (ψ : MonotoneWeight) (hp : ∀ t,0≤t→0<ψ t) :
    Summable (fun i=>infDelta ψ hp i^2*infQ ψ hp i^2) := by
  let f : InfiniteIndex ψ→ℝ := fun j=>Real.exp (-((j.1+1:ℕ):ℝ))^2*ψ (2*((j.1+1:ℕ):ℝ)+1)^2
  apply ((infiniteEnum ψ hp).summable_iff (f:=f)).mpr
  apply (summable_sigma_of_nonneg (fun _=>by dsimp [f]; positivity)).mpr
  constructor
  · intro _; exact HasSum.summable (hasSum_fintype _)
  · have hs : Summable (fun j : ℕ=>Real.exp (-2:ℝ)^(j+1)*(1+ψ 0^2)) :=
      ((summable_nat_add_iff 1).2 (summable_geometric_of_norm_lt_one (by
        rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]; exact Real.exp_lt_one_iff.mpr (by norm_num)) :
        Summable (fun j : ℕ=>Real.exp (-2:ℝ)^j))).mul_right _
    apply hs.of_nonneg_of_le (fun j=>tsum_nonneg (fun _=>by dsimp [f]; positivity))
    intro j
    rw [tsum_fintype]
    simp only [f,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul]
    have he : ((2:ℕ):ℝ)*(-((j+1:ℕ):ℝ)) = ((j+1:ℕ):ℝ)*(-2) := by ring
    rw [he]
    calc
      _ = Real.exp (((j+1:ℕ):ℝ)*(-2))*((multBlock ψ (j+1):ℝ)*ψ (2*((j+1:ℕ):ℝ)+1)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (multBlock_mul_sq_le ψ (j:=j+1) (hp _ (by positivity))) (Real.exp_nonneg _)

end
end R427
