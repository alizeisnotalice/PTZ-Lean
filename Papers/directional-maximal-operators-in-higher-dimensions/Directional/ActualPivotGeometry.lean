import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Order.PiLex
import Mathlib.Tactic
namespace Directional
open Set Finset Submodule
open scoped BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 2400000
variable {d:ℕ} {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℝ V]

def gramCoeff (f:Fin d→V)(i j:Fin d):ℝ:=
  ⟪gramSchmidt ℝ f i,f j⟫_ℝ/‖gramSchmidt ℝ f i‖^2

lemma gramSchmidt_prefix (f g:Fin d→V)(i:Fin d)(h:∀j ≤ i,f j=g j):
    gramSchmidt ℝ f i=gramSchmidt ℝ g i:=by
  revert h
  apply (wellFounded_lt (α:=Fin d)).induction i
  intro i ih h
  rw [gramSchmidt_def ℝ f i,gramSchmidt_def ℝ g i,h i le_rfl]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hj':j < i:=Finset.mem_Iio.mp hj
  rw [ih j hj' (fun k hk=>h k (hk.trans hj'.le))]

/-- A future Gram–Schmidt vector, residualized against an earlier
prefix: the inner product with the next original orthogonalized
vector is unchanged. -/
lemma gramSchmidt_swapped_inner (f g:Fin d→V)(i:Fin d)
    (h:∀j < i,f j=g j):
    ⟪gramSchmidt ℝ f i,gramSchmidt ℝ g i⟫_ℝ=⟪gramSchmidt ℝ f i,g i⟫_ℝ:=by
  rw [gramSchmidt_def ℝ g i]
  rw [inner_sub_right,inner_sum]
  have hz:∑ k∈Finset.Iio i,⟪gramSchmidt ℝ f i,↑((ℝ ∙ gramSchmidt ℝ g k).orthogonalProjection (g i))⟫_ℝ=0:=by
    apply Finset.sum_eq_zero
    intro k hk
    have hki:k < i:=Finset.mem_Iio.mp hk
    rw [←gramSchmidt_prefix f g k (fun j hj=>h j (hj.trans_lt hki)),orthogonalProjection_singleton,
      real_inner_smul_right,gramSchmidt_orthogonal ℝ f hki.ne',mul_zero]
  rw [hz,sub_zero]

/-- Lexicographically minimizing all pivot scores over the finitely many
permutations gives the pointwise pivot selection in the paper. -/
def pivotScore (f:Fin d→V)(u:V)(σ:Equiv.Perm (Fin d))(i:Fin d):ℝ:=
  |⟪f (σ i),u⟫_ℝ| / ‖gramSchmidt ℝ (f∘σ) i‖
def PivotGood (f:Fin d→V)(u:V)(σ:Equiv.Perm (Fin d)):Prop:=
  ∀i j,i < j→|gramCoeff (f∘σ) i j| * |⟪f (σ i),u⟫_ℝ|≤ |⟪f (σ j),u⟫_ℝ|

theorem actual_pivot_exists (f:Fin d→V)(hf:LinearIndependent ℝ f)(u:V):
    ∃ σ:Equiv.Perm (Fin d),PivotGood f u σ:=by
  classical
  let score:Equiv.Perm (Fin d)→Lex (Fin d→ℝ):=fun σ=>toLex (pivotScore f u σ)
  let U:Finset (Equiv.Perm (Fin d)):=Finset.univ
  obtain ⟨σ,hσ,hσmin⟩:=Finset.exists_mem_eq_inf' (show U.Nonempty from ⟨1,Finset.mem_univ _⟩) score
  have hmin:∀ τ,score σ ≤ score τ:=by
    intro τ
    rw [←hσmin]
    exact Finset.inf'_le score (show τ∈U from Finset.mem_univ _)
  refine ⟨σ,?_⟩
  intro i j hij
  let τ:Equiv.Perm (Fin d):=(Equiv.swap i j).trans σ
  have hprefix:∀k < i,(f∘σ) k=(f∘τ) k:=by
    intro k hk
    change f (σ k)=f (σ (Equiv.swap i j k))
    rw [Equiv.swap_apply_of_ne_of_ne hk.ne (hk.trans hij).ne]
  have hτi:τ i=σ j:=by simp [τ]
  have hScoreEq:∀k < i,pivotScore f u τ k=pivotScore f u σ k:=by
    intro k hk
    unfold pivotScore
    rw [←gramSchmidt_prefix (f∘σ) (f∘τ) k (fun l hl=>hprefix l (hl.trans_lt hk))]
    change |⟪(f∘τ) k,u⟫_ℝ| / ‖gramSchmidt ℝ (f∘σ) k‖=_
    rw [←hprefix k hk]
    rfl
  have hPi:pivotScore f u σ i ≤ pivotScore f u τ i:=by
    by_contra! H
    exact (not_lt_of_ge (hmin τ)) (show score τ < score σ from ⟨i,fun k hk=>hScoreEq k hk,H⟩)
  have hFσ:LinearIndependent ℝ (f∘σ):=hf.comp _ σ.injective
  have hFτ:LinearIndependent ℝ (f∘τ):=hf.comp _ τ.injective
  let n:=‖gramSchmidt ℝ (f∘σ) i‖
  let m:=‖gramSchmidt ℝ (f∘τ) i‖
  have hn:0 < n:=norm_pos_iff.mpr (gramSchmidt_ne_zero _ hFσ)
  have hm:0 < m:=norm_pos_iff.mpr (gramSchmidt_ne_zero _ hFτ)
  have hP:|⟪f (σ i),u⟫_ℝ| / n≤ |⟪f (σ j),u⟫_ℝ| / m:=by
    simpa [pivotScore,n,m,hτi] using hPi
  have hInner:⟪gramSchmidt ℝ (f∘σ) i,f (σ j)⟫_ℝ=
      ⟪gramSchmidt ℝ (f∘σ) i,gramSchmidt ℝ (f∘τ) i⟫_ℝ:=by
    have H:=gramSchmidt_swapped_inner (f∘σ) (f∘τ) i hprefix
    rw [show (f∘τ) i=f (σ j) from congrArg f hτi] at H
    exact H.symm
  have hCoeff:|gramCoeff (f∘σ) i j|≤m/n:=by
    rw [gramCoeff,abs_div,abs_of_nonneg (sq_nonneg ‖gramSchmidt ℝ (f∘σ) i‖)]
    change |⟪gramSchmidt ℝ (f∘σ) i,f (σ j)⟫_ℝ| / n^2 ≤ m/n
    rw [hInner]
    change |⟪gramSchmidt ℝ (f∘σ) i,gramSchmidt ℝ (f∘τ) i⟫_ℝ| / n^2 ≤ m/n
    apply (div_le_div_iff₀ (sq_pos_of_pos hn) hn).mpr
    have H:=abs_real_inner_le_norm (gramSchmidt ℝ (f∘σ) i) (gramSchmidt ℝ (f∘τ) i)
    change _ ≤ n*m at H
    nlinarith [mul_le_mul_of_nonneg_right H hn.le]
  calc
    _ ≤ (m/n) * |⟪f (σ i),u⟫_ℝ|:=mul_le_mul_of_nonneg_right hCoeff (abs_nonneg _)
    _ ≤ _:=by
      have H:=(div_le_div_iff₀ hn hm).mp hP
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ hn).mpr (by nlinarith)

/-- Quantitative upper comparison of unnormalized Gram–Schmidt
evaluations on a pivot region. -/
theorem pivot_upper (f:Fin d→V)(u:V)(σ:Equiv.Perm (Fin d))
    (h:PivotGood f u σ)(j:Fin d):
    |⟪gramSchmidt ℝ (f∘σ) j,u⟫_ℝ|≤(2:ℝ)^j.val * |⟪f (σ j),u⟫_ℝ|:=by
  apply (wellFounded_lt (α:=Fin d)).induction j
  intro j ih
  have hg:gramSchmidt ℝ (f∘σ) j=(f∘σ) j-∑ i∈Finset.Iio j,gramCoeff (f∘σ) i j•gramSchmidt ℝ (f∘σ) i:=by
    have H:=gramSchmidt_def'' ℝ (f∘σ) j
    change (f∘σ) j=gramSchmidt ℝ (f∘σ) j+∑ i∈Finset.Iio j,gramCoeff (f∘σ) i j•gramSchmidt ℝ (f∘σ) i at H
    exact eq_sub_of_add_eq H.symm
  rw [hg,inner_sub_left,sum_inner]
  calc
    _≤ |⟪(f∘σ) j,u⟫_ℝ|+|∑ i∈Finset.Iio j,⟪gramCoeff (f∘σ) i j•gramSchmidt ℝ (f∘σ) i,u⟫_ℝ|:=abs_sub _ _
    _≤ |⟪(f∘σ) j,u⟫_ℝ|+∑ i∈Finset.Iio j,|⟪gramCoeff (f∘σ) i j•gramSchmidt ℝ (f∘σ) i,u⟫_ℝ|:=
      add_le_add_left (Finset.abs_sum_le_sum_abs _ _) _
    _≤ |⟪f (σ j),u⟫_ℝ|+∑ i∈Finset.Iio j,(2:ℝ)^i.val * |⟪f (σ j),u⟫_ℝ|:=by
      apply add_le_add_left
      apply Finset.sum_le_sum
      intro i hi
      have hij:=Finset.mem_Iio.mp hi
      rw [real_inner_smul_left,abs_mul]
      calc
        _≤ |gramCoeff (f∘σ) i j| * ((2:ℝ)^i.val * |⟪f (σ i),u⟫_ℝ|):=
          mul_le_mul_of_nonneg_left (ih i hij) (abs_nonneg _)
        _=(2:ℝ)^i.val*(|gramCoeff (f∘σ) i j| * |⟪f (σ i),u⟫_ℝ|):=by ring
        _ ≤ _:=mul_le_mul_of_nonneg_left (h i j hij) (by positivity)
    _=_:=by
      rw [←Finset.sum_mul]
      have he:∑ i∈Finset.Iio j,(2:ℝ)^i.val=∑ n∈Finset.range j.val,(2:ℝ)^n:=by
        refine Finset.sum_bij (fun i _=>i.val) ?_ ?_ ?_ ?_
        · intro i hi
          exact Finset.mem_range.mpr (show i.val < j.val from (Finset.mem_Iio.mp hi : i < j))
        · intro a ha b hb hab
          exact Fin.ext hab
        · intro n hn
          have hlt:=Finset.mem_range.mp hn
          exact ⟨⟨n,hlt.trans j.isLt⟩,Finset.mem_Iio.mpr hlt,rfl⟩
        · intro i hi
          rfl
      rw [he,geom_sum_eq (by norm_num:(2:ℝ)≠1)]
      ring
end
end Directional
