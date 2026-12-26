import R339.CSWZGaussianTail
namespace R339.CSWZ
open MeasureTheory ProbabilityTheory Finset Set
open scoped Classical BigOperators ENNReal NNReal RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000

variable {E I:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

def basisHeadSpan {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(r:ℕ):Submodule ℝ E:=
  Submodule.span ℝ ((Finset.univ.filter (fun i:Fin d=>i.val<r)).image b:Set E)

lemma basisHeadSpan_dim {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(r:ℕ):
    Module.finrank ℝ (basisHeadSpan b r) ≤ r:=by
  unfold basisHeadSpan
  refine (finrank_span_finset_le_card _).trans (Finset.card_image_le.trans ?_)
  let f: {i // i∈Finset.univ.filter (fun i:Fin d=>i.val<r)}→Fin r:=
    fun i=>⟨i.1.val,(Finset.mem_filter.mp i.2).2⟩
  have H:Function.Injective f:=by
    intro x y hxy
    apply Subtype.ext
    apply Fin.ext
    exact congrArg (fun (z:Fin r)=>z.val) hxy
  calc
    _=Fintype.card ↥(Finset.univ.filter (fun i:Fin d=>i.val<r)):=(Fintype.card_coe _).symm
    _≤_:=by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f H

def basisHeadProjection {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(r:ℕ)(x:E):E:=
  b.repr.symm (fun i=>if i.val<r then b.repr x i else 0)

lemma basisHeadProjection_mem {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(r:ℕ)(x:E):
    basisHeadProjection b r x∈basisHeadSpan b r:=by
  unfold basisHeadProjection
  rw [←b.sum_repr_symm]
  apply Submodule.sum_mem
  intro i hi
  by_cases h:i.val<r
  · simp only [h,if_true]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩))
  · simp [h]

lemma basisHeadProjection_tail_sq {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(r:ℕ)(x:E):
    ‖x-basisHeadProjection b r x‖^2=
      ∑i∈Finset.univ.filter (fun i:Fin d=>r ≤ i.val),(basisCoord b i x)^2:=by
  rw [←b.repr.norm_map, map_sub]
  unfold basisHeadProjection
  rw [b.repr.apply_symm_apply,PiLp.norm_sq_eq_of_L2]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  change ‖b.repr x i-(if i.val<r then b.repr x i else 0)‖^2=_
  rw [basisCoord_repr]
  by_cases h:i.val<r
  · simp [h,not_le.mpr h]
  · simp [h,le_of_not_gt h,Real.norm_eq_abs,sq_abs]

/-- Rank detection from actual occupied local cells. All points
in a cell group have diameter D and the group has probability
at least w₀. Minimal affine dimension r at tube-width D+e
forces a genuine covariance tail of at least w₀ e² for every
(r−1)-dimensional subspace of E. -/
theorem finite_item_robust_tail {J:Type*}(A:FiniteArrayItem I E)(g:I→J)(r:ℕ)(D e w0:ℝ)
    (hD:0 ≤ D)(he:0 ≤ e)(hw0:0 ≤ w0)
    (hDiam:∀i∈A.support,∀j∈A.support,g i=g j→‖A.values i-A.values j‖ ≤ D)
    (hMass:∀i∈A.support,w0 ≤ ∑j∈A.support.filter (fun j=>g j=g i),A.weights j)
    (hMinimal:∀W:Submodule ℝ E,Module.finrank ℝ W<r→∀c:E,
      ∃i∈A.support,∀z∈W,D+e ≤ ‖A.values i-(c+z)‖)
    {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(k:ℕ)(hk:k<r):
    w0*e^2 ≤ ∑i∈A.support,A.weights i*‖A.centered i-basisHeadProjection b k (A.centered i)‖^2:=by
  let W:=basisHeadSpan b k
  let c:=finiteMean A.support A.weights A.values
  obtain ⟨i,hi,hFar⟩:=hMinimal W ((basisHeadSpan_dim b k).trans_lt hk) c
  let S:=A.support.filter fun j=>g j=g i
  have hLocal:∀j∈S,e ≤ ‖A.centered j-basisHeadProjection b k (A.centered j)‖:=by
    intro j hj
    obtain ⟨hj',hg⟩:=Finset.mem_filter.mp hj
    let z:=basisHeadProjection b k (A.centered j)
    have hZ:z∈W:=basisHeadProjection_mem b k (A.centered j)
    have H:=hFar z hZ
    have hTriangle:‖A.values i-(c+z)‖ ≤ ‖A.values i-A.values j‖+‖A.centered j-z‖:=by
      have heq:A.values i-(c+z)=(A.values i-A.values j)+(A.centered j-z):=by unfold c FiniteArrayItem.centered;abel
      rw [heq]
      exact norm_add_le ..
    linarith [hDiam i hi j hj' hg.symm]
  calc
    _ ≤ (∑j∈S,A.weights j)*e^2:=mul_le_mul_of_nonneg_right (hMass i hi) (sq_nonneg _)
    _=∑j∈S,A.weights j*e^2:=Finset.sum_mul ..
    _ ≤ ∑j∈S,A.weights j*‖A.centered j-basisHeadProjection b k (A.centered j)‖^2:=Finset.sum_le_sum fun j hj=>mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he (hLocal j hj) 2) (A.weights_nonneg j (Finset.mem_filter.mp hj).1)
    _ ≤ _:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j hj _=>mul_nonneg (A.weights_nonneg j hj) (sq_nonneg _))

lemma covEigen_exact_sum {d:ℕ}(hd:Module.finrank ℝ E=d)(l:List (FiniteArrayItem I E))(i:Fin d):
    covEigen hd l i=(l.map fun A=>A.var (basisCoord (covBasis hd l) i)).sum:=by
  have he:arrayCovOp l (covBasis hd l i)=covEigen hd l i • covBasis hd l i:=(arrayCovOp_symm l).apply_eigenvectorBasis hd i
  have H:=arrayCovOp_quadratic l (covBasis hd l i)
  rw [he,real_inner_smul_right,real_inner_self_eq_norm_sq,(covBasis hd l).orthonormal.1 i,one_pow,mul_one] at H
  exact H

lemma item_variance_tail_sum {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(r:ℕ)(A:FiniteArrayItem I E):
    ∑i∈Finset.univ.filter (fun i:Fin d=>r ≤ i.val),A.var (basisCoord b i)=
      ∑j∈A.support,A.weights j*‖A.centered j-basisHeadProjection b r (A.centered j)‖^2:=by
  unfold FiniteArrayItem.var
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [←Finset.mul_sum,basisHeadProjection_tail_sq b r (A.centered j)]

lemma arrayEigen_tail_identity {d:ℕ}(hd:Module.finrank ℝ E=d)(l:List (FiniteArrayItem I E))(r:ℕ):
    ∑i∈Finset.univ.filter (fun i:Fin d=>r ≤ i.val),covEigen hd l i=
      (l.map fun A=>∑j∈A.support,A.weights j*‖A.centered j-basisHeadProjection (covBasis hd l) r (A.centered j)‖^2).sum:=by
  simp_rw [covEigen_exact_sum hd l]
  let b:=covBasis hd l
  have H:∀l':List (FiniteArrayItem I E),
      (∑i∈Finset.univ.filter (fun i:Fin d=>r ≤ i.val),(l'.map fun A=>A.var (basisCoord b i)).sum)=
      (l'.map fun A=>∑j∈A.support,A.weights j*‖A.centered j-basisHeadProjection b r (A.centered j)‖^2).sum:=by
    intro l'
    induction l' with
    |nil=>simp
    |cons A l' ih=>
      simp only [List.map_cons,List.sum_cons]
      rw [Finset.sum_add_distrib,item_variance_tail_sum,ih]
  exact H l

/-- Actual covariance-rank aggregation without any common
orientation assumption for individual input components. Every
component may have its own minimal affine plane; the common
top-r covariance rank follows from a tail budget. -/
theorem array_rank_from_tail {d:ℕ}(hd:Module.finrank ℝ E=d)(l:List (FiniteArrayItem I E))
    (r:Fin d)(p:ℝ)(hp:0 ≤ p)
    (hTail:(d:ℝ)*p ≤ (l.map fun A=>∑j∈A.support,A.weights j*‖A.centered j-basisHeadProjection (covBasis hd l) r.val (A.centered j)‖^2).sum):
    p ≤ covEigen hd l r:=by
  have hMono:Antitone (covEigen hd l):=(arrayCovOp_symm l).eigenvalues_antitone hd
  rw [←arrayEigen_tail_identity hd l r.val] at hTail
  have hUp:(∑i∈Finset.univ.filter (fun i:Fin d=>r.val ≤ i.val),covEigen hd l i) ≤ (d:ℝ)*covEigen hd l r:=by
    calc
      _ ≤ ∑i∈Finset.univ.filter (fun i:Fin d=>r.val ≤ i.val),covEigen hd l r:=Finset.sum_le_sum fun i hi=>hMono (Finset.mem_filter.mp hi).2
      _ ≤ _:=by
        rw [Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show (Finset.univ.filter (fun i:Fin d=>r.val ≤ i.val)).card ≤ d from by simpa only [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.filter (fun i:Fin d=>r.val ≤ i.val)))) (covEigen_nonneg hd l r)
  have hd0:0<(d:ℝ):=by exact_mod_cast (Nat.zero_lt_of_lt r.isLt)
  exact le_of_mul_le_mul_left (hTail.trans hUp) hd0
end
end R339.CSWZ
