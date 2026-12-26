import Mathlib
namespace R339.CSWZ
open Finset
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000

def finiteMean {I E:Type*}[AddCommGroup E][Module ℝ E](S:Finset I)(w:I→ℝ)(X:I→E):E:=
  ∑x∈S,w x • X x
def finiteVar {I:Type*}(S:Finset I)(w:I→ℝ)(X:I→ℝ):ℝ:=
  ∑x∈S,w x*(X x-finiteMean S w X)^2

lemma weighted_center_zero {I:Type*}(S:Finset I)(w X:I→ℝ)(hProb:∑x∈S,w x=1):
    ∑x∈S,w x*(X x-finiteMean S w X)=0:=by
  simp_rw [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul]
  unfold finiteMean
  rw [hProb,one_mul]
  simp [smul_eq_mul]

lemma independent_sum_mean {I J:Type*}(S:Finset I)(T:Finset J)(w:I→ℝ)(v:J→ℝ)(X:I→ℝ)(Y:J→ℝ)
    (hS:∑x∈S,w x=1)(hT:∑y∈T,v y=1):
    finiteMean (S×ˢT) (fun p=>w p.1*v p.2) (fun p=>X p.1+Y p.2)=finiteMean S w X+finiteMean T v Y:=by
  unfold finiteMean
  simp only [smul_eq_mul,Finset.sum_product]
  have he:∀x:I,∀y:J,w x*v y*(X x+Y y)=w x*X x*v y+w x*(v y*Y y):=by intros;ring
  simp_rw [he,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul]
  rw [hS,hT]
  simp

/-- Actual independent finite-product variance addition; no
independence premise is asserted without product weights. -/
theorem independent_sum_variance {I J:Type*}(S:Finset I)(T:Finset J)(w:I→ℝ)(v:J→ℝ)(X:I→ℝ)(Y:J→ℝ)
    (hS:∑x∈S,w x=1)(hT:∑y∈T,v y=1):
    finiteVar (S×ˢT) (fun p=>w p.1*v p.2) (fun p=>X p.1+Y p.2)=finiteVar S w X+finiteVar T v Y:=by
  unfold finiteVar
  rw [independent_sum_mean S T w v X Y hS hT,Finset.sum_product]
  have he:∀x:I,∀y:J,w x*v y*(X x+Y y-(finiteMean S w X+finiteMean T v Y))^2=
      (w x*(X x-finiteMean S w X)^2)*v y+w x*(v y*(Y y-finiteMean T v Y)^2)+
      2*(w x*(X x-finiteMean S w X))*(v y*(Y y-finiteMean T v Y)):=by intros;ring
  simp_rw [he,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul]
  rw [hS,hT,weighted_center_zero T v Y hT]
  ring

def finiteCovMatrix {I:Type*}{d:ℕ}(S:Finset I)(w:I→ℝ)(X:I→EuclideanSpace ℝ (Fin d)):Matrix (Fin d) (Fin d) ℝ:=
  fun i j=>∑x∈S,w x*(X x-finiteMean S w X) i*(X x-finiteMean S w X) j
lemma finiteCovMatrix_symm {I:Type*}{d:ℕ}(S:Finset I)(w:I→ℝ)(X:I→EuclideanSpace ℝ (Fin d)):
    (finiteCovMatrix S w X).transpose=finiteCovMatrix S w X:=by
  ext i j
  unfold finiteCovMatrix
  simp only [Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun x _=>by ring

lemma finiteCovMatrix_quadratic {I:Type*}{d:ℕ}(S:Finset I)(w:I→ℝ)(X:I→EuclideanSpace ℝ (Fin d))(v:Fin d→ℝ):
    dotProduct v ((finiteCovMatrix S w X).mulVec v)=
      ∑x∈S,w x*(∑i:Fin d,v i*(X x-finiteMean S w X) i)^2:=by
  unfold finiteCovMatrix Matrix.mulVec dotProduct
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  simp_rw [Finset.sum_comm (s:=Finset.univ) (t:=S)]
  apply Finset.sum_congr rfl
  intro x hx
  rw [pow_two]
  simp_rw [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

lemma finiteCovMatrix_quadratic_nonnegative {I:Type*}{d:ℕ}(S:Finset I)(w:I→ℝ)(hw:∀x∈S,0≤w x)(X:I→EuclideanSpace ℝ (Fin d))(v:Fin d→ℝ):
    0≤dotProduct v ((finiteCovMatrix S w X).mulVec v):=by
  rw [finiteCovMatrix_quadratic]
  exact Finset.sum_nonneg fun x hx=>mul_nonneg (hw x hx) (sq_nonneg _)

def finitePlaneVariance {I E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E]
    (S:Finset I)(w:I→ℝ)(X:I→E)(W:Submodule ℝ E)[W.HasOrthogonalProjection]:ℝ:=
  ∑x∈S,w x*‖(X x-finiteMean S w X)-(W.orthogonalProjection (X x-finiteMean S w X):E)‖^2

/-- Actual finite Chebyshev concentration on a true affine
subspace from variance transverse to its orthogonal projection.
There is no concentration premise in the conclusion. -/
theorem finite_plane_concentration {I E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E]
    (S:Finset I)(w:I→ℝ)(X:I→E)(W:Submodule ℝ E)[W.HasOrthogonalProjection]
    (hw:∀x∈S,0≤w x)(hProb:∑x∈S,w x=1)
    {r V:ℝ}(hr:0<r)(hV:finitePlaneVariance S w X W≤V):
    let T:=S.filter fun x=>∃y∈W,‖X x-(finiteMean S w X+y)‖<r
    1-V/r^2≤∑x∈T,w x:=by
  dsimp
  let T:=S.filter fun x=>∃y∈W,‖X x-(finiteMean S w X+y)‖<r
  have hT:T⊆S:=Finset.filter_subset _ _
  have hBad:∀x∈S\T,r≤‖(X x-finiteMean S w X)-(W.orthogonalProjection (X x-finiteMean S w X):E)‖:=by
    intro x hx
    have hxS: x∈S:=(Finset.mem_sdiff.mp hx).1
    have hxT:x∉T:=(Finset.mem_sdiff.mp hx).2
    by_contra! H
    let y:=W.orthogonalProjection (X x-finiteMean S w X)
    exact hxT (Finset.mem_filter.mpr ⟨hxS,⟨y.val,y.property,by
      have he:X x-(finiteMean S w X+y.val)=(X x-finiteMean S w X)-y.val:=by abel
      rw [he]
      exact H⟩⟩)
  have hUp:r^2*(∑x∈S\T,w x)≤V:=by
    refine le_trans ?_ hV
    unfold finitePlaneVariance
    rw [Finset.mul_sum]
    calc
      _≤∑x∈S\T,w x*‖(X x-finiteMean S w X)-(W.orthogonalProjection (X x-finiteMean S w X):E)‖^2:=by
        apply Finset.sum_le_sum
        intro x hx
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le (hBad x hx) _) (hw x (Finset.mem_sdiff.mp hx).1)
      _≤_:=Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun x hx _=>mul_nonneg (hw x hx) (sq_nonneg _)
  have hME:(∑x∈S\T,w x)+(∑x∈T,w x)=1:=by rw [Finset.sum_sdiff hT,hProb]
  have hUp':(∑x∈S\T,w x)≤V/r^2:=(le_div_iff₀ (sq_pos_of_pos hr)).mpr (by simpa [mul_comm] using hUp)
  change 1-V/r^2≤∑x∈T,w x
  linarith

end
end R339.CSWZ
