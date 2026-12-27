import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
namespace PlanarFourier.OST
open Finset Complex
open scoped Classical BigOperators RealInnerProductSpace
noncomputable section

lemma norm_inner_symm {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H](x y:H):
    ‖inner ℂ x y‖=‖inner ℂ y x‖:=by
  exact _root_.norm_inner_symm (𝕜:=ℂ) x y

lemma finite_synthesis_gram {ι H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H]
    (S:Finset ι)(v:ι→H)(c:ι→ℂ):
    ‖∑ i∈S,c i • v i‖^2≤
      ∑ i∈S,∑ j∈S,‖c i‖*‖c j‖*‖inner ℂ (v i) (v j)‖:=by
  let y:=∑ i∈S,c i • v i
  have hy : ‖y‖^2=‖inner ℂ y y‖:=by
    rw [inner_self_eq_norm_sq_to_K]
    simp
  rw [hy]
  unfold y
  simp_rw [sum_inner,inner_sum,inner_smul_left,inner_smul_right]
  calc
    _≤∑ i∈S,‖∑ j∈S,star (c i)*(c j*inner ℂ (v i) (v j))‖:=norm_sum_le _ _
    _≤∑ i∈S,∑ j∈S,‖star (c i)*(c j*inner ℂ (v i) (v j))‖:=sum_le_sum (fun i _=>norm_sum_le _ _)
    _=_:=by simp only [norm_mul,norm_star,mul_assoc]

end
end PlanarFourier.OST
