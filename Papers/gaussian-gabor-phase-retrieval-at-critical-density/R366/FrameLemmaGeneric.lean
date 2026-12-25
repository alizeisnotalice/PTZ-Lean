import R366.WeakUniquenessCategory
import R366.StrictFrameActual
namespace R366
open Set Filter Complex
open scoped Classical Topology ENNReal
noncomputable section
set_option maxHeartbeats 400000

abbrev genericSampleLp (J:Type*):=lp (fun _:J=>ℂ) 2

def genericLpEval {J:Type*}(j:J):genericSampleLp J→L[ℂ] ℂ:=
  LinearMap.mkContinuous
    { toFun:=fun x=>x j
      map_add':=fun x y=>by rw[lp.coeFn_add,Pi.add_apply]
      map_smul':=fun c x=>by rw[lp.coeFn_smul,Pi.smul_apply];rfl }
    1 (fun x=>by simp only[one_mul];exact lp.norm_apply_le_norm (by norm_num: (2:ℝ≥0∞)≠0) x j)

/-- Literal Lemma 2.1 on any countable sample index type and complete
complex Hilbert space. The lower-bound assumption is exactly the bounded
below sampling assumption in the paper, not a replacement of the theorem. -/
theorem frame_generic_unique_Gdelta {H J:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H][Countable J]
    (T:H→L[ℂ] genericSampleLp J){B:ℝ}(hB:0<B)(hLower:∀ f,‖f‖≤B*‖T f‖):
    IsGδ (uniquenessSet (fun f j=>T f j)):=by
  let a(j:J):H:=(InnerProductSpace.toDual ℂ H).symm ((genericLpEval j).comp T)
  have hEq:atomSample a=(fun f j=>T f j):=by
    funext f j
    change inner ℂ (a j) f=T f j
    dsimp[a]
    rw [InnerProductSpace.toDual_symm_apply]
    rfl
  have hInj:Function.Injective (atomSample a):=by
    intro f g h
    rw [hEq] at h
    have hT:T f=T g:=by ext j;exact congrFun h j
    apply sub_eq_zero.mp
    have HH:=hLower (f-g)
    rw [map_sub,hT,sub_self,norm_zero,mul_zero] at HH
    exact norm_eq_zero.mp (le_antisymm HH (norm_nonneg _))
  rw [←hEq]
  exact injective_atom_unique_Gdelta a hInj

end
end R366
