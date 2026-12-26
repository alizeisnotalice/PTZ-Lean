import R339.CSWZTreeBranching
import R339.CSWZTranslateAsymptotic
namespace R339.CSWZ
open Finset Filter
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 5000000

/-- Finite multi-tree version of the protected branching
regularisation: a common refinement for all finite nested maps and
all recorded levels, with explicit logarithmic costs. This does
not require the maps to arise from an abstract regular tree. -/
theorem joint_tree_regularize {I A:Type*}{R:ℕ}(hR:0<R)(J:Finset I)(hJ:J.Nonempty)
    (Z:Fin R→ℕ→I→A)(hZ:∀i,NestedMaps (Z i))(n:ℕ){L:ℝ}(hL:1<L):
    let H:ℝ:=(Nat.log 2 J.card+1:ℕ)
    let κ:ℝ:=1/(2*((R*(n+1):ℕ):ℝ)*H^(R*(n+1)))
    ∃U⊆J,U.Nonempty∧(J.card:ℝ)/(2*H^(R*(n+1)))≤U.card∧
      (∀i,∀j≤n,Protected J U (Z i j) κ)∧
      (∀i,∀j≤n,∀a∈U.image (Z i j),∀b∈U.image (Z i j),(fiberSet U (Z i j) a).card≤(2/κ)*(fiberSet U (Z i j) b).card)∧
      ∀i,∃g:ℕ→ℝ,Monotone g∧g 0=0∧∀h j:ℕ,h≤j→j≤n→∀y∈U.image (Z i h),
        |Real.log ((descSet U (Z i) h j y).card:ℝ)/Real.log L-(g j-g h)|≤2*Real.log (2/κ)/Real.log L:=by
  dsimp
  let S:=R*(n+1)
  let f:Fin S→I→A:=fun v=>Z (finProdFinEquiv.symm v).1 (finProdFinEquiv.symm v).2.val
  have hS:0<S:=Nat.mul_pos hR (Nat.succ_pos n)
  obtain ⟨U,hUJ,hUN,hUL,hProt,hComp⟩:=joint_fiber_protect_uniform hS J hJ (A:=fun _=>A) f
  let H:ℝ:=(Nat.log 2 J.card+1:ℕ)
  let κ:ℝ:=1/(2*(S:ℝ)*H^S)
  have hP:∀i,∀j≤n,Protected J U (Z i j) κ:=by
    intro i j hj
    let v:Fin S:=finProdFinEquiv (i,⟨j,Nat.lt_succ_of_le hj⟩)
    have he:f v=Z i j:=by
      have hv:finProdFinEquiv.symm v=(i,(⟨j,Nat.lt_succ_of_le hj⟩:Fin (n+1))):=Equiv.symm_apply_apply _ _
      unfold f
      rw [hv]
    simpa only [he] using hProt v
  have hC:∀i,∀j≤n,∀a∈U.image (Z i j),∀b∈U.image (Z i j),(fiberSet U (Z i j) a).card≤(2/κ)*(fiberSet U (Z i j) b).card:=by
    intro i j hj
    let v:Fin S:=finProdFinEquiv (i,⟨j,Nat.lt_succ_of_le hj⟩)
    have he:f v=Z i j:=by
      have hv:finProdFinEquiv.symm v=(i,(⟨j,Nat.lt_succ_of_le hj⟩:Fin (n+1))):=Equiv.symm_apply_apply _ _
      unfold f
      rw [hv]
    simpa only [he] using hComp v
  have hκ:0<κ:=by unfold κ H;have hS':0<(S:ℝ):=Nat.cast_pos.mpr hS;positivity
  have hκ1:κ≤1:=by
    unfold κ
    have h1:1≤H:=by unfold H;norm_cast;omega
    apply (div_le_iff₀ (by positivity:0<2*(S:ℝ)*H^S)).mpr
    have hS':1≤(S:ℝ):=by exact_mod_cast hS
    have h2:1≤H^S:=one_le_pow₀ h1
    nlinarith [mul_le_mul hS' h2 (by norm_num:0≤(1:ℝ)) (by linarith)]
  have hK:1≤2/κ:=(le_div_iff₀ hκ).mpr (by linarith)
  refine ⟨U,hUJ,hUN,hUL,hP,hC,?_⟩
  intro i
  exact actual_branching_log U hUN (Z i) (hZ i) n hK hL (hC i)

/-- The exact sparse-index set; endpoint and cardinality bounds are
independent of the physical resolution. -/
def sparseLevels (n J:ℕ):Finset ℕ:=(Finset.range (J+1)).image fun j=>j*n/J
lemma sparseLevels_zero (n J:ℕ):0∈sparseLevels n J:=by
  exact Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (by omega),by simp⟩
lemma sparseLevels_end (n J:ℕ)(hJ:0<J):n∈sparseLevels n J:=by
  exact Finset.mem_image.mpr ⟨J,Finset.mem_range.mpr (by omega),by rw [Nat.mul_comm,Nat.mul_div_cancel _ hJ]⟩
lemma sparseLevels_card (n J:ℕ):(sparseLevels n J).card≤J+1:=by unfold sparseLevels;exact Finset.card_image_le.trans_eq (Finset.card_range _)
lemma sparseLevels_le (n J:ℕ){x:ℕ}(hx:x∈sparseLevels n J):x≤n:=by
  obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hx
  by_cases hJ:J=0
  · simp [hJ]
  · apply Nat.div_le_of_le_mul
    exact Nat.mul_le_mul_right n (by have H:=Finset.mem_range.mp hj;omega)
lemma sparseLevel_gap (n J j:ℕ)(hJ:0<J):((j+1)*n/J)≤j*n/J+n/J+1:=by
  have h1:=Nat.mod_lt (j*n) hJ
  have h2:=Nat.mod_lt n hJ
  have he1:=Nat.div_add_mod (j*n) J
  have he2:=Nat.div_add_mod n J
  have h:=Nat.mod_lt ((j+1)*n) hJ
  have he:=Nat.div_add_mod ((j+1)*n) J
  have H:((j+1)*n/J)*J<(j*n/J+n/J+2)*J:=by
    calc
      _≤(j+1)*n:=Nat.div_mul_le_self _ _
      _=j*n+n:=by ring
      _=(j*n/J)*J+(n/J)*J+(j*n%J+n%J):=by nlinarith [he1,he2]
      _<(j*n/J+n/J+2)*J:=by rw [Nat.add_mul,Nat.add_mul];omega
  exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right H)
end
end R339.CSWZ
