import R411.ActualDirectional
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Algebra.Module.Cardinality
namespace R411
open Set Filter Metric Polynomial
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 2500000

/-- Full finite general position means every subset of size at most d+1
is affinely independent, not just distinct labelled directions. -/
def geometryGeneralPosition {d : ℕ} {Q : Type} (y : Q→DVec d) : Prop :=
  ∀ k : ℕ,k≤d+1→∀ e : Fin k ↪ Q,AffineIndependent ℝ (y ∘ e)

def geometryMomentPath {d : ℕ} {Q : Type} (y : Q→DVec d) (u : Q→ℝ) (t : ℝ) (q : Q) : DVec d :=
  y q+t•((WithLp.equiv 2 _).symm (fun i : Fin d=>u q^(i.val+1))-y q)

lemma geometryMomentPath_apply {d : ℕ} {Q : Type} (y : Q→DVec d) (u : Q→ℝ) (t : ℝ) (q : Q) (i : Fin d) :
    geometryMomentPath y u t q i=y q i+t*(u q^(i.val+1)-y q i) := rfl

lemma geometryMomentPath_continuous {d : ℕ} {Q : Type} (y : Q→DVec d) (u : Q→ℝ) :
    Continuous (geometryMomentPath y u) := by
  apply continuous_pi
  intro q
  exact continuous_const.add (continuous_id.smul continuous_const)

@[simp] lemma geometryMomentPath_zero {d : ℕ} {Q : Type} (y : Q→DVec d) (u : Q→ℝ) :
    geometryMomentPath y u 0=y := by funext q; simp [geometryMomentPath]

def geometryMomentMatrix {d k : ℕ} {Q : Type} (hk : k≤d+1) (y : Q→DVec d)
    (e : Fin k ↪ Q) : Matrix (Fin k) (Fin k) ℝ :=
  fun i j=>if h : j.val=0 then 1 else y (e i) ⟨j.val-1,by omega⟩

def geometryMomentPolyMatrix {d k : ℕ} {Q : Type} (hk : k≤d+1)
    (y : Q→DVec d) (u : Q→ℝ) (e : Fin k ↪ Q) : Matrix (Fin k) (Fin k) ℝ[X] :=
  fun i j=>if h : j.val=0 then 1 else
    C (y (e i) ⟨j.val-1,by omega⟩)+X*C (u (e i)^j.val-y (e i) ⟨j.val-1,by omega⟩)

lemma geometryMomentPolyMatrix_eval {d k : ℕ} {Q : Type} (hk : k≤d+1)
    (y : Q→DVec d) (u : Q→ℝ) (e : Fin k ↪ Q) (t : ℝ) :
    (geometryMomentPolyMatrix hk y u e).map (eval t)=geometryMomentMatrix hk (geometryMomentPath y u t) e := by
  ext i j
  unfold geometryMomentPolyMatrix geometryMomentMatrix
  simp only [Matrix.map_apply]
  split_ifs with h
  · simp
  · rw [eval_add,eval_mul,eval_C,eval_X,eval_C,geometryMomentPath_apply,show j.val-1+1=j.val by omega]

lemma geometryMomentMatrix_one {d k : ℕ} {Q : Type} (hk : k≤d+1)
    (y : Q→DVec d) (u : Q→ℝ) (e : Fin k ↪ Q) :
    geometryMomentMatrix hk (geometryMomentPath y u 1) e=Matrix.vandermonde (u ∘ e) := by
  ext i j
  unfold geometryMomentMatrix Matrix.vandermonde
  simp only [Matrix.of_apply,Function.comp_apply]
  split_ifs with h
  · rw [h,pow_zero]
  · rw [geometryMomentPath_apply,show j.val-1+1=j.val by omega]
    ring

lemma geometryMomentPoly_det_ne_zero {d k : ℕ} {Q : Type} (hk : k≤d+1)
    (y : Q→DVec d) (u : Q→ℝ) (hu : Function.Injective u) (e : Fin k ↪ Q) :
    (geometryMomentPolyMatrix hk y u e).det≠0 := by
  intro H
  have HH := congrArg (eval (1:ℝ)) H
  change (evalRingHom (1:ℝ)) _=(evalRingHom (1:ℝ)) _ at HH
  rw [RingHom.map_det,map_zero] at HH
  change ((geometryMomentPolyMatrix hk y u e).map (eval (1:ℝ))).det=0 at HH
  rw [geometryMomentPolyMatrix_eval,geometryMomentMatrix_one] at HH
  exact (Matrix.det_vandermonde_ne_zero_iff.mpr (hu.comp e.injective)) HH

lemma geometryMomentMatrix_independent {d k : ℕ} {Q : Type} (hk : k≤d+1)
    (y : Q→DVec d) (e : Fin k ↪ Q) (h : (geometryMomentMatrix hk y e).det≠0) :
    AffineIndependent ℝ (y ∘ e) := by
  rw [affineIndependent_iff_of_fintype]
  intro v hv0 hv i
  rw [Finset.weightedVSub_eq_linear_combination _ hv0] at hv
  have H : Matrix.vecMul v (geometryMomentMatrix hk y e)=0 := by
    ext j
    simp only [Matrix.vecMul,dotProduct,Pi.zero_apply,geometryMomentMatrix]
    by_cases hj : j.val=0
    · simpa [hj] using hv0
    · have HH := congrArg (EuclideanSpace.proj ⟨j.val-1,by omega⟩) hv
      rw [map_sum,map_zero] at HH
      simp only [map_smul,smul_eq_mul,Function.comp_apply] at HH
      simpa [hj] using HH
  exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero h H) i

/-- Generic perturbations really are dense for finite labelled arbitrary
input configurations. Along a moment-curve interpolation every
minor determinant is a nonzero univariate polynomial; only finitely
many scalar perturbation parameters are excluded. -/
theorem geometryGeneralPosition_dense_box {d : ℕ} {Q : Type} [Fintype Q]
    (y : Q→DVec d) (hy : ∀ a j,|y a j|≤1) :
    y∈closure {z : Q→DVec d|(∀ a j,|z a j|≤2) ∧ geometryGeneralPosition z} := by
  let u (q : Q) : ℝ := ((Fintype.equivFin Q q).val:ℝ)
  have hu : Function.Injective u := by
    intro x z h
    apply (Fintype.equivFin Q).injective
    apply Fin.val_injective
    unfold u at h
    exact_mod_cast h
  let Bad := ⋃ k : Fin (d+2),⋃ e : Fin k.val ↪ Q,
    {t : ℝ | IsRoot (geometryMomentPolyMatrix (show k.val≤d+1 by omega) y u e).det t}
  have hBad : Bad.Finite := by
    exact finite_iUnion (fun k=>finite_iUnion (fun e=>finite_setOf_isRoot
      (geometryMomentPoly_det_ne_zero (show k.val≤d+1 by omega) y u hu e)))
  have hDense : Dense Badᶜ := hBad.countable.dense_compl ℝ
  let V : Set (Q→DVec d) := {z | ∀ a j,|z a j|<2}
  have hV : IsOpen V := by
    rw [show V=⋂ a : Q,⋂ j : Fin d,{z : Q→DVec d | |z a j|<2} by ext z; simp [V]]
    exact isOpen_iInter_of_finite (fun a=>isOpen_iInter_of_finite (fun j=>
      isOpen_lt (((EuclideanSpace.proj j).continuous.comp (continuous_apply a)).abs) continuous_const))
  have hY : y∈V := fun a j=>(hy a j).trans_lt (by norm_num)
  let φ := geometryMomentPath y u
  have hφ : Continuous φ := geometryMomentPath_continuous y u
  let T := φ ⁻¹' V ∩ Badᶜ
  have h00 : (0:ℝ)∈φ ⁻¹' V := by simpa [φ] using hY
  have hT : (0:ℝ)∈closure T := by
    apply _root_.mem_closure_iff.2
    intro W hW h0W
    have hO : IsOpen (W∩φ ⁻¹' V) := hW.inter (hV.preimage hφ)
    obtain ⟨t,ht,hB⟩ := hDense.inter_open_nonempty _ hO ⟨0,h0W,h00⟩
    exact ⟨t,ht.1,ht.2,hB⟩
  have hSub : φ '' T⊆{z : Q→DVec d|(∀ a j,|z a j|≤2) ∧ geometryGeneralPosition z} := by
    rintro z ⟨t,ht,rfl⟩
    have hGood : φ t∈V := ht.1
    refine ⟨fun a j=>(hGood a j).le,?_⟩
    intro k hk e
    let k' : Fin (d+2) := ⟨k,by omega⟩
    have hR : ¬IsRoot (geometryMomentPolyMatrix hk y u e).det t := by
      intro hR
      apply ht.2
      apply mem_iUnion.mpr
      refine ⟨k',mem_iUnion.mpr ⟨e,?_⟩⟩
      exact hR
    apply geometryMomentMatrix_independent hk _ e
    intro H
    apply hR
    change (evalRingHom t) _=0
    rw [RingHom.map_det]
    change ((geometryMomentPolyMatrix hk y u e).map (eval t)).det=0
    rw [geometryMomentPolyMatrix_eval]
    exact H
  apply closure_mono hSub
  have H := image_closure_subset_closure_image hφ (show φ 0∈φ '' closure T from ⟨0,hT,rfl⟩)
  simpa [φ] using H

end
end R411
