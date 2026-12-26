import R369.ActualCB
import R369.ActualMultiplier
namespace R369.Actual
open Set Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2800000
variable {J:Type} [Fintype J]
variable {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

abbrev HilbertTuple (J:Type) (E:Type*) [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]:=
  PiLp 2 (fun _:J=>E)

def ampTerm (m:ℂ) (ψ:E) (φ:F) (A:EuclideanSpace ℂ J→L[ℂ] EuclideanSpace ℂ J)
    (X:HilbertTuple J E):HilbertTuple J F:=
  (WithLp.equiv 2 (J→F)).symm (fun j=>(m*(A (ampCoord ψ (fun j=>X j))) j) • φ)

lemma ampTerm_pair (m:ℂ) (ψ:E) (φ:F) (A:EuclideanSpace ℂ J→L[ℂ] EuclideanSpace ℂ J)
    (X:HilbertTuple J E) (Y:HilbertTuple J F):
    inner ℂ Y (ampTerm m ψ φ A X)=
      m*inner ℂ (ampCoord φ (fun j=>Y j)) (A (ampCoord ψ (fun j=>X j))):=by
  rw [PiLp.inner_apply,PiLp.inner_apply,mul_sum]
  apply sum_congr rfl
  intro j _
  change inner ℂ (Y j) ((m*(A (ampCoord ψ (fun j=>X j))) j) • φ)=_
  rw [inner_smul_right,RCLike.inner_apply,starRingEnd_apply]
  change m*(A (ampCoord ψ (fun j=>X j))) j*inner ℂ (Y j) φ =
    m*((A (ampCoord ψ (fun j=>X j))) j*star (inner ℂ φ (Y j)))
  have hI:star (inner ℂ φ (Y j))=inner ℂ (Y j) φ:=inner_conj_symm (Y j) φ
  rw [hI]
  ring

lemma ampTerm_factored (m a b:ℂ) (h:a*star b=m) (ψ:E) (φ:F)
    (A:EuclideanSpace ℂ J→L[ℂ] EuclideanSpace ℂ J) (X:HilbertTuple J E):
    ampTerm m ψ φ A X=(WithLp.equiv 2 (J→F)).symm
        (fun j=>(A (ampCoord (b • ψ) (fun j=>X j))) j • (a • φ)):=by
  have hCoord:ampCoord (b • ψ) (fun j=>X j)=star b • ampCoord ψ (fun j=>X j):=by
    ext j
    change inner ℂ (b • ψ) (X j)=star b*inner ℂ ψ (X j)
    rw [inner_smul_left,starRingEnd_apply]
  unfold ampTerm
  congr 1;funext j
  rw [hCoord,map_smul,smul_smul]
  change (m*(A (ampCoord ψ (fun j=>X j))) j) • φ=
      (star b*(A (ampCoord ψ (fun j=>X j))) j*a) • φ
  rw [←h]
  congr 1;ring

lemma ampCoord_entry_bound (v:EuclideanSpace ℂ J) (j:J):‖v j‖^2≤‖v‖^2:=by
  rw [EuclideanSpace.norm_eq,Real.sq_sqrt (sum_nonneg (fun _ _=>sq_nonneg _))]
  exact single_le_sum (f:=fun j=>‖v j‖^2) (fun _ _=>sq_nonneg _) (mem_univ j)

theorem ampTerm_series_summable [CompleteSpace F]
    (m:ℕ→ℂ) (ψ:ℕ→E) (φ:ℕ→F) (h:seriesCost m ψ φ<⊤)
    (A:ℕ→EuclideanSpace ℂ J→L[ℂ] EuclideanSpace ℂ J) (hA:∀ i,‖A i‖≤1)
    (X:HilbertTuple J E):
    Summable (fun i=>ampTerm (m i) (ψ i) (φ i) (A i) X):=by
  obtain ⟨L,hL,hC⟩:=finite_series_bound m ψ φ h
  obtain ⟨α,β,hfac,hP,hQ⟩:=series_factors_lt m ψ φ hC
  let a:=fun i=>α i • φ i
  let b:=fun i=>β i • ψ i
  let c:=fun i j=>(A i (ampCoord (b i) (fun j=>X j))) j
  have hPoint (i:ℕ) (j:J):‖c i j‖^2≤∑ k:J,‖inner ℂ (b i) (X k)‖^2:=by
    unfold c
    apply (ampCoord_entry_bound _ _).trans
    rw [←ampCoord_sq]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    exact ((A i).le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right (hA i) (norm_nonneg (ampCoord (b i) (fun j=>X j))))
  have hCs (j:J):Summable (fun i=>‖c i j‖^2):=by
    apply summable_of_sum_le (fun _=>sq_nonneg _)
    intro s
    apply le_trans (sum_le_sum (fun i _=>hPoint i j))
    rw [sum_comm]
    exact sum_le_sum (fun k _=>finite_bessel_scaled b hL.le hQ s (X k))
  have hS:Summable (fun i=>fun j=>c i j • a i):=Pi.summable.mpr (fun j=>synthesis_summable a hL.le hP (fun i=>c i j) (hCs j))
  have H:Summable (fun i=>(PiLp.continuousLinearEquiv 2 ℂ (fun _:J=>F)).symm (fun j=>c i j • a i)):=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _:J=>F)).symm.summable.mpr hS
  have he (i:ℕ):ampTerm (m i) (ψ i) (φ i) (A i) X=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _:J=>F)).symm (fun j=>c i j • a i):=ampTerm_factored (m i) (α i) (β i) (hfac i) (ψ i) (φ i) (A i) X
  simpa only [←he] using H

lemma tuple_norm_sq (X:HilbertTuple J E):‖X‖^2=∑ j,‖X j‖^2:=by
  rw [PiLp.norm_eq_of_L2,Real.sq_sqrt (sum_nonneg (fun _ _=>sq_nonneg _))]

lemma finite_ampTerm_pair (m:ℕ→ℂ) (ψ:ℕ→E) (φ:ℕ→F)
    (s:Finset ℕ) (A:ℕ→EuclideanSpace ℂ J→L[ℂ] EuclideanSpace ℂ J)
    (X:HilbertTuple J E) (Y:HilbertTuple J F):
    inner ℂ Y (∑ i∈s,ampTerm (m i) (ψ i) (φ i) (A i) X)=
      ampPair (fun i:↥s=>m i.1) (fun i=>ψ i.1) (fun i=>φ i.1) (fun i=>A i.1) (fun j=>X j) (fun j=>Y j):=by
  rw [inner_sum]
  simp_rw [ampTerm_pair]
  unfold ampPair
  exact (sum_attach s (fun i=>m i*inner ℂ (ampCoord (φ i) (fun j=>Y j)) (A i (ampCoord (ψ i) (fun j=>X j))))).symm

end
end R369.Actual
