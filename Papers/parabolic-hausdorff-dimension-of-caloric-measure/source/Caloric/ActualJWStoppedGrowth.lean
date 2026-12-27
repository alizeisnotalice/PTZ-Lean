import Caloric.ActualJWNeighborCover
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
/-! Quantitative actual stopped linear growth (Jones--Wolff (2.2)).
All scales at least the retained ownership side are included,
using the strictly larger dyadic ancestor when the radius equals
a grid scale and the probability bound for the top-range radii.
Source-only. -/
noncomputable section
open scoped Classical ENNReal
namespace Caloric.Actual
open Set MeasureTheory
namespace JWGridSquare
variable {N:ℕ}

theorem strict_coarse_scale_exists (P:JWGridSquare N){r:ℝ}
    (hr:(P.unitSide:ℝ)≤r)(hrTop:r<(2:ℝ)^N):
    ∃ Q:JWGridSquare N,P.cell⊆Q.cell∧Q.level<P.level∧
      r<(Q.unitSide:ℝ)∧(Q.unitSide:ℝ)≤2*r:=by
  classical
  have hex:∃j:ℕ,r<(2:ℝ)^j:=⟨N,hrTop⟩
  let j:=Nat.find hex
  have hj:r<(2:ℝ)^j:=Nat.find_spec hex
  have hjN:j≤N:=Nat.find_min' hex hrTop
  have hPside:(P.unitSide:ℝ)=(2:ℝ)^(N-(P.level:ℕ)):=by
    unfold unitSide
    push_cast
    rfl
  have hjP:N-(P.level:ℕ)<j:=by
    by_contra H
    have h:=pow_le_pow_right₀ (by norm_num:(1:ℝ)≤2) (le_of_not_gt H)
    rw [←hPside] at h
    exact (not_lt_of_ge (h.trans hr)) hj
  have hjpos:0<j:=by omega
  have hPrev:¬r<(2:ℝ)^(j-1):=Nat.find_min hex (by omega:j-1<j)
  have hUp:(2:ℝ)^j≤2*r:=by
    rw [show j=(j-1)+1 by omega,pow_succ]
    exact mul_le_mul_of_nonneg_right (le_of_not_gt hPrev) (by norm_num)
      |>.trans_eq (mul_comm _ _)
  let l:Fin (N+1):=⟨N-j,by omega⟩
  have hL:l<P.level:=by
    change N-j<(P.level:ℕ)
    omega
  let Q:=P.ancestorAt l
  have hS:(Q.unitSide:ℝ)=(2:ℝ)^j:=by
    unfold unitSide
    change (((2:ℤ)^(N-(l:ℕ)):ℤ):ℝ)=(2:ℝ)^j
    have he:N-(l:ℕ)=j:=by
      change N-(N-j)=j
      omega
    rw [he]
    push_cast
    rfl
  exact ⟨Q,ancestorAt_contains P l hL.le,hL,by rwa [hS],by rwa [hS]⟩

theorem physicalMesh_mul_top (N:ℕ):physicalMesh N*(2:ℝ)^N=1:=by
  unfold physicalMesh
  exact inv_mul_cancel₀ (by positivity)

end JWGridSquare
open JWGridSquare
namespace JWStoppingState
variable {N k:ℕ}{O:Finset (JWGridSquare N)}

/-- Exact physical-scale ball growth bound. Here r is expressed
in minimum-grid coordinates; r·physicalMesh N is the actual
Euclidean radius. This is a true consequence of the geometric
finite stopping process on an actual probability measure. -/
theorem actual_stopped_linear_growth
    (C:JWStoppingState N k O (allAncestors O))
    (μ:Measure (Fin 2→ℝ))[IsProbabilityMeasure μ]
    (hSupp:μ C.actualObstacleᶜ=0)
    {M:ℝ}(hM:1≤M)(hk:2≤k)(hStop:∀Q,¬C.heavy μ M Q)
    {P:JWGridSquare N}(hP:P∈C.active){x:Fin 2→ℝ}(hx:x∈P.cell)
    {r:ℝ}(hr:(P.unitSide:ℝ)≤r):
    μ (actualOpenBall x r)≤ENNReal.ofReal (18*M*(r*physicalMesh N)):=by
  have hMpos:0<M:=by linarith
  by_cases hTop:r<(2:ℝ)^N
  · obtain ⟨Q,hPQ,hLev,hLo,hHi⟩:=strict_coarse_scale_exists P hr hTop
    have h:=C.stopped_ball_at_coarse_level μ hSupp hMpos hk hStop hP hx
      hPQ hLev hLo.le
    apply h.trans
    apply ENNReal.ofReal_le_ofReal
    unfold side
    have hh:=mul_le_mul_of_nonneg_right hHi (physicalMesh_pos N).le
    nlinarith [mul_le_mul_of_nonneg_left hh (by positivity:0≤9*M)]
  · have hR:(2:ℝ)^N≤r:=le_of_not_gt hTop
    have hrmesh:1≤r*physicalMesh N:=by
      have h:=mul_le_mul_of_nonneg_right hR (physicalMesh_pos N).le
      rwa [mul_comm ((2:ℝ)^N),physicalMesh_mul_top] at h
    have ht:(1:ℝ)≤18*M*(r*physicalMesh N):=by
      nlinarith [mul_le_mul_of_nonneg_left hrmesh (by positivity:0≤18*M)]
    calc
      _≤μ univ:=measure_mono (Set.subset_univ _)
      _=1:=measure_univ
      _≤_:=by simpa using ENNReal.ofReal_le_ofReal ht

end JWStoppingState
#print axioms JWGridSquare.strict_coarse_scale_exists
#print axioms JWStoppingState.actual_stopped_linear_growth
end Caloric.Actual
