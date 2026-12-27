import Caloric.ActualSourceBoundaryRegular
import Caloric.ActualExceptionalMeasurable
import Caloric.ActualEssentialBoundaryLimit

/-! Final literal source stochastic regularity statement at M=66.
Precisely the source parabolic exceptional dimension n-1+1/33
and all essential-subspace continuous bounded data limits. Analytic
BG PWB identification and the heat-capacity definition are separate
from this actual Wiener theorem. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BoundedContinuousFunction ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real Metric
set_option maxHeartbeats 1800000

def actualStochasticIrregular {n:ℕ}(Ω:Set (SpaceTime n))(c:Clock):Set (SpaceTime n):=
  {z∈frontier Ω|wienerMeasure n (actualImmediateReturn c Ω z)≠1}

theorem actual_source_stochastic_irregular_sub {M:ℕ}(hM:19≤M)(u:ℕ→ℤ→ℝ)
    (hSep:∀i j k,j<k→26*anchorRad (2*sourceListK M) i≤u i k-u i j)(n:ℕ)(c:Clock):
    actualStochasticIrregular (sourceBoundedDomain (sourceLiteralBlock M u) : Set (SpaceTime (n+1))) c
      ⊆sourceInteriorExceptional M n u:=by
  intro z hz
  by_contra hn
  exact hz.2 (actual_source_boundary_immediate hM u hSep n c z hz.1 hn)

theorem actual_source_stochastic_irregular_dim {M:ℕ}(hM:19≤M)(u:ℕ→ℤ→ℝ)
    (hSep:∀i j k,j<k→26*anchorRad (2*sourceListK M) i≤u i k-u i j)(n:ℕ)(c:Clock):
    dimH (actualStochasticIrregular (sourceBoundedDomain (sourceLiteralBlock M u) : Set (SpaceTime (n+1))) c)
      ≤ENNReal.ofReal ((n:ℝ)+2/(M:ℝ)):=
  (dimH_mono (actual_source_stochastic_irregular_sub hM u hSep n c)).trans
    (actual_source_interior_exceptional_dim hM u hSep n)

theorem actual_source_essential_test_limit {M:ℕ}(hM:19≤M)(u:ℕ→ℤ→ℝ)
    (hSep:∀i j k,j<k→26*anchorRad (2*sourceListK M) i≤u i k-u i j)(n:ℕ)
    (q:bgEssentialBoundary (sourceBoundedDomain (sourceLiteralBlock M u) : Set (SpaceTime (n+1))))
    (hBad:q.val∉sourceInteriorExceptional M n u)
    (zj:ℕ→SpaceTime (n+1))(hInside:∀j,zj j∈sourceBoundedDomain (sourceLiteralBlock M u))
    (hz:Tendsto zj atTop (𝓝 q.val))
    (φ:bgEssentialBoundary (sourceBoundedDomain (sourceLiteralBlock M u) : Set (SpaceTime (n+1)))→ᵇℝ):
    Tendsto (fun j=>∫w,φ w∂actualEssentialExitMeasure
      (sourceBoundedDomain (sourceLiteralBlock M u)) (zj j)) atTop (𝓝 (φ q)):=by
  let D:=sourceLiteralBlock M u
  let Ω:=sourceBoundedDomain (n:=n) D
  have hG:=sourceLiteralBlock_geometry hM u
  have hΩ:IsOpen Ω:=sourceBoundedDomain_open hG.1 (sourceLiteralBlock_unit_bound hM u) hG.2.2
  have hFront:q.val∈frontier Ω:=by
    rcases q.2 with h|h
    · exact h.1
    · exact h.1.1
  have hReg:=actual_source_boundary_immediate hM u hSep n .backward q.val hFront hBad
  exact actual_essential_boundary_test hΩ ⟨q.val,(hΩ.frontier_eq.symm ▸ hFront).2⟩
    (by norm_num :(-1:ℝ)<1) (fun w hw=>abs_lt.mp (sourceBoundedDomain_subset_box D hw).2)
    q hReg zj hInside hz φ

theorem actual_source_66_exceptional (u:ℕ→ℤ→ℝ)
    (hSep:∀i j k,j<k→26*anchorRad (2*sourceListK 66) i≤u i k-u i j)(n:ℕ):
    ∃E:Set (SpaceTime (n+1)),MeasurableSet E∧dimH E≤ENNReal.ofReal ((n:ℝ)+1/33)∧
      (∀c:Clock,∀z∈sourceBoundedDomain (sourceLiteralBlock 66 u),
        caloricMeasure (wienerMeasure (n+1)) c (sourceBoundedDomain (sourceLiteralBlock 66 u)) z E=0)∧
      (∀c:Clock,actualStochasticIrregular (sourceBoundedDomain (sourceLiteralBlock 66 u)) c⊆E):=by
  refine ⟨sourceInteriorExceptional 66 n u,
    actual_sourceInteriorExceptional_measurable (by norm_num) u n,?_,?_,?_⟩
  · have h:=actual_source_interior_exceptional_dim (M:=66) (by norm_num) u hSep n
    norm_num at h ⊢
    exact h
  · exact fun c z hz=>actual_source_exceptional_caloric_null (by norm_num) u hSep n c hz
  · exact fun c=>actual_source_stochastic_irregular_sub (by norm_num) u hSep n c

end Caloric.Actual
