import Caloric.ActualRenewalExperimentDelay

/-! Literal subsequent chosen-index conditional edge in Lemma9:
a reached prefix with an actual last launch has the selected older
phase closed at launch, because a strictly younger oldest open
index was then chosen. Choosing i next forces it open at the
actual current-list hit. The genuine phase hazard combined with
the genuine selected Wiener delay gives 65536 times the exact
ratio of spatial scales. No stochastic edge bound is assumed.
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 850000

theorem renewal_actual_experiment_next_choice {n J K:ℕ}(hK:16 ≤ K){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel κ]
    (hκ:renewalInputLawAdapted (fun j=>renewalListScale (2*K) a j.val)
      (fun j=>renewalListScale_pos (by omega) ha j.val) κ)
    {C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty)(x₀:ℝ)
    (i:Fin (n+1))(w₀:RenewalPhase){m₀ m₁:ℕ}
    (hi:i.val<m₁)(hm:m₁ ≤ m₀)(hmn:m₀ ≤ n)
    (M:Fin J→ℕ)(I:Fin J→ Fin (n+1))
    (hM:∀j,m₀ ≤ M j)(hI:∀j,i.val<(I j).val)
    (hLaunch:∃j,M j=m₀)
    (f:RenewalIncomingParam n→ℝ≥0∞)(hf:Measurable f)
    (hfPast:renewalInputDensityAdapted (fun j=>renewalListScale (2*K) a j.val)
      (fun j=>renewalListScale_pos (by omega) ha j.val) f)
    (hOpenZero:∀w t,¬renewalActualOpenAt (t/renewalListScale (2*K) a n) (w (Fin.last n))→ f (w,t)=0):
    let S:Fin J→ RenewalExperiment n→ℝ≥0∞:=fun j=>renewalExperimentElapsed (2*K) a κ C x₀ (M j)
    let T:=renewalExperimentElapsed (2*K) a κ C x₀ m₀
    let U:=renewalExperimentElapsed (2*K) a κ C x₀ m₁
    let G:RenewalExperiment n→ℝ≥0∞:={v|renewalElapsedFinite S T U v}.indicator
      (renewalExperimentPrefixWeight (2*K) a κ C x₀ M I f)
    let rVec:Fin (n+1)→ℝ:=fun j=>renewalListScale (2*K) a j.val
    (∫⁻v,{v|renewalChoosesOlder rVec v.1 (v.2.1+(U v).toReal) m₁ i}.indicator G v
      ∂renewalExperimentLaw n)≤
      ENNReal.ofReal (65536*√(renewalListScale (2*K) a m₁)/√(rVec i))*
        ∫⁻v,G v∂renewalExperimentLaw n:=by
  classical
  intro S T U G rVec
  have hB:0<2*K:=by omega
  let r:=rVec i
  let H:=√r
  have hr:0<r:=renewalListScale_pos hB ha i.val
  have hH:0<H:=Real.sqrt_pos.2 hr
  have hrSq:H^2=r:=Real.sq_sqrt hr.le
  let A:Set (RenewalExperiment n):=
    {v|renewalChoosesOlder rVec v.1 (v.2.1+(U v).toReal) m₁ i}
  let E:Set (RenewalExperiment n):=
    {v|¬renewalActualOpenAt ((v.2.1+(T v).toReal)/r) (v.1 i)∧
      renewalActualOpenAt ((v.2.1+(U v).toReal)/r) (v.1 i)}
  have hPoint:∀v,A.indicator G v ≤ E.indicator G v:=by
    intro v
    by_cases hA:v∈A
    · by_cases hE:v∈E
      · rw [indicator_of_mem hA,indicator_of_mem hE]
      · have hG:G v=0:=by
          by_cases hFin:renewalElapsedFinite S T U v
          · unfold G
            rw [indicator_of_mem hFin]
            unfold renewalExperimentPrefixWeight
            let P:Prop:=∀j,renewalChoosesOlder rVec v.1 (v.2.1+(S j v).toReal) (M j) (I j)
            have hNot:¬P:=by
              intro hp
              obtain ⟨j,hj⟩:=hLaunch
              have hc:(P→ False):=by
                intro hv
                have hClosed:¬renewalActualOpenAt ((v.2.1+(S j v).toReal)/r) (v.1 i):=
                  (hv j).2.2 i (hI j)
                have hJ:S j v=T v:=by simp [S,T,hj]
                rw [hJ] at hClosed
                exact hE ⟨hClosed,hA.2.1⟩
              exact hc hp
            exact indicator_of_notMem hNot _
          · unfold G
            exact indicator_of_notMem hFin _
        rw [indicator_of_mem hA,hG]
        exact bot_le
    · rw [indicator_of_notMem hA]
      exact bot_le
  have hHaz:=renewal_actual_experiment_edge_hazard hB ha κ hκ hC.isClosed x₀
    i w₀ hi hm M I hM hI f hf hfPast
  have hDelay:=renewal_experiment_delay_bound hK ha κ hC hCn x₀ hm hmn M I hM f hf hOpenZero hH
  rw [hrSq] at hDelay
  exact (lintegral_mono hPoint).trans (hHaz.trans hDelay)

end Caloric.Actual
