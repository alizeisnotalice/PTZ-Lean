import Caloric.ActualRestrictedStaticPhaseColumn
import Caloric.ActualNormalizedColumnGlobal

/-! Full merged-window column bound for actual restricted compact carrier. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BigOperators Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Function Finset

set_option maxHeartbeats 600000
theorem actual_restricted_normalized_full_column {K N k:ℕ}{E:Type*}[Fintype E][Nonempty E]{ρ:ℝ}(G:ActualRestrictedGroups k ρ E)(hK:16≤K)(hN:0<N)(hk:0<k)
    (hρ:0<ρ)(hSmall:ρ≤(1/2:ℝ)^8)(hSepρ:2*ρ≤(1/2:ℝ)^18)
    (w:ClockListPhase N)(s:ℝ)(x:Spatial 1)(hx:x∈G.carrier)
    (hs:s∈normalizedNewestOpen (B:=2*K) hN w):
    let len:=normalizedListLength (2*K) N
    let u:=normalizedListOnset (2*K) N w
    let C:=G.carrier
    let Ω:=actualListDomain C len (normalizedListOnset (2*K) N) w
    let L:=√(normalizedListScale (2*K) N:ℝ)
    let h:=renewalResidualOpen s (w (listNewest hN))
    (∫⁻p,fullGroupHitTest Ω C s x (actualClosedAgeWeight len u (9/32)) p∂wienerMeasure 1)≤
      ENNReal.ofReal (2^60*L^2*(1+h^(-1/2:ℝ))) := by
  classical
  dsimp
  let B:=2*K
  let len:=normalizedListLength B N
  let u:=normalizedListOnset B N w
  let C:=G.carrier
  let Ω:=actualListDomain C len (normalizedListOnset B N) w
  let L:=√(normalizedListScale B N:ℝ)
  let h:=renewalResidualOpen s (w (listNewest hN))
  have hB:1≤B:=by unfold B;omega
  have hC:IsCompact C:=G.carrier_compact
  have hΩ:IsOpen Ω:=actualListDomain_open hC.isClosed len (normalizedListOnset B N) w
  have hL:1≤L:=by unfold L;simpa using sqrt_le_sqrt (show (1:ℝ)≤(normalizedListScale B N:ℝ) from normalizedListScale_ge_one hB)
  have hLen(j:Fin N):1≤len j:=normalizedListLength_ge_one hB j
  have hGap(j:Fin N)(m n:ℤ)(hmn:m<n):((n-m:ℤ):ℝ)≤u j n-u j m:=
    normalizedListOnset_integer_gap hB w j hmn
  have hFuture:=normalizedList_future_starts hB hN w
  have hOpen:renewalActualOpenAt s (w (listNewest hN)):=
    (normalizedList_newest_open (B:=B) (by omega) hN w s).mp hs
  have hh:0<h:=(renewalResidualOpen_mem s _ hOpen).1
  have hDelay(a:ℝ)(ha:a∈mergedClosureTimes len u)(hsa:s<a):h≤a-s:=by
    by_contra! hBad
    have hNow:=renewal_open_until_release (w (listNewest hN)) s hOpen (sub_nonneg.2 hsa.le) hBad
    have haNow:renewalActualOpenAt a (w (listNewest hN)):=by rwa [show s+(a-s)=a by ring] at hNow
    exact ha.2 (normalizedNewestOpen_subset hN w ((normalizedList_newest_open (B:=B) (by omega) hN w a).mpr haNow))
  let I:=futureMergedEnds len u s
  letI:Countable I:=((mergedClosureTimes_countable len u).mono inter_subset_left).to_subtype
  let T(a:I):ℝ→ℝ≥0∞:=earlyPhaseTest a.val (nextWindowStart u a.val)
  have hT(a:I):Measurable (T a):=earlyPhaseTest_measurable _ _
  have hP(p:SpatialPath 1):fullGroupHitTest Ω C s x (actualClosedAgeWeight len u (9/32)) p≤
      1+∑'a:I,fullGroupHitTest Ω C s x (T a) p := by
    let τ:=exitTime .forward Ω (x,timeMake s) p
    unfold fullGroupHitTest
    dsimp only
    split_ifs with hF
    · exact actual_age_future_early_bound len u hLen hGap hFuture
        (normalizedNewestOpen_subset hN w hs) (by linarith [ENNReal.toReal_nonneg (a:=τ)])
    · exact zero_le
  change (∫⁻p,fullGroupHitTest Ω C s x (actualClosedAgeWeight len u (9/32)) p∂wienerMeasure 1)≤
    ENNReal.ofReal (2^60*L^2*(1+h^(-1/2:ℝ)))
  apply (lintegral_mono hP).trans
  have hM(a:I):Measurable (fullGroupHitTest Ω C s x (T a)):=
    fullGroupHitTest_fixed_measurable hΩ hC.isClosed.measurableSet s x (hT a)
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,lintegral_tsum (fun a=>(hM a).aemeasurable)]
  have hA(a:I): (∫⁻p,fullGroupHitTest Ω C s x (T a) p∂wienerMeasure 1)≤
      ENNReal.ofReal (literalColumnFactor L (a.val-s))*(32/5) :=
    actual_restricted_normalized_early_phase_column G hK hN hk hρ hSmall hSepρ w s x hx hs ⟨a.val,a.property.1⟩ a.property.2
  apply (add_le_add (le_rfl (a:=(1:ℝ≥0∞))) (tsum_le_tsum hA)).trans
  rw [ENNReal.tsum_mul_right]
  apply (add_le_add (le_rfl (a:=(1:ℝ≥0∞))) (mul_le_mul' (actual_future_merged_factor_budget len u hLen s h L hh hL hDelay) le_rfl)).trans
  rw [show (1:ℝ≥0∞)=ENNReal.ofReal (1:ℝ) by norm_num,show (32/5:ℝ≥0∞)=ENNReal.ofReal (32/5:ℝ) by norm_num [ENNReal.ofReal_div_of_pos],
    ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_add (by norm_num) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (actual_column_budget_arithmetic hL hh)

end Caloric.Actual
