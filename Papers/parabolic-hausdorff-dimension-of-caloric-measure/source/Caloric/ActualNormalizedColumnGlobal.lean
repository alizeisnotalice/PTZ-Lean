import Caloric.ActualStaticPhaseColumn
import Caloric.ActualRenewalAcceptedRun

/-! Full genuine fixed-environment column bound. Late capped ages
cost at most one true hit probability; early ages are the disjoint
actual closed phases and the separated true closure sum has the
source 19/3 budget. No stochastic independence is assumed at a
selected stopping state. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BigOperators
namespace Caloric.Actual
set_option maxHeartbeats 600000
open Set Filter MeasureTheory ProbabilityTheory Real Function Finset

def futureMergedEnds {N:ℕ}(len:Fin N→ℝ)(u:Fin N→ℤ→ℝ)(s:ℝ):Set ℝ:=
  mergedClosureTimes len u∩Ioi s

theorem actual_future_merged_factor_budget {N:ℕ}(len:Fin N→ℝ)(u:Fin N→ℤ→ℝ)
    (hLen:∀k,1≤len k)(s h L:ℝ)(hh:0<h)(hL:1≤L)
    (hDelay:∀a∈mergedClosureTimes len u,s<a→ h≤a-s):
    (∑'a:futureMergedEnds len u s,ENNReal.ofReal (literalColumnFactor L (a.val-s)))≤
      ENNReal.ofReal (2^12*h^(-1/2:ℝ)+2^54*L^2*(19/3)) := by
  let I:=futureMergedEnds len u s
  let I₁: Set ℝ:={a|a∈mergedClosureTimes len u∧s<a∧a-s<1}
  let I₂: Set ℝ:={a|a∈mergedClosureTimes len u∧1≤a-s}
  have he:I₁∪I₂=I := by
    ext a
    unfold I I₁ I₂ futureMergedEnds
    simp only [Set.mem_union,Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_Ioi]
    constructor
    · rintro (h|h)
      · exact ⟨h.1,h.2.1⟩
      · exact ⟨h.1,by linarith [h.2]⟩
    · rintro ⟨h,hs⟩;rcases lt_or_ge (a-s) 1 with h1|h1
      · exact Or.inl ⟨h,hs,h1⟩
      · exact Or.inr ⟨h,h1⟩
  have hd:Disjoint I₁ I₂:=by
    rw [Set.disjoint_left];intro a ha hb;exact (not_lt_of_ge hb.2) ha.2.2
  have hBud:=actual_merged_closure_delay_budget len u hLen s h hh hDelay
  change (∑'a:I,ENNReal.ofReal (literalColumnFactor L (a.val-s)))≤_
  rw [←he]
  let F(a:ℝ):ℝ≥0∞:=ENNReal.ofReal (literalColumnFactor L (a-s))
  change (∑'a:↑(I₁∪I₂),F a)≤_
  rw [tsum_union_of_disjoint (f:=F) hd]
  change (∑'a:I₁,ENNReal.ofReal (literalColumnFactor L (a.val-s)))+
    (∑'a:I₂,ENNReal.ofReal (literalColumnFactor L (a.val-s)))≤_
  have he1(a:I₁):ENNReal.ofReal (literalColumnFactor L (a.val-s))=
      ENNReal.ofReal (2^12:ℝ)*ENNReal.ofReal ((a.val-s)^(-1/2:ℝ)) := by
    unfold literalColumnFactor;rw [if_pos a.property.2.2,ENNReal.ofReal_mul (by norm_num)]
  have he2(a:I₂):ENNReal.ofReal (literalColumnFactor L (a.val-s))=
      ENNReal.ofReal (2^54*L^2:ℝ)*ENNReal.ofReal ((a.val-s)^(-19/16:ℝ)) := by
    unfold literalColumnFactor;rw [if_neg (not_lt_of_ge a.property.2),ENNReal.ofReal_mul (by positivity :0≤2^54*L^2)]
  simp_rw [he1,he2,ENNReal.tsum_mul_left]
  apply (add_le_add (mul_le_mul' le_rfl hBud.1) (mul_le_mul' le_rfl hBud.2)).trans_eq
  rw [←ENNReal.ofReal_mul (by norm_num),←ENNReal.ofReal_mul (by positivity :0≤2^54*L^2),
    ←ENNReal.ofReal_add (by positivity) (by positivity)]

/-- Whole true capped-age test is bounded by one plus the true
early-phase pieces for merged closures after the actual open input. -/
lemma actual_age_future_early_bound {N:ℕ}(len:Fin N→ℝ)(u:Fin N→ℤ→ℝ)
    (hLen:∀k,1≤len k)(hGap:∀k i j,i<j→ ((j-i:ℤ):ℝ)≤u k j-u k i)
    (hFuture:∀a:ℝ,∃b∈listWindowStarts u,a≤b){s t:ℝ}
    (hs:s∈listWindowOpen len u)(hst:s≤t):
    actualClosedAgeWeight len u (9/32) t≤1+
      ∑'a:futureMergedEnds len u s,earlyPhaseTest a.val (nextWindowStart u a.val) t := by
  classical
  by_cases h:∃a:MergedEnd len u,t∈actualClosedStrip len u a
  · obtain ⟨a,ha⟩:=h
    have hsa:s<a.val:=by
      by_contra! hh
      have hStrip:=actual_closed_phase_strip len u a.property (nextWindowStart_isLeast u hGap hFuture a.val)
      exact Set.disjoint_left.mp hStrip ⟨hh,hst.trans ha.2.le⟩ hs
    rw [actualClosedAgeWeight_on_strip len u hLen hGap hFuture (9/32) a ha]
    by_cases h1:t-a.val<1
    · let a':futureMergedEnds len u s:=⟨a.val,a.property,hsa⟩
      have hEarly:t∈Ioo a.val (nextWindowStart u a.val)∩Ioo a.val (a.val+1):=
        ⟨ha,ha.1,by linarith⟩
      rw [min_eq_right h1.le]
      have he:earlyPhaseTest a'.val (nextWindowStart u a'.val) t=
          ENNReal.ofReal ((t-a.val)^(-9/32:ℝ)) := by unfold earlyPhaseTest;rw [indicator_of_mem hEarly]
      rw [show -(9/32:ℝ)=(-9/32:ℝ) by ring,←he]
      calc
        _≤∑'a:futureMergedEnds len u s,earlyPhaseTest a.val (nextWindowStart u a.val) t:=
          ENNReal.le_tsum a'
        _≤_:=le_add_self
    · rw [min_eq_left (le_of_not_gt h1),one_rpow,ENNReal.ofReal_one]
      exact le_self_add
  · push_neg at h
    unfold actualClosedAgeWeight
    have he:(fun a:MergedEnd len u=>(actualClosedStrip len u a).indicator
        (fun z=>ENNReal.ofReal ((min 1 (z-a.val))^(-(9/32:ℝ)))) t)=0 :=
      funext fun a=>indicator_of_notMem (h a) _
    rw [he];change (∑'_a:MergedEnd len u,(0:ℝ≥0∞))≤_;rw [tsum_zero];exact zero_le

theorem actual_normalized_full_column {K N k:ℕ}(hK:16≤K)(hN:0<N)(hk:0<k){ρ:ℝ}
    (hρ:0<ρ)(hSmall:ρ≤(1/2:ℝ)^8)(hSepρ:2*ρ≤(1/2:ℝ)^18)
    (w:ClockListPhase N)(s:ℝ)(x:Spatial 1)(hx:x∈actualRescaledCantor ρ k)
    (hs:s∈normalizedNewestOpen (B:=2*K) hN w):
    let len:=normalizedListLength (2*K) N
    let u:=normalizedListOnset (2*K) N w
    let C:=actualRescaledCantor ρ k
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
  let C:=actualRescaledCantor ρ k
  let Ω:=actualListDomain C len (normalizedListOnset B N) w
  let L:=√(normalizedListScale B N:ℝ)
  let h:=renewalResidualOpen s (w (listNewest hN))
  have hB:1≤B:=by unfold B;omega
  have hC:IsCompact C:=actualRescaledCantor_compact hρ (by norm_num at hSmall;linarith)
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
    actual_normalized_early_phase_column hK hN hk hρ hSmall hSepρ w s x hx hs ⟨a.val,a.property.1⟩ a.property.2
  apply (add_le_add (le_rfl (a:=(1:ℝ≥0∞))) (tsum_le_tsum hA)).trans
  rw [ENNReal.tsum_mul_right]
  apply (add_le_add (le_rfl (a:=(1:ℝ≥0∞))) (mul_le_mul' (actual_future_merged_factor_budget len u hLen s h L hh hL hDelay) le_rfl)).trans
  rw [show (1:ℝ≥0∞)=ENNReal.ofReal (1:ℝ) by norm_num,show (32/5:ℝ≥0∞)=ENNReal.ofReal (32/5:ℝ) by norm_num [ENNReal.ofReal_div_of_pos],
    ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_add (by norm_num) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (actual_column_budget_arithmetic hL hh)

end Caloric.Actual
