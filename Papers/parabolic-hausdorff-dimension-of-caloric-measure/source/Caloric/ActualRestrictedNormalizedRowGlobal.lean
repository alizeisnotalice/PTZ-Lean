import Caloric.ActualRestrictedNormalizedRowCell
import Caloric.ActualNormalizedRowGlobal

/-! Genuine restricted carrier global row including countable phase decomposition. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BigOperators Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Function Finset

lemma restrictedFullGroupUnitAction_tsum {E:Type*}[Fintype E]{ι:Type*}[Countable ι]
    {Ω:Set (SpaceTime 1)}(hΩ:IsOpen Ω){U:Set (Spatial 1)}(hU:MeasurableSet U)
    (opened:Set ℝ)(κ:E→Kernel ℝ (Spatial 1))[∀e,IsMarkovKernel (κ e)]
    (g:ι→ℝ→ℝ≥0∞)(hg:∀i,Measurable (g i)):
    restrictedFullGroupUnitAction Ω U opened κ (fun t=>∑'i,g i t)=
      ∑'i,restrictedFullGroupUnitAction Ω U opened κ (g i) := by
  classical
  have hP(z:UnitInputState)(p:SpatialPath 1):
      fullGroupHitTest Ω U z.1 z.2 (fun t=>∑'i,g i t) p=
        ∑'i,fullGroupHitTest Ω U z.1 z.2 (g i) p := by
    unfold fullGroupHitTest
    dsimp only
    split_ifs <;> simp
  have hF(i:ι):Measurable (fun v:UnitInputState×SpatialPath 1=>fullGroupHitTest Ω U v.1.1 v.1.2 (g i) v.2):=
    fullGroupHitTest_joint_measurable hΩ hU (hg i)
  have hInner(z:UnitInputState):(∫⁻p,fullGroupHitTest Ω U z.1 z.2 (fun t=>∑'i,g i t) p∂wienerMeasure 1)=
      ∑'i,∫⁻p,fullGroupHitTest Ω U z.1 z.2 (g i) p∂wienerMeasure 1 := by
    simp_rw [hP]
    exact lintegral_tsum (fun i=>((hF i).comp (measurable_const.prodMk measurable_id)).aemeasurable)
  have hM(i:ι):Measurable (fun z:UnitInputState=>∫⁻p,fullGroupHitTest Ω U z.1 z.2 (g i) p∂wienerMeasure 1):=
    (hF i).lintegral_prod_right'
  have hOuter(e:E):(∫⁻z,∫⁻p,fullGroupHitTest Ω U z.1 z.2 (fun t=>∑'i,g i t) p∂wienerMeasure 1∂fullUnitInput opened (κ e))=
      ∑'i,∫⁻z,∫⁻p,fullGroupHitTest Ω U z.1 z.2 (g i) p∂wienerMeasure 1∂fullUnitInput opened (κ e) := by
    simp_rw [hInner]
    exact lintegral_tsum (fun i=>(hM i).aemeasurable)
  unfold restrictedFullGroupUnitAction
  simp_rw [hOuter]
  exact (Summable.tsum_finsetSum (fun _ _=>CompleteLattice.summable)).symm

theorem actual_restricted_normalized_unit_row_global {K N k:ℕ}{E:Type*}[Fintype E][Nonempty E]{ρ:ℝ}(G:ActualRestrictedGroups k ρ E)
    (hK:16≤K)(hN:0<N)(hk:0<k)
    (hρ:0<ρ)(hSmall:ρ≤(1/2:ℝ)^8)(hSepρ:2*ρ≤(1/2:ℝ)^18)
    (w:ClockListPhase N)(κ:E→Kernel ℝ (Spatial 1))[∀e,IsMarkovKernel (κ e)]
    (hSupp:∀e s,∀ᵐx∂κ e s,x∈G.group e)
    (e:E){g:ℝ→ℝ≥0∞}(hg:Measurable g):
    let len:=normalizedListLength (2*K) N
    let u:=normalizedListOnset (2*K) N w
    let C:=G.carrier
    let Ω:=actualListDomain C len (normalizedListOnset (2*K) N) w
    let L:=√(normalizedListScale (2*K) N:ℝ)
    let opened:=normalizedNewestOpen (B:=2*K) hN w
    restrictedFullGroupUnitAction Ω (G.group e) opened κ g≤
      ∫⁻t,ENNReal.ofReal (2^60*L^2)*actualClosedAgeWeight len u (9/16) t*g t := by
  classical
  dsimp
  let B:=2*K
  let len:=normalizedListLength B N
  let u:=normalizedListOnset B N w
  let C:=G.carrier
  let U:=G.group e
  let Ω:=actualListDomain C len (normalizedListOnset B N) w
  let L:=√(normalizedListScale B N:ℝ)
  let opened:=normalizedNewestOpen (B:=B) hN w
  let A:=actualClosedAgeWeight len u (9/16)
  let ι:=MergedEnd len u×ℕ
  letI:Countable (MergedEnd len u):=(mergedClosureTimes_countable len u).to_subtype
  letI:Countable ι:=inferInstance
  let D:ι→Set ℝ:=actualClosedCell len u
  let f(i:ι):ℝ→ℝ≥0∞:=(D i).indicator g
  have hf(i:ι):Measurable (f i):=hg.indicator (actualClosedCell_measurable len u i)
  have hB:1≤B:=by unfold B;omega
  have hρ1:ρ<1:=by norm_num at hSmall;linarith
  have hC:IsCompact C:=G.carrier_compact
  have hU:IsCompact U:=G.compact e
  have hΩ:IsOpen Ω:=actualListDomain_open hC.isClosed len (normalizedListOnset B N) w
  have hOpen:MeasurableSet opened:=normalizedNewestOpen_measurable hN w
  have hLen(j:Fin N):1≤len j:=normalizedListLength_ge_one hB j
  have hGap(j:Fin N)(m n:ℤ)(hmn:m<n):((n-m:ℤ):ℝ)≤u j n-u j m:=
    normalizedListOnset_integer_gap hB w j hmn
  have hFuture:=normalizedList_future_starts hB hN w
  have hPast:=normalizedList_past_ends hB hN w
  have hDis:Pairwise (Disjoint on D):=actual_closed_cell_disjoint len u hLen hGap hFuture
  have hCover:=actual_closed_cell_cover len u hLen hGap hPast hFuture
  let Switch:=listWindowStarts u∪listWindowEnds len u
  have hSwitch:Switch.Countable:=(listWindowStarts_countable u).union (listWindowEnds_countable len u)
  have hTarget:∀z:SpaceTime 1,z∉Ω→z.1∈C:=by
    intro z hz
    change ¬(z.1∉C∨timeValue z.2∈listWindowOpen len u) at hz
    exact not_not.mp (not_or.mp hz).1
  have hStart(s:ℝ)(hs:s∈opened)(x:Spatial 1):(x,timeMake s)∈Ω:=
    Or.inr (normalizedNewestOpen_subset hN w hs)
  have hSum_le(t:ℝ):(∑'i:ι,f i t)≤g t := by
    classical
    by_cases h:∃i:ι,t∈D i
    · obtain ⟨i,hi⟩:=h
      rw [tsum_eq_single i]
      · exact (indicator_of_mem hi g).le
      · intro j hj
        exact indicator_of_notMem (fun h=>Set.disjoint_left.mp (hDis hj) h hi) _
    · push_neg at h
      have he:(fun i:ι=>f i t)=0:=funext fun i=>indicator_of_notMem (h i) _
      rw [he]
      change (∑'_i:ι,(0:ℝ≥0∞))≤g t
      rw [tsum_zero]
      exact zero_le
  have hSum_eq{t:ℝ}(ht:t∈⋃i:ι,D i):(∑'i:ι,f i t)=g t := by
    classical
    obtain ⟨i,hi⟩:=mem_iUnion.mp ht
    rw [tsum_eq_single i]
    · exact indicator_of_mem hi _
    · intro j hj;exact indicator_of_notMem (fun h=>Set.disjoint_left.mp (hDis hj) h hi) _
  have hAction:restrictedFullGroupUnitAction Ω U opened κ g=
      restrictedFullGroupUnitAction Ω U opened κ (fun t=>∑'i:ι,f i t) := by
    unfold restrictedFullGroupUnitAction
    apply sum_congr rfl
    intro l hl
    apply lintegral_congr_ae
    filter_upwards [fullUnitInput_open_AE opened hOpen (κ l)] with z hz
    apply lintegral_congr_ae
    filter_upwards [actual_contact_time_countable_null hC.isClosed.measurableSet
      (G.carrier_null hk hρ hSmall) hΩ hTarget z.1 z.2 (hStart _ hz _) hSwitch] with p hp
    let τ:=exitTime .forward Ω (z.2,timeMake z.1) p
    unfold fullGroupHitTest
    change (if τ≠⊤∧(exitPoint .forward Ω (z.2,timeMake z.1) p).1∈U then g (z.1+τ.toReal) else 0)=
      (if τ≠⊤∧(exitPoint .forward Ω (z.2,timeMake z.1) p).1∈U then ∑'i:ι,f i (z.1+τ.toReal) else 0)
    split_ifs with h
    · have hHit:exitPoint .forward Ω (z.2,timeMake z.1) p∉Ω:=(exitTime_isLeast hΩ h.1).1
      have hClosed:z.1+τ.toReal∉listWindowOpen len u:=by
        intro hh
        apply hHit
        right
        change timeValue (trajectory .forward (z.2,timeMake z.1) p τ.toNNReal).2∈listWindowOpen len u
        simpa [trajectory,clockTime,ENNReal.coe_toNNReal_eq_toReal] using hh
      have hfin:τ≠⊤:=h.1
      have hTime:z.1+τ.toReal∉listWindowOpen len u∪listWindowStarts u∪listWindowEnds len u := by
        rintro (hh|hh)
        · rcases hh with ho|hs
          · exact hClosed ho
          · exact hp hfin (Or.inl hs)
        · exact hp hfin (Or.inr hh)
      exact (hSum_eq (hCover hTime)).symm
    · rfl
  rw [hAction,restrictedFullGroupUnitAction_tsum hΩ hU.isClosed.measurableSet opened κ f hf]
  apply (tsum_le_tsum (fun i=>actual_restricted_normalized_unit_row_cell G hK hN hk hρ hSmall hSepρ w κ hSupp e hg i)).trans
  have hAge:Measurable A:=actualClosedAgeWeight_measurable len u (9/16)
  change (∑'i:ι,∫⁻t,ENNReal.ofReal (2^60*L^2)*A t*f i t)≤
    ∫⁻t,ENNReal.ofReal (2^60*L^2)*A t*g t
  have hQ(i:ι):Measurable (fun t=>ENNReal.ofReal (2^60*L^2)*A t*f i t):=
    (measurable_const.mul hAge).mul (hf i)
  rw [←lintegral_tsum (fun i=>(hQ i).aemeasurable)]
  apply lintegral_mono
  intro t
  change (∑'i:ι,ENNReal.ofReal (2^60*L^2)*A t*f i t)≤ENNReal.ofReal (2^60*L^2)*A t*g t
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul' le_rfl (hSum_le t)

end Caloric.Actual
