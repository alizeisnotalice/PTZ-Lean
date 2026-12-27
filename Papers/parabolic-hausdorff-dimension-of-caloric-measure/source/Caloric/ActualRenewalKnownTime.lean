import Caloric.ActualRenewalPastReconstruct
import Caloric.ActualRenewalStoppedGrid
import Caloric.ActualRenewalExternalEdge

/-! An incoming position sampled by the actual independent uniform
quantile is known in the selected older clock's initial past. Fix
all external paths and the uniform sample. The later list launch,
duration and all contact times excluding that older clock are Borel
functions of the initial past, not independent of it. These are
genuine stopped-cell data. Furthermore such initially known
future times cannot hit an accepted onset with positive probability.
Use grids based at t₀ (strict predecessor), exact countable hazard,
and arbitrarily fine meshes; no extra independence claim. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 700000

theorem renewal_known_time_stop (t₀:ℝ)(T:RenewalPhase→ℝ)
    (hT:Measurable[renewalPastFiltration t₀] T)(h0:∀w,t₀≤T w):
    ∀t,MeasurableSet[renewalPastFiltration t] {w|T w≤t}:=by
  intro t
  by_cases ht:t₀≤t
  · exact measurableSet_le (hT.mono (renewalPastFiltration.mono ht) le_rfl) measurable_const
  · have he:{w:RenewalPhase|T w≤t}=∅:=by
      ext w;simp only [mem_setOf_eq,mem_empty_iff_false,iff_false]
      exact fun h=>ht ((h0 w).trans h)
    rw [he]
    exact @MeasurableSet.empty RenewalPhase (renewalPastFiltration t)

theorem renewal_known_time_localized (t₀:ℝ)(T:RenewalPhase→ℝ)
    (hT:Measurable[renewalPastFiltration t₀] T)(h0:∀w,t₀≤T w)
    {V:Type*}[MeasurableSpace V][Zero V](U:RenewalPhase→V)
    (hU:Measurable[renewalPastFiltration t₀] U):
    ∀t,Measurable[renewalPastFiltration t] ({w|T w≤t}.indicator U):=by
  intro t
  by_cases ht:t₀≤t
  · exact (hU.mono (renewalPastFiltration.mono ht) le_rfl).indicator
      (renewal_known_time_stop t₀ T hT h0 t)
  · have he:{w:RenewalPhase|T w≤t}=∅:=by
      ext w;simp only [mem_setOf_eq,mem_empty_iff_false,iff_false]
      exact fun h=>ht ((h0 w).trans h)
    rw [he,indicator_empty]
    exact measurable_const

/-- Actual elapsed window tests at initially-known random contact
times. On the stopped cell T≤t each such earlier test is computed
using the same past reconstructed at t, even though the contact
time depends on the initial past through a singular location. -/
theorem renewal_known_chain_stopped {N:ℕ}(t₀:ℝ)(T:RenewalPhase→ℝ)
    (hT:Measurable[renewalPastFiltration t₀] T)(h0:∀w,t₀≤T w)
    (S:Fin N→RenewalPhase→ℝ)
    (hS:∀i,Measurable[renewalPastFiltration t₀] (S i))
    (hLe:∀i w,S i w≤T w)(b:Fin N→Prop)
    (F:RenewalPhase→ℝ≥0∞)(hF:Measurable[renewalPastFiltration t₀] F):
    ∀t,Measurable[renewalPastFiltration t] ({w|T w≤t}.indicator
      ({w|∀i,renewalActualOpenAt (S i w) w↔b i}.indicator F)):=by
  classical
  intro t
  by_cases ht:t₀≤t
  · let R:RenewalPhase→RenewalPhase:=fun w=>renewalPastReconstruct t (renewalHistory t w)
    have hHistory:Measurable[renewalPastFiltration t] (renewalHistory t):=
      measurable_iff_comap_le.mpr le_rfl
    have hR:Measurable[renewalPastFiltration t] R:=(renewalPastReconstruct_measurable t).comp hHistory
    let A:Set RenewalPhase:={w|∀i,renewalActualOpenAt (S i w) (R w)↔b i}
    have hA:MeasurableSet[renewalPastFiltration t] A:=by
      have he:A=⋂i:Fin N,{w|renewalActualOpenAt (S i w) (R w)↔b i}:=by ext w;simp [A]
      rw [he]
      apply MeasurableSet.iInter
      intro i
      have hOpen:MeasurableSet[renewalPastFiltration t] {w|renewalActualOpenAt (S i w) (R w)}:=
        (((hS i).mono (renewalPastFiltration.mono ht) le_rfl).prodMk hR)
          renewalActualOpenAt_joint_measurable
      by_cases hi:b i
      · have hEq:{w:RenewalPhase|renewalActualOpenAt (S i w) (R w)↔b i}=
            {w|renewalActualOpenAt (S i w) (R w)}:=by
          ext w
          simp only [mem_setOf_eq,hi,iff_true]
        rw [hEq]
        exact hOpen
      · have hEq:{w:RenewalPhase|renewalActualOpenAt (S i w) (R w)↔b i}=
            {w|renewalActualOpenAt (S i w) (R w)}ᶜ:=by
          ext w
          simp only [mem_setOf_eq,mem_compl_iff,hi,iff_false]
        rw [hEq]
        exact hOpen.compl
    let B:Set RenewalPhase:={w|T w≤t}
    have hB:MeasurableSet[renewalPastFiltration t] B:=renewal_known_time_stop t₀ T hT h0 t
    have he:B.indicator ({w|∀i,renewalActualOpenAt (S i w) w↔b i}.indicator F)=
        B.indicator (A.indicator F):=by
      funext w
      by_cases hw:w∈B
      · rw [indicator_of_mem hw,indicator_of_mem hw]
        have hw':T w≤t:=hw
        have hEq:(∀i,renewalActualOpenAt (S i w) w↔b i)↔w∈A:=by
          unfold A
          change (∀i,renewalActualOpenAt (S i w) w↔b i)↔
            (∀i,renewalActualOpenAt (S i w) (R w)↔b i)
          exact forall_congr' (fun i=>iff_congr
            (renewalPastReconstruct_windows ((hLe i w).trans hw') w).symm Iff.rfl)
        by_cases h:∀i,renewalActualOpenAt (S i w) w↔b i
        · rw [indicator_of_mem h,indicator_of_mem (hEq.mp h)]
        · rw [indicator_of_notMem h,indicator_of_notMem (fun hA'=>h (hEq.mpr hA'))]
      · rw [indicator_of_notMem hw,indicator_of_notMem hw]
    rw [show ({w|T w≤t}:Set RenewalPhase)=B from rfl,he]
    exact ((hF.mono (renewalPastFiltration.mono ht) le_rfl).indicator hA).indicator hB
  · have he:{w:RenewalPhase|T w≤t}=∅:=by
      ext w;simp only [mem_setOf_eq,mem_empty_iff_false,iff_false]
      exact fun h=>ht ((h0 w).trans h)
    rw [he,indicator_empty]
    exact measurable_const

/-- Exact absence of accepted-onset atoms at an initially-known
future time. This is stronger than deterministic atomlessness
and sufficient for a run launch depending on a past-sampled x.
Only initially-known random times are claimed (a general stopping
time CAN equal an accepted onset). -/
theorem renewal_known_time_no_onset (t₀:ℝ)(T:RenewalPhase→ℝ)
    (hT:Measurable[renewalPastFiltration t₀] T)(h0:∀w,t₀≤T w):
    renewalClockMeasure {w|∃j:ℤ,renewalOnset w j=T w}=0:=by
  classical
  let A:Set RenewalPhase:={w|t₀<T w∧∃j:ℤ,renewalOnset w j=T w}
  have hTF:Measurable T:=hT.mono (renewalPastFiltration.le t₀) le_rfl
  have hA:MeasurableSet A:=by
    have he:{w:RenewalPhase|∃j:ℤ,renewalOnset w j=T w}=
        ⋃j:ℤ,{w|renewalOnset w j=T w}:=by ext w;simp
    change MeasurableSet ({w:RenewalPhase|t₀<T w}∩{w:RenewalPhase|∃j:ℤ,renewalOnset w j=T w})
    rw [he]
    exact (measurableSet_lt measurable_const hTF).inter
      (MeasurableSet.iUnion fun j=>measurableSet_eq_fun (((palmOnset_measurable j).comp measurable_fst).sub measurable_snd) hTF)
  have hBound:∀n:ℕ,renewalClockMeasure A≤ENNReal.ofReal (1/((n+1:ℕ):ℝ)):=by
    intro n
    let ε:ℝ:=1/((n+1:ℕ):ℝ)
    have hε:0<ε:=by unfold ε;positivity
    let K:RenewalPhase→ℤ:=fun w=>renewalGridIndex n (T w-t₀)
    let L:ℤ→ℝ:=fun k=>t₀+renewalGridTime n (k-1)
    let F:RenewalPhase→ℝ≥0∞:=fun w=>if 0<K w then 1 else 0
    let D:RenewalPhase→ℝ:=fun w=>if 0<K w then ε else 0
    have hK:Measurable[renewalPastFiltration t₀] K:=
      (renewalGridIndex_measurable n).comp (hT.sub_const t₀)
    have hKF:Measurable K:=hK.mono (renewalPastFiltration.le t₀) le_rfl
    have hD0:∀w,0≤D w:=by intro w;unfold D;split <;> positivity
    have hL:∀k:ℤ,0<k→t₀≤L k:=by
      intro k hk
      unfold L renewalGridTime
      have hK':0≤(k-1:ℤ):=by omega
      have hR:0≤((k-1:ℤ):ℝ):=by exact_mod_cast hK'
      exact le_add_of_nonneg_right (div_nonneg hR (by positivity))
    have hFcell:∀k,Measurable[renewalPastFiltration (L k)] ((K⁻¹' {k}).indicator F):=by
      intro k
      by_cases hk:0<k
      · have he:(K⁻¹' {k}).indicator F=(K⁻¹' {k}).indicator (fun _=>(1:ℝ≥0∞)):=by
          funext w
          by_cases hw:K w=k <;> simp [F,Set.indicator,hw,hk]
        rw [he]
        exact measurable_const.indicator
          ((hK.mono (renewalPastFiltration.mono (hL k hk)) le_rfl) (measurableSet_singleton k))
      · have he:(K⁻¹' {k}).indicator F=0:=by
          funext w
          by_cases hw:K w=k <;> simp [F,Set.indicator,hw,hk]
        rw [he];exact measurable_const
    have hDcell:∀k,Measurable[renewalPastFiltration (L k)] ((K⁻¹' {k}).indicator D):=by
      intro k
      by_cases hk:0<k
      · have he:(K⁻¹' {k}).indicator D=(K⁻¹' {k}).indicator (fun _=>ε):=by
          funext w
          by_cases hw:K w=k <;> simp [D,Set.indicator,hw,hk]
        rw [he]
        exact measurable_const.indicator
          ((hK.mono (renewalPastFiltration.mono (hL k hk)) le_rfl) (measurableSet_singleton k))
      · have he:(K⁻¹' {k}).indicator D=0:=by
          funext w
          by_cases hw:K w=k <;> simp [D,Set.indicator,hw,hk]
        rw [he];exact measurable_const
    have h:=actual_renewal_hazard_countable_stop K hKF L F D hD0 hFcell hDcell
    have hLeft:renewalClockMeasure A≤
        ∫⁻w,{w|renewalNextDelay (L (K w)) w≤D w}.indicator F w ∂renewalClockMeasure:=by
      rw [←one_mul (renewalClockMeasure A),←lintegral_indicator_const hA]
      apply lintegral_mono
      intro w
      by_cases hw:w∈A
      · have hk:= (renewalGrid_cell_iff n (K w) (T w-t₀)).mp rfl
        have hT0:0<T w-t₀:=sub_pos.mpr hw.1
        have hPos:0<K w:=by
          by_contra! hn
          have hR:(K w:ℝ)≤0:=by exact_mod_cast hn
          have hBad:renewalGridTime n (K w)≤0:=div_nonpos_of_nonpos_of_nonneg hR (by positivity)
          linarith [hk.2,hBad]
        have hStart:L (K w)<T w:=by unfold L;linarith [hk.1]
        have he: L (K w)+ε=t₀+renewalGridTime n (K w):=by
          unfold L ε renewalGridTime
          push_cast;ring
        have hEnd:T w≤L (K w)+ε:=by rw [he];linarith [hk.2]
        obtain ⟨j,hj⟩:=hw.2
        have hDly:renewalNextDelay (L (K w)) w≤D w:=by
          simp only [D,if_pos hPos]
          exact (renewal_next_hit_iff _ _ w).mp ⟨j,by rwa [hj],by rwa [hj]⟩
        have hmem:w∈{w|renewalNextDelay (L (K w)) w≤D w}:=hDly
        rw [indicator_of_mem hw,indicator_of_mem hmem]
        change (1:ℝ≥0∞) ≤ (if 0<K w then 1 else 0)
        simp [hPos]
      · rw [indicator_of_notMem hw];exact bot_le
    refine hLeft.trans (h.trans ?_)
    calc
      _≤∫⁻w,ENNReal.ofReal ε ∂renewalClockMeasure:=by
        apply lintegral_mono
        intro w
        by_cases hw:0<K w
        · simp only [F,D,if_pos hw,one_mul]
          unfold renewalHazardWeight
          exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (-ε)])
        · simp only [F,if_neg hw,zero_mul];exact bot_le
      _=ENNReal.ofReal ε:=by simp
  have hSmall:Tendsto (fun n:ℕ=>ENNReal.ofReal (1/((n+1:ℕ):ℝ))) atTop (𝓝 0):=by
    simpa only [Nat.cast_add,Nat.cast_one,ENNReal.ofReal_zero,Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto (0:ℝ)).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  have hAz:renewalClockMeasure A=0:=
    le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hSmall (Eventually.of_forall hBound)) bot_le
  have hSub:{w:RenewalPhase|∃j:ℤ,renewalOnset w j=T w}⊆
      A∪{w|∃j:ℤ,renewalOnset w j=t₀}:=by
    intro w hw
    by_cases h:t₀<T w
    · exact Or.inl ⟨h,hw⟩
    · have he:T w=t₀:=le_antisymm (le_of_not_gt h) (h0 w)
      obtain ⟨j,hj⟩:=hw
      exact Or.inr ⟨j,hj.trans he⟩
  have hU:renewalClockMeasure (A∪{w|∃j:ℤ,renewalOnset w j=t₀})=0:=
    le_antisymm (by
      have h:=measure_union_le (μ:=renewalClockMeasure) A {w|∃j:ℤ,renewalOnset w j=t₀}
      rwa [hAz,renewalOnset_no_atom,zero_add] at h) bot_le
  exact measure_mono_null hSub hU

end Caloric.Actual
