import R256.ActualGoodLambdaMoment

/-! Measurability of actual path variation with random endpoints and the
true stopping-time conditional-window good-lambda transfer. No stochastic
calculus is assumed proved: the conditional bound on the actual
post-crossing window is the remaining local-probability input. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

variable {H : Type*} [NormedAddCommGroup H]

theorem rationalIntervalLux_le_interval (Φ : ℝ→ℝ) (m : ℝ→H) (a b : ℝ) :
    rationalIntervalLux Φ m a b ≤ intervalLux Φ m a b := by
  unfold rationalIntervalLux intervalLux
  refine iSup_le (fun n=>iSup_le (fun q=>?_))
  split_ifs with hq
  · let π := fun i : Fin (n+1)=>(q i:ℝ)
    have hπ : StrictMono π := by
      intro i j hij
      change (q i:ℝ)<(q j:ℝ)
      exact_mod_cast hq.1 hij
    exact le_iSup_of_le n (le_iSup_of_le π (by rw [if_pos ⟨hπ,hq.2⟩]))
  · exact bot_le

section Measurable
variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem measurable_rationalIntervalLux_random (m : ℝ→Ω→H)
    (a b : Ω→ℝ) (ha : Measurable a) (hb : Measurable b)
    (hm : ∀ r : ℚ,Measurable (m r)) :
    Measurable (fun ω=>rationalIntervalLux orliczPsi (fun t=>m t ω) (a ω) (b ω)) := by
  unfold rationalIntervalLux
  apply Measurable.iSup
  intro n
  apply Measurable.iSup
  intro q
  by_cases hq : StrictMono q
  · have hset : MeasurableSet {ω | StrictMono q ∧ ∀ i,(q i:ℝ)∈Icc (a ω) (b ω)} := by
      simp only [hq,true_and]
      have he : {ω | ∀ i : Fin (n+1),(q i:ℝ)∈Icc (a ω) (b ω)}=
          ⋂ i : Fin (n+1),({ω | a ω≤(q i:ℝ)}∩{ω | (q i:ℝ)≤b ω}) := by
        ext ω
        simp
      rw [he]
      exact MeasurableSet.iInter (fun i=>(measurableSet_le ha measurable_const).inter
        (measurableSet_le measurable_const hb))
    exact Measurable.ite hset (measurable_continuousLuxPartition_psi (fun i=>(q i:ℝ)) m (fun i=>hm (q i))) measurable_const
  · have he : (fun ω=>if StrictMono q ∧ ∀ i,(q i:ℝ)∈Icc (a ω) (b ω)
        then continuousLuxPartition orliczPsi (fun t=>m t ω) (fun i=>(q i:ℝ)) else 0)=
        (fun _ : Ω=>(0:ℝ≥0∞)) := by funext ω; rw [if_neg (fun H=>hq H.1)]
    rw [he]
    exact measurable_const

theorem measurable_intervalLux_random (m : ℝ→Ω→H)
    (a b : Ω→ℝ) (ha : Measurable a) (hb : Measurable b)
    (hm : ∀ r : ℚ,Measurable (m r))
    (hC : ∀ ω,ContinuousOn (fun t=>m t ω) (Icc (a ω) (b ω))) :
    Measurable (fun ω=>intervalLux orliczPsi (fun t=>m t ω) (a ω) (b ω)) := by
  have he (ω : Ω) : intervalLux orliczPsi (fun t=>m t ω) (a ω) (b ω)=
      rationalIntervalLux orliczPsi (fun t=>m t ω) (a ω) (b ω) := by
    by_cases h : a ω<b ω
    · exact intervalLux_eq_rational _ h (hC ω)
    · have hzero := intervalLux_eq_zero_of_le (fun t=>m t ω) (le_of_not_gt h)
      have hle := rationalIntervalLux_le_interval orliczPsi (fun t=>m t ω) (a ω) (b ω)
      rw [hzero] at hle ⊢
      exact le_antisymm bot_le hle
  simp_rw [he]
  exact measurable_rationalIntervalLux_random m a b ha hb hm
end Measurable

section StochasticReceiver
variable {Ω : Type*} {mspace : MeasurableSpace Ω}
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

/-- Actual random half-interval at each sample, clipped only to the
deterministic unit window. No substitution by fixed times. -/
def luxWindowTail (m : ℝ→Ω→H) (σ : Ω→ℝ) (d lam : ℝ) : Set Ω :=
  {ω | lam < (intervalLux orliczPsi (fun t=>m t ω) (min 1 (σ ω)) (min 1 (σ ω+d))).toReal}

theorem measurable_luxWindowTail (m : ℝ→Ω→H) (σ : Ω→ℝ)
    (hσ : Measurable σ) (hs : ∀ ω,0≤σ ω)
    (hm : ∀ r : ℚ,Measurable (m r))
    (hC : ∀ ω,ContinuousOn (fun t=>m t ω) (Icc 0 1))
    {d lam : ℝ} (hd : 0≤d) : MeasurableSet (luxWindowTail m σ d lam) := by
  apply measurableSet_lt measurable_const
  apply ENNReal.measurable_toReal.comp
  apply measurable_intervalLux_random m _ _ (measurable_const.min hσ)
    (measurable_const.min (hσ.add measurable_const)) hm
  intro ω
  apply (hC ω).mono
  intro x hx
  exact ⟨(le_min (by norm_num) (hs ω)).trans hx.1,
    hx.2.trans (min_le_left _ _)⟩

theorem measurable_stopped_accumulatedLux (f : Filtration ℝ mspace) (m : ℝ→Ω→H)
    (hM : ∀ t,Measurable[f t] (m t)) (hC : ∀ ω,ContinuousOn (fun t=>m t ω) (Icc 0 1))
    (τ : Ω→ℝ) (hτ : IsStoppingTime f τ) (hτI : ∀ ω,τ ω∈Icc (0:ℝ) 1) :
    Measurable (fun ω=>accumulatedLux (fun t=>m t ω) (τ ω)) := by
  have ht : Measurable τ := (hτ.measurable_of_le (fun ω=>(hτI ω).2)).mono (f.le 1) le_rfl
  apply ENNReal.measurable_toReal.comp
  apply measurable_intervalLux_random m (fun _=>0) τ measurable_const ht
    (fun r=>(hM r).mono (f.le _) le_rfl)
  intro ω
  exact (hC ω).mono (fun x hx=>⟨hx.1,hx.2.trans (hτI ω).2⟩)

/-- Actual stopped good-lambda distribution inequality from the
conditional probability bound on the genuine random post-crossing
local window (duration δ²λ²). The conditioning is the exact stopped
sigma-algebra. -/
theorem actual_stoppedLux_goodLambda (μ : Measure Ω) (f : Filtration ℝ mspace)
    (m : ℝ→Ω→H) (hM : ∀ t,Measurable[f t] (m t))
    (hC : ∀ ω,ContinuousOn (fun t=>m t ω) (Icc 0 1))
    (hfin : ∀ ω,(∫⁻ x in Icc (0:ℝ) 1,allocationPhi orliczPsi (fun t=>m t ω) x)≠⊤)
    (τ : Ω→ℝ) (hτ : IsStoppingTime f τ) (hτI : ∀ ω,τ ω∈Icc (0:ℝ) 1)
    {δ lam A : ℝ} (hδ : 0<δ) (hlam : 0<lam)
    (hwindow :
      let σ := fun ω=>firstCrossing (accumulatedLux (fun t=>m t ω)) lam
      let hσ := actual_lux_firstCrossing_isStoppingTime f m hM hC hfin lam
      ∀ D : Set Ω,MeasurableSet[hσ.measurableSpace] D →
        μ (D∩luxWindowTail m σ (δ^2*lam^2) lam)≤ENNReal.ofReal A*μ D) :
    μ {ω | 2*lam<accumulatedLux (fun t=>m t ω) (τ ω)}≤
      μ {ω | δ*lam<Real.sqrt (τ ω)}+ENNReal.ofReal A*μ {ω | lam≤accumulatedLux (fun t=>m t ω) (τ ω)} := by
  let σ := fun ω=>firstCrossing (accumulatedLux (fun t=>m t ω)) lam
  let hσ := actual_lux_firstCrossing_isStoppingTime f m hM hC hfin lam
  let D := {ω | σ ω≤τ ω}
  let W := luxWindowTail m σ (δ^2*lam^2) lam
  let E := {ω | 2*lam<accumulatedLux (fun t=>m t ω) (τ ω)}
  let B := {ω | δ*lam<Real.sqrt (τ ω)}
  have hD : MeasurableSet[hσ.measurableSpace] D := IsStoppingTime.measurableSet_le_stopping_time hσ hτ
  have hDeq : D={ω | lam≤accumulatedLux (fun t=>m t ω) (τ ω)} := by
    ext ω
    obtain ⟨hf,huc⟩ := actual_accumulated_intervalLux_continuous _ (hC ω) (hfin ω)
    exact firstCrossing_le_iff huc.continuousOn (accumulatedLux_mono _ hf) lam (hτI ω)
  have hsub : E⊆B∪(D∩W) := by
    intro ω hω
    by_cases hBad : ω∈B
    · exact Or.inl hBad
    · obtain ⟨hsτ,hsI,hlevel,htail⟩ := actual_lux_crossing_tail _ (hC ω) (hfin ω) hlam (hτI ω) hω
      have hτdur : τ ω≤δ^2*lam^2 := by
        have hh : Real.sqrt (τ ω)≤δ*lam := le_of_not_gt hBad
        have HH := pow_le_pow_left₀ (Real.sqrt_nonneg (τ ω)) hh 2
        rw [Real.sq_sqrt (hτI ω).1,mul_pow] at HH
        exact HH
      have htime : τ ω≤σ ω+δ^2*lam^2 := le_trans hτdur (le_add_of_nonneg_left hsI.1)
      have htailfin : intervalLux orliczPsi (fun t=>m t ω) (σ ω) (min 1 (σ ω+δ^2*lam^2))≠⊤ := by
        obtain ⟨hf,huc⟩ := actual_accumulated_intervalLux_continuous _ (hC ω) (hfin ω)
        exact ne_top_of_le_ne_top (hf 1 (by norm_num)) (intervalLux_mono _ _ (fun x hx=>⟨hsI.1.trans hx.1,hx.2.trans (min_le_left _ _)⟩))
      have hmono := intervalLux_mono orliczPsi (fun t=>m t ω)
        (show Icc (σ ω) (τ ω)⊆Icc (σ ω) (min 1 (σ ω+δ^2*lam^2)) from fun x hx=>
          ⟨hx.1,hx.2.trans (le_min (hτI ω).2 htime)⟩)
      have hw : ω∈W := by
        change lam<(intervalLux orliczPsi (fun t=>m t ω) (min 1 (σ ω)) (min 1 (σ ω+δ^2*lam^2))).toReal
        rw [min_eq_right hsI.2]
        exact htail.trans_le (ENNReal.toReal_mono htailfin hmono)
      exact Or.inr ⟨hsτ,hw⟩
  change μ E≤μ B+ENNReal.ofReal A*μ {ω | lam≤accumulatedLux (fun t=>m t ω) (τ ω)}
  rw [←hDeq]
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add_left (hwindow D hD) _))

/-- Actual stopped critical variation moment estimate conditional only on
the local post-crossing window probability bound and finite truncated
moment. This supplies the good-lambda integration step on the true
filtration and true random endpoints, not on an abstract variation model. -/
theorem actual_stoppedLux_moment_from_conditional_windows (μ : Measure Ω)
    (f : Filtration ℝ mspace) (m : ℝ→Ω→H) (hM : ∀ t,Measurable[f t] (m t))
    (hC : ∀ ω,ContinuousOn (fun t=>m t ω) (Icc 0 1))
    (hfin : ∀ ω,(∫⁻ x in Icc (0:ℝ) 1,allocationPhi orliczPsi (fun t=>m t ω) x)≠⊤)
    (τ : Ω→ℝ) (hτ : IsStoppingTime f τ) (hτI : ∀ ω,τ ω∈Icc (0:ℝ) 1)
    {p δ A : ℝ} (hp : 0<p) (hδ : 0<δ) (hA : 0≤A) (hA' : A<((2:ℝ)^p)⁻¹)
    (hmoment : (∫⁻ ω,ENNReal.ofReal ((accumulatedLux (fun t=>m t ω) (τ ω))^p) ∂μ)≠⊤)
    (hwindow : ∀ lam>0,
      let σ := fun ω=>firstCrossing (accumulatedLux (fun t=>m t ω)) lam
      let hσ := actual_lux_firstCrossing_isStoppingTime f m hM hC hfin lam
      ∀ D : Set Ω,MeasurableSet[hσ.measurableSpace] D →
        μ (D∩luxWindowTail m σ (δ^2*lam^2) lam)≤ENNReal.ofReal A*μ D) :
    ∫⁻ ω,ENNReal.ofReal ((accumulatedLux (fun t=>m t ω) (τ ω))^p) ∂μ ≤
      ENNReal.ofReal (((δ^p)⁻¹)/(((2:ℝ)^p)⁻¹-A))*∫⁻ ω,ENNReal.ofReal ((Real.sqrt (τ ω))^p) ∂μ := by
  let U := fun ω=>accumulatedLux (fun t=>m t ω) (τ ω)
  let V := fun ω=>Real.sqrt (τ ω)
  have hUm : Measurable U := measurable_stopped_accumulatedLux f m hM hC τ hτ hτI
  have ht : Measurable τ := (hτ.measurable_of_le (fun ω=>(hτI ω).2)).mono (f.le 1) le_rfl
  have hVm : Measurable V := Real.continuous_sqrt.measurable.comp ht
  exact actual_goodLambda_moment μ U V (fun ω=>ENNReal.toReal_nonneg) (fun ω=>Real.sqrt_nonneg _)
    hUm hVm hp hδ hA hA' hmoment
    (fun lam hlam=>actual_stoppedLux_goodLambda μ f m hM hC hfin τ hτ hτI hδ hlam (hwindow lam hlam))

end StochasticReceiver
end
end R256.Actual
