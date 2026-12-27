import Caloric.ActualRegularExitTime

/-! True exit-point concentration for the actual stochastic
caloric measure. A local ball first-exit controls the continuous
Brownian path and its deterministic clock simultaneously. Thus
no auxiliary maximal inequality or boundary regularity premise
other than the already proved immediate-return probability. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real Metric
set_option maxHeartbeats 1500000

theorem trajectory_start_dist {n:ℕ}(c:Clock)(z w:SpaceTime n)(p:SpatialPath n)(t:ℝ≥0):
    dist (trajectory c z p t) (trajectory c w p t)=dist z w:=by
  rw [parabolic_dist,parabolic_dist]
  have hX:(trajectory c z p t).1-(trajectory c w p t).1=z.1-w.1:=by
    unfold trajectory
    simp only [Prod.fst]
    abel
  rw [hX]
  have hT:timeValue (trajectory c z p t).2-timeValue (trajectory c w p t).2=
      timeValue z.2-timeValue w.2:=by
    cases c <;> unfold trajectory clockTime <;> simp <;> ring
  rw [hT]

theorem actual_ball_no_exit_high {n:ℕ}(c:Clock)(z:SpaceTime n){r:ℝ}(hr:0<r)
    {a:ℝ≥0∞}(ha:a<1):
    ∃δ:ℝ≥0,0<δ∧a<wienerMeasure n
      {p|(δ:ℝ≥0∞)<exitTime c (ball z r) z p}:=by
  let P:=wienerMeasure n
  let E(j:ℕ):Set (SpatialPath n):={p|(actualHorizon j:ℝ≥0∞)<exitTime c (ball z r) z p}
  have hM:Monotone E:=by
    intro i j hij p hp
    exact (ENNReal.coe_le_coe.mpr (actualHorizon_antitone hij)).trans_lt hp
  have hEq:P (⋃j,E j)=1:=by
    have hAE:∀ᵐ p∂P,p∈⋃j,E j:=by
      filter_upwards [wiener_zero_ae (wienerLaw_actual n)] with p hp
      have hpos:=exitTime_pos_of_start_inside (c:=c) (z:=z) isOpen_ball (mem_ball_self hr) hp
      by_cases hf:exitTime c (ball z r) z p=⊤
      · exact mem_iUnion.2 ⟨0,by change (actualHorizon 0:ℝ≥0∞)<exitTime c (ball z r) z p;rw [hf];exact ENNReal.coe_lt_top⟩
      · let u:ℝ≥0:=(exitTime c (ball z r) z p).toNNReal
        have hu:0<u:=ENNReal.toNNReal_pos hpos.ne' hf
        obtain ⟨j,hj⟩:=actualHorizon_small (half_pos hu)
        refine mem_iUnion.2 ⟨j,?_⟩
        change (actualHorizon j:ℝ≥0∞)<exitTime c (ball z r) z p
        rw [←ENNReal.coe_toNNReal hf]
        exact ENNReal.coe_lt_coe.mpr (hj.trans_lt (half_lt_self hu))
    exact (measure_congr (ae_eq_univ.2 hAE)).trans measure_univ
  rw [hM.measure_iUnion] at hEq
  obtain ⟨j,hj⟩:=lt_iSup_iff.mp (ha.trans_eq hEq.symm)
  exact ⟨actualHorizon j,actualHorizon_pos j,hj⟩

/-- A single actual path which stays within the auxiliary ball
through δ and exits the requested domain by δ must hit the target
ball about the boundary point. This controls the actual finite law. -/
theorem actual_regular_exit_ball_liminf {n:ℕ}{c:Clock}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    (hC:Ωᶜ.Nonempty)(z:SpaceTime n)
    (hReg:wienerMeasure n (actualImmediateReturn c Ω z)=1)
    (zj:ℕ→SpaceTime n)(hz:Tendsto zj atTop (𝓝 z)){r:ℝ}(hr:0<r):
    liminf (fun j=>caloricMeasure (wienerMeasure n) c Ω (zj j) (ball z r)) atTop=1:=by
  let P:=wienerMeasure n
  let μ(j:ℕ):Measure (SpaceTime n):=caloricMeasure P c Ω (zj j)
  have hμ(j:ℕ):μ j (ball z r)≤1:=by
    unfold μ
    rw [caloricMeasure_apply P hΩ _ measurableSet_ball]
    exact (measure_mono (subset_univ _)).trans_eq measure_univ
  apply le_antisymm
  · exact (liminf_le_liminf (Eventually.of_forall hμ)).trans_eq (liminf_const 1)
  · apply le_of_forall_lt
    intro a0 ha0
    obtain ⟨a,haA,ha⟩:=exists_between ha0
    let b:ℝ:=(a.toReal+1)/2
    have haT:a≠⊤:=ne_top_of_lt ha
    have haR:a.toReal<1:=by
      simpa using ENNReal.toReal_strict_mono ENNReal.one_ne_top ha
    have hb:ENNReal.ofReal b<1:=by
      rw [←ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.2 (by unfold b;linarith)
    obtain ⟨δ,hδ,hStay⟩:=actual_ball_no_exit_high c z (half_pos hr) hb
    let A:Set (SpatialPath n):={p|(δ:ℝ≥0∞)<exitTime c (ball z (r/2)) z p}
    let B(j:ℕ):Set (SpatialPath n):={p|exitTime c Ω (zj j) p≤(δ:ℝ≥0∞)}
    have hA:MeasurableSet A:=measurableSet_lt measurable_const (exitTime_measurable isOpen_ball z)
    have hB(j:ℕ):MeasurableSet (B j):=measurableSet_le (exitTime_measurable hΩ _) measurable_const
    have hLim:=actual_regular_exit_liminf hΩ hC z hReg zj hz hδ
    have hEventually:∀ᶠ j in atTop,ENNReal.ofReal b<P (B j):=by
      apply eventually_lt_of_lt_liminf _ isBounded_ge_of_bot
      change ENNReal.ofReal b<liminf (fun j=>wienerMeasure n {p|exitTime c Ω (zj j) p≤(δ:ℝ≥0∞)}) atTop
      rwa [hLim]
    have hDist:∀ᶠj in atTop,dist (zj j) z<r/2:=
      hz.eventually (Metric.ball_mem_nhds _ (half_pos hr))
    have hLow:∀ᶠj in atTop,a≤μ j (ball z r):=by
      filter_upwards [hEventually,hDist] with j hj hjDist
      have hSub:A∩B j⊆exitPoint c Ω (zj j) ⁻¹' ball z r∩finiteExitSet c Ω (zj j):=by
        rintro p ⟨hpA,hpB⟩
        have hτ:exitTime c Ω (zj j) p≠⊤:=ne_top_of_le_ne_top ENNReal.coe_ne_top hpB
        let τ:ℝ≥0:=(exitTime c Ω (zj j) p).toNNReal
        have hτle:(τ:ℝ≥0∞)≤(δ:ℝ≥0∞):=by rw [ENNReal.coe_toNNReal hτ];exact hpB
        have hStayBall:trajectory c z p τ∈ball z (r/2):=trajectory_before_exit_mem isOpen_ball (hτle.trans_lt hpA)
        refine ⟨?_,hτ⟩
        change dist (trajectory c (zj j) p τ) z<r
        have hTri:=dist_triangle (trajectory c (zj j) p τ) (trajectory c z p τ) z
        rw [trajectory_start_dist] at hTri
        exact hTri.trans_lt (by change dist (trajectory c z p τ) z<r/2 at hStayBall;linarith)
      have hMeasure:P (A∩B j)≤μ j (ball z r):=by
        unfold μ
        rw [caloricMeasure_apply P hΩ _ measurableSet_ball]
        exact measure_mono hSub
      have hStayR:b<(P A).toReal:=by
        have h:=ENNReal.toReal_strict_mono (measure_ne_top _ _) hStay
        simpa [ENNReal.toReal_ofReal (show 0≤b by unfold b;positivity)] using h
      have hBR:b<(P (B j)).toReal:=by
        have h:=ENNReal.toReal_strict_mono (measure_ne_top _ _) hj
        simpa [ENNReal.toReal_ofReal (show 0≤b by unfold b;positivity)] using h
      have hSplit:(P (A∩B j)).toReal+(P (A\B j)).toReal=(P A).toReal:=by
        rw [←ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),measure_inter_add_sdiff _ (hB j)]
      have hDiff:(P (A\B j)).toReal≤1-(P (B j)).toReal:=by
        have hD:P (A\B j)≤P (B j)ᶜ:=measure_mono (sdiff_subset_compl A (B j))
        apply (ENNReal.toReal_mono (measure_ne_top _ _) hD).trans
        rw [measure_compl (hB j) (measure_ne_top _ _),measure_univ,ENNReal.toReal_sub_of_le
          ((measure_mono (subset_univ _)).trans_eq measure_univ) ENNReal.one_ne_top,ENNReal.toReal_one]
      have hInter:a.toReal≤(P (A∩B j)).toReal:=by unfold b at *;linarith
      have hM:μ j (ball z r)≠⊤:=ne_top_of_le_ne_top ENNReal.one_ne_top (hμ j)
      rw [←ENNReal.ofReal_toReal haT,←ENNReal.ofReal_toReal hM]
      exact ENNReal.ofReal_le_ofReal (hInter.trans (ENNReal.toReal_mono hM hMeasure))
    exact haA.trans_le (le_liminf_of_le isCobounded_ge_of_top hLow)

theorem actual_regular_exit_ball_tendsto {n:ℕ}{c:Clock}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    (hC:Ωᶜ.Nonempty)(z:SpaceTime n)
    (hReg:wienerMeasure n (actualImmediateReturn c Ω z)=1)
    (zj:ℕ→SpaceTime n)(hz:Tendsto zj atTop (𝓝 z)){r:ℝ}(hr:0<r):
    Tendsto (fun j=>caloricMeasure (wienerMeasure n) c Ω (zj j) (ball z r)) atTop (𝓝 1):=by
  apply tendsto_of_le_liminf_of_limsup_le (h:=isBounded_le_of_top) (h':=isBounded_ge_of_bot)
  · exact (actual_regular_exit_ball_liminf hΩ hC z hReg zj hz hr).ge
  · have h(j:ℕ):caloricMeasure (wienerMeasure n) c Ω (zj j) (ball z r)≤1:=by
      rw [caloricMeasure_apply _ hΩ _ measurableSet_ball]
      exact (measure_mono (subset_univ _)).trans_eq measure_univ
    exact (limsup_le_limsup (Eventually.of_forall h)).trans_eq (limsup_const 1)

end Caloric.Actual
