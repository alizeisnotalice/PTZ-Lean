import Caloric.ActualIntervalStop
import Caloric.ActualPointReturn
import Caloric.ActualLaplaceDefect

/-! Draft actual bounded-interval first-exit law and gambler's ruin,
derived from the genuine finite capped moment estimates. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real

theorem actual_interval_exit_finite {a b : ℝ} {z : SpaceTime 1}
    (hz : z∈intervalDomain a b) :
    ∀ᵐ p ∂wienerMeasure 1,exitTime .forward (intervalDomain a b) z p≠⊤ := by
  let P := wienerMeasure 1
  let E := {p|exitTime .forward (intervalDomain a b) z p=⊤}
  have hMass : P.real E=0 := by
    apply le_antisymm _ measureReal_nonneg
    by_contra! h
    let r : ℝ := ((b-a)^2+1)/(8*P.real E)
    have hr : 0<r := by unfold r;positivity
    let t : ℝ≥0 := ⟨r,hr.le⟩
    have hSub : E⊆{p|(t:ℝ≥0∞)≤exitTime .forward (intervalDomain a b) z p} := by
      intro p hp
      change exitTime .forward (intervalDomain a b) z p=⊤ at hp
      simp [hp]
    have hBound := (measureReal_mono hSub).trans (actual_interval_survival hz (show 0<t from hr))
    change P.real E≤(b-a)^2/(8*r) at hBound
    have hh := (le_div_iff₀ (by positivity : 0<8*r)).1 hBound
    unfold r at hh
    field_simp [h.ne'] at hh
    nlinarith
  have h0 : P E=0 := by
    rw [←ENNReal.ofReal_toReal (measure_ne_top P E)]
    change ENNReal.ofReal (P.real E)=0
    rw [hMass,ENNReal.ofReal_zero]
  exact ae_iff.mpr (by simpa [P,E] using h0)

def exactIntervalEnd (a b : ℝ) (z : SpaceTime 1) (p : SpatialPath 1) : ℝ :=
  (physicalPos z.1 (exitTime .forward (intervalDomain a b) z p).toNNReal p) 0

theorem exactIntervalEnd_measurable (a b : ℝ) (z : SpaceTime 1) :
    Measurable (exactIntervalEnd a b z) := by
  have h := (actualState_joint_continuous z.1).measurable.comp
    (measurable_id.prodMk (exitNNReal_measurable (c:=.forward) (intervalDomain_open a b) z))
  exact (PiLp.continuous_apply 2 (fun _ : Fin 1=>ℝ) 0).measurable.comp (measurable_snd.comp h)

theorem actual_interval_end_ae {a b : ℝ} {z : SpaceTime 1} (hz : z∈intervalDomain a b) :
    ∀ᵐ p ∂wienerMeasure 1,exactIntervalEnd a b z p=a∨exactIntervalEnd a b z p=b := by
  filter_upwards [actual_interval_exit_finite hz,wiener_zero_ae (wienerLaw_actual 1)] with p hp hzero
  exact interval_frontier_endpoints a b (exitPoint_mem_frontier (intervalDomain_open a b) hz hzero hp)

/-- Exact mean of the true interval endpoint, by dominated convergence
of the actual stopped position as the cap tends to infinity. -/
theorem actual_interval_end_mean {a b : ℝ} {z : SpaceTime 1} (hz : z∈intervalDomain a b) :
    (∫ p,exactIntervalEnd a b z p ∂wienerMeasure 1)=z.1 0 := by
  let P := wienerMeasure 1
  let Y (j : ℕ) := cappedIntervalPos a b z (j+1:ℝ≥0)
  let X := exactIntervalEnd a b z
  have hT : Tendsto (fun j=>∫ p,Y j p ∂P) atTop (𝓝 (∫ p,X p ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _=>max |a| |b|)
    · exact fun j=>(cappedIntervalPos_measurable a b z _).aestronglyMeasurable
    · exact integrable_const _
    · intro j
      filter_upwards [wiener_zero_ae (wienerLaw_actual 1)] with p hp
      have hh := cappedIntervalPos_range hz (j+1:ℝ≥0) hp
      rw [Real.norm_eq_abs,abs_le]
      exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le a).trans hh.1),
        hh.2.trans ((le_abs_self b).trans (le_max_right _ _))⟩
    · filter_upwards [actual_interval_exit_finite hz] with p hp
      let τ := exitTime .forward (intervalDomain a b) z p
      obtain ⟨k,hk⟩ := exists_nat_gt τ.toReal
      have he : (fun j=>Y j p)=ᶠ[atTop](fun _=>X p) := by
        filter_upwards [eventually_ge_atTop k] with j hj
        have hlt : τ<↑((j:ℝ≥0)+1) := by
          apply (ENNReal.toReal_lt_toReal hp ENNReal.coe_ne_top).mp
          simp only [ENNReal.coe_toReal,NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one]
          have hj' : (k:ℝ)≤j := by exact_mod_cast hj
          linarith
        exact congrArg (fun u : ℝ≥0=>(physicalPos z.1 u p) 0)
          (cappedIntervalTime_on_exit hlt)
      exact (tendsto_congr' he).mpr tendsto_const_nhds
  have hMean : (fun j=>∫ p,Y j p ∂P)=(fun _ : ℕ=>z.1 0) :=
    funext fun j=>actual_interval_stopped_mean hz (by positivity)
  rw [hMean] at hT
  exact tendsto_nhds_unique hT tendsto_const_nhds

/-- Exact probability of exit at the right endpoint; left follows
by complement. This is actual one-dimensional gambler's ruin. -/
theorem actual_interval_right_probability {a b : ℝ} {z : SpaceTime 1}
    (hz : z∈intervalDomain a b) :
    (wienerMeasure 1).real {p|exactIntervalEnd a b z p=b}=(z.1 0-a)/(b-a) := by
  let P := wienerMeasure 1
  let E := {p|exactIntervalEnd a b z p=b}
  have hE : MeasurableSet E := measurableSet_eq_fun (exactIntervalEnd_measurable a b z) measurable_const
  have hAB : a<b := hz.1.trans hz.2
  have he : (exactIntervalEnd a b z)=ᵐ[P]
      (fun p=>a+E.indicator (fun _=>(b-a)) p) := by
    filter_upwards [actual_interval_end_ae hz] with p hp
    rcases hp with hp|hp
    · have hn : p∉E := by change exactIntervalEnd a b z p≠b;rw [hp];exact hAB.ne
      simp [hp,hn]
    · have hh:p∈E := hp
      simp [hh,hp]
  have h := actual_interval_end_mean hz
  change (∫ p,exactIntervalEnd a b z p ∂P)=_ at h
  rw [integral_congr_ae he,integral_add (integrable_const _) ((integrable_const _).indicator hE),
    integral_indicator hE,integral_const,integral_const,probReal_univ,one_smul,smul_eq_mul] at h
  change a+((P.restrict E) univ).toReal*(b-a)=_ at h
  rw [Measure.restrict_apply_univ] at h
  change a+P.real E*(b-a)=_ at h
  change P.real E=_
  apply (eq_div_iff (sub_ne_zero.mpr hAB.ne')).2
  linarith

end Caloric.Actual
