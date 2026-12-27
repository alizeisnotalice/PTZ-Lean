import Caloric.ActualHeatPolarBall
import Caloric.ActualSourceGauge

/-! Stochastic heat-polar consequence: actual exit law from
every interior pole annihilates H^n-null sets, by genuine
positive-time Gaussian upper bounds. Each closed set of
Hausdorff dimension<n is therefore never hit at positive time
from an exterior point. This directly proves the stochastic
scope used in the paper's TW invocation, rather than assuming
a capacity theorem. Source-only until kernel replay. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real Metric
set_option maxHeartbeats 1800000

theorem sourceGauge_zero_log_eq_hausdorff {X:Type*}[MetricSpace X][MeasurableSpace X][BorelSpace X]
    {n:ℕ}(hn:0<n):
    (sourceGaugeHausdorff (n:ℝ) 0:Measure X)=μH[(n:ℝ)]:=by
  unfold sourceGaugeHausdorff actualGaugeHausdorff MeasureTheory.Measure.hausdorffMeasure
  congr 1
  funext d
  by_cases h0:d=0
  · simp [h0,sourceGaugeCost,ENNReal.zero_rpow_of_pos (show 0<(n:ℝ) by exact_mod_cast hn)]
  by_cases hT:d=⊤
  · simp [hT,sourceGaugeCost,ENNReal.top_rpow_of_pos (show 0<(n:ℝ) by exact_mod_cast hn)]
  · rw [sourceGaugeCost,if_neg h0,if_neg hT,sourceGaugeReal,Real.rpow_zero,mul_one]
    rw [←ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (show 0≤(n:ℝ) by positivity),
      ENNReal.ofReal_toReal hT]

theorem actual_elapsed_exit_positive_time_AC {n:ℕ}(hn:0<n)
    {c:Clock}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)(hΩC:Ωᶜ.Nonempty)
    {z:SpaceTime n}(hz:z∈Ω){a:ℝ}(ha:0<a):
    (elapsedExitMeasure (wienerMeasure n) c Ω z).restrict {w|a≤timeValue w.2}≪μH[(n:ℝ)]:=by
  let μ:=elapsedExitMeasure (wienerMeasure n) c Ω z
  let E:Set (SpaceTime n):={w|a≤timeValue w.2}
  have hE:MeasurableSet E:=measurableSet_le measurable_const (continuous_timeValue.comp continuous_snd).measurable
  let ν:=μ.restrict E
  let C:ℝ:=actualPolarPrefactor n a/actualPolarKernelC n*2^n
  have hC:0<C:=mul_pos (div_pos (actualPolarPrefactor_pos n ha) (actualPolarKernelC_pos n)) (by positivity)
  have hB(w:SpaceTime n)(r:ℝ)(hr:0<r)(hr1:r<1):
      ν (ball w r)≤ENNReal.ofReal (C*sourceGaugeReal (n:ℝ) 0 r):=by
    rw [sourceGaugeReal,Real.rpow_zero,mul_one,Real.rpow_natCast]
    by_cases hEmpty:(ball w r∩E)=∅
    · unfold ν
      rw [Measure.restrict_apply measurableSet_ball,hEmpty,measure_empty]
      exact zero_le
    · obtain ⟨v,hv,hva⟩:=nonempty_iff_ne_empty.mpr hEmpty
      have hSub:ball w r∩E⊆ball v (2*r):=by
        intro u hu
        have hD:=dist_triangle u w v
        rw [dist_comm w v] at hD
        have huR:dist u w<r:=hu.1
        have hvR:dist v w<r:=hv
        change dist u v<2*r
        exact hD.trans_lt (by linarith)
      have hM:ν (ball w r)≤μ (ball v (2*r)):=by
        unfold ν
        rw [Measure.restrict_apply measurableSet_ball]
        exact measure_mono hSub
      refine hM.trans ((actual_elapsed_exit_ball_power hΩ hΩC hz a ha v hva (by positivity)).trans_eq ?_)
      congr 1
      unfold C
      rw [mul_pow]
      ring
  have hAc:=actualSourceGauge_ball_ac ν (show 0<(n:ℝ) by exact_mod_cast hn)
    (A:=0) (by norm_num) hC (δ:=1) (by norm_num) hB
  rwa [sourceGauge_zero_log_eq_hausdorff hn] at hAc

theorem actual_elapsed_exit_AC_Hn {n:ℕ}(hn:0<n)
    {c:Clock}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)(hΩC:Ωᶜ.Nonempty)
    {z:SpaceTime n}(hz:z∈Ω):
    elapsedExitMeasure (wienerMeasure n) c Ω z≪μH[(n:ℝ)]:=by
  let μ:=elapsedExitMeasure (wienerMeasure n) c Ω z
  apply Measure.AbsolutelyContinuous.mk
  intro F hF h0
  let T(k:ℕ):Set (SpaceTime n):={w| (1/((k:ℝ)+1))≤timeValue w.2}
  have hT(k:ℕ):MeasurableSet (T k):=measurableSet_le measurable_const (continuous_timeValue.comp continuous_snd).measurable
  have hNull(k:ℕ):μ (F∩T k)=0:=by
    have h:=actual_elapsed_exit_positive_time_AC hn (c:=c) hΩ hΩC hz (a:=1/((k:ℝ)+1)) (by positivity) h0
    rw [Measure.restrict_apply hF] at h
    exact h
  have hPos:∀ᵐw∂μ,0<timeValue w.2:=by
    unfold μ elapsedExitMeasure
    apply (ae_map_iff (elapsedExitPoint_measurable hΩ z).aemeasurable
      (measurableSet_lt measurable_const (continuous_timeValue.comp continuous_snd).measurable)).2
    filter_upwards [ae_restrict_mem (finiteExitSet_measurable hΩ z),
      ae_restrict_of_ae (wiener_zero_ae (wienerLaw_actual n))] with p hp hp0
    change 0<(exitTime c Ω z p).toReal
    exact ENNReal.toReal_pos (exitTime_pos_of_start_inside hΩ hz hp0).ne' hp
  have hFull:∀ᵐw∂μ,w∈⋃k:ℕ,T k:=by
    filter_upwards [hPos] with w hw
    obtain ⟨k,hk⟩:=exists_nat_gt (1/timeValue w.2)
    refine mem_iUnion.2 ⟨k,?_⟩
    change (1:ℝ)/((k:ℝ)+1)≤timeValue w.2
    apply (div_le_iff₀ (by positivity)).mpr
    have hh:=(div_lt_iff₀ hw).mp hk
    nlinarith
  have hEq:F=ᵐ[μ] ⋃k:ℕ,F∩T k:=by
    filter_upwards [hFull] with w hw
    obtain ⟨k,hk⟩:=mem_iUnion.mp hw
    constructor
    · intro h;exact mem_iUnion.2 ⟨k,h,hk⟩
    · intro h;obtain ⟨j,hj⟩:=mem_iUnion.mp h;exact hj.1
  rw [show elapsedExitMeasure (wienerMeasure n) c Ω z=μ from rfl,measure_congr hEq]
  exact measure_iUnion_null hNull

theorem actual_caloric_AC_Hn {n:ℕ}(hn:0<n)
    {c:Clock}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)(hΩC:Ωᶜ.Nonempty)
    {z:SpaceTime n}(hz:z∈Ω):
    caloricMeasure (wienerMeasure n) c Ω z≪μH[(n:ℝ)]:=by
  apply Measure.AbsolutelyContinuous.mk
  intro E hE h0
  let e:=elapsedCoordinate c z
  have he:Isometry e:=elapsedCoordinate_isometry c z
  have hImage:μH[(n:ℝ)] (e '' E)=0:=by
    rw [he.hausdorffMeasure_image (Or.inl (by positivity)) E];exact h0
  have hAC:=actual_elapsed_exit_AC_Hn hn (c:=c) hΩ hΩC hz
  have hNull:=hAC hImage
  let inv(w:SpaceTime n):SpaceTime n:=
    (w.1+z.1,timeMake (match c with
      | .forward=>timeValue z.2+timeValue w.2
      | .backward=>timeValue z.2-timeValue w.2))
  have hInv:∀w,inv (e w)=w:=by
    intro w
    apply Prod.ext
    · change w.1-z.1+z.1=w.1
      abel
    · cases c <;> simp [inv,e,elapsedCoordinate] <;> ring
  have hSur:∀w,e (inv w)=w:=by
    intro w
    apply Prod.ext
    · change w.1+z.1-z.1=w.1
      abel
    · cases c <;> simp [inv,e,elapsedCoordinate] <;> ring
  have hI:Measurable inv:=by
    unfold inv
    apply Measurable.prodMk
    · exact measurable_fst.add measurable_const
    · cases c
      · exact continuous_timeMake.measurable.comp (measurable_const.sub
          (continuous_timeValue.measurable.comp measurable_snd))
      · exact continuous_timeMake.measurable.comp (measurable_const.add
          (continuous_timeValue.measurable.comp measurable_snd))
  have heSet:e '' E=inv ⁻¹' E:=by
    ext w
    constructor
    · rintro ⟨y,hy,rfl⟩
      change inv (e y)∈E
      rwa [hInv]
    · intro hw
      exact ⟨inv w,hw,hSur w⟩
  have hMe:MeasurableSet (e '' E):=heSet.symm ▸ hI hE
  rw [elapsedExitMeasure_eq_map _ c hΩ z,Measure.map_apply he.continuous.measurable
    hMe,he.injective.preimage_image] at hNull
  exact hNull

theorem actual_closed_heat_polar {n:ℕ}(hn:0<n){E:Set (SpaceTime n)}
    (hE:IsClosed E)(hd:dimH E<(n:ℝ≥0∞))(c:Clock){z:SpaceTime n}(hz:z∉E):
    wienerMeasure n {p|exitTime c Eᶜ z p≠⊤}=0:=by
  by_cases he:E=∅
  · subst E
    have hU:∀p:SpatialPath n,exitTime c (∅:Set (SpaceTime n))ᶜ z p=⊤:=by
      intro p
      rw [exitTime]
      simp [hitTimes]
    simp only [hU,ne_self_iff_false,Set.setOf_false,measure_empty]
  · have hAC:=actual_caloric_AC_Hn hn (c:=c) (Ω:=Eᶜ) hE.isOpen_compl
      (by simpa using Set.nonempty_iff_ne_empty.mpr he) hz
    have hH:μH[(n:ℝ)] E=0:=hausdorffMeasure_of_dimH_lt (d:=n) hd
    have hZero:=hAC hH
    have hEq:caloricMeasure (wienerMeasure n) c Eᶜ z E=
        wienerMeasure n {p|exitTime c Eᶜ z p≠⊤}:=by
      rw [caloricMeasure_apply _ hE.isOpen_compl _ hE.measurableSet]
      congr 1
      ext p
      constructor
      · exact fun hp=>hp.2
      · intro hp
        exact ⟨not_not.mp (exitTime_isLeast hE.isOpen_compl hp).1,hp⟩
    rwa [hEq] at hZero

end Caloric.Actual
