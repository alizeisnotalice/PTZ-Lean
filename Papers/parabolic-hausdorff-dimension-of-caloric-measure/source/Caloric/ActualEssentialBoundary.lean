import Caloric.ActualRegularBoundaryLimit
import Caloric.ActualExitSupport

/-! Actual finite bounded-domain essential boundary classification
of Badger–Genschaw, Definition 3.1 (arXiv:2108.12340v2).
Open half balls use the true parabolic metric and strict past/future
time. The actual Brownian law is carried by the essential boundary,
and the verified immediate-return criterion gives a normal point
for the appropriate clock. Analytic hypertemperature/PWB
resolutivity is NOT defined away by this stochastic result.
Source-only until checked. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real Metric
set_option maxHeartbeats 1500000

def bgPastSeen {n:ℕ}(Ω:Set (SpaceTime n))(r:ℝ):Set (SpaceTime n):=
  {z|∃w∉Ω,timeValue w.2<timeValue z.2∧dist w z<r}

def bgFutureSeen {n:ℕ}(Ω:Set (SpaceTime n))(r:ℝ):Set (SpaceTime n):=
  {z|∃w∈Ω,timeValue z.2<timeValue w.2∧dist w z<r}

def bgNormalBoundary {n:ℕ}(Ω:Set (SpaceTime n)):Set (SpaceTime n):=
  frontier Ω∩{z|∀r>0,z∈bgPastSeen Ω r}

def bgFutureApproach {n:ℕ}(Ω:Set (SpaceTime n)):Set (SpaceTime n):=
  {z|∀r>0,z∈bgFutureSeen Ω r}

def bgSemiSingularBoundary {n:ℕ}(Ω:Set (SpaceTime n)):Set (SpaceTime n):=
  (frontier Ω\bgNormalBoundary Ω)∩bgFutureApproach Ω

def bgEssentialBoundary {n:ℕ}(Ω:Set (SpaceTime n)):Set (SpaceTime n):=
  bgNormalBoundary Ω∪bgSemiSingularBoundary Ω

def bgSingularBoundary {n:ℕ}(Ω:Set (SpaceTime n)):Set (SpaceTime n):=
  frontier Ω\bgEssentialBoundary Ω

theorem bgPastSeen_open {n:ℕ}(Ω:Set (SpaceTime n))(r:ℝ):IsOpen (bgPastSeen Ω r):=by
  have he:bgPastSeen Ω r=⋃w∈Ωᶜ,{z|timeValue w.2<timeValue z.2}∩ball w r:=by
    ext z
    simp [bgPastSeen,dist_comm,and_comm,and_left_comm,and_assoc]
  rw [he]
  exact isOpen_iUnion fun w=>isOpen_iUnion fun _=>
    (isOpen_lt continuous_const (continuous_timeValue.comp continuous_snd)).inter isOpen_ball

theorem bgFutureSeen_open {n:ℕ}(Ω:Set (SpaceTime n))(r:ℝ):IsOpen (bgFutureSeen Ω r):=by
  have he:bgFutureSeen Ω r=⋃w∈Ω,{z|timeValue z.2<timeValue w.2}∩ball w r:=by
    ext z
    simp [bgFutureSeen,dist_comm,and_comm,and_left_comm,and_assoc]
  rw [he]
  exact isOpen_iUnion fun w=>isOpen_iUnion fun _=>
    (isOpen_lt (continuous_timeValue.comp continuous_snd) continuous_const).inter isOpen_ball

theorem bgNormalBoundary_measurable {n:ℕ}(Ω:Set (SpaceTime n)):MeasurableSet (bgNormalBoundary Ω):=by
  have he:bgNormalBoundary Ω=frontier Ω∩⋂j:ℕ,bgPastSeen Ω (1/((j:ℝ)+1)):=by
    ext z
    constructor
    · intro hz
      exact ⟨hz.1,mem_iInter.2 fun j=>hz.2 _ (by positivity)⟩
    · rintro ⟨hf,hz⟩
      refine ⟨hf,?_⟩
      intro r hr
      obtain ⟨j,hj⟩:=exists_nat_gt (1/r)
      obtain ⟨w,hw,ht,hd⟩:=mem_iInter.mp hz j
      have hsmall:(1:ℝ)/((j:ℝ)+1)<r:=by
        apply (div_lt_iff₀ (by positivity)).mpr
        have hh:=(div_lt_iff₀ hr).mp hj
        nlinarith
      exact ⟨w,hw,ht,hd.trans hsmall⟩
  rw [he]
  exact isClosed_frontier.measurableSet.inter (MeasurableSet.iInter fun j=>(bgPastSeen_open Ω _).measurableSet)

theorem bgFutureApproach_measurable {n:ℕ}(Ω:Set (SpaceTime n)):MeasurableSet (bgFutureApproach Ω):=by
  have he:bgFutureApproach Ω=⋂j:ℕ,bgFutureSeen Ω (1/((j:ℝ)+1)):=by
    ext z
    constructor
    · intro hz
      exact mem_iInter.2 fun j=>hz _ (by positivity)
    · intro hz r hr
      obtain ⟨j,hj⟩:=exists_nat_gt (1/r)
      obtain ⟨w,hw,ht,hd⟩:=mem_iInter.mp hz j
      have hsmall:(1:ℝ)/((j:ℝ)+1)<r:=by
        apply (div_lt_iff₀ (by positivity)).mpr
        have hh:=(div_lt_iff₀ hr).mp hj
        nlinarith
      exact ⟨w,hw,ht,hd.trans hsmall⟩
  rw [he]
  exact MeasurableSet.iInter fun j=>(bgFutureSeen_open Ω _).measurableSet

theorem bgEssentialBoundary_measurable {n:ℕ}(Ω:Set (SpaceTime n)):
    MeasurableSet (bgEssentialBoundary Ω):=
  (bgNormalBoundary_measurable Ω).union
    ((isClosed_frontier.measurableSet.diff (bgNormalBoundary_measurable Ω)).inter
      (bgFutureApproach_measurable Ω))

theorem bgEssentialBoundary_of_future {n:ℕ}{Ω:Set (SpaceTime n)}{z:SpaceTime n}
    (hz:z∈frontier Ω)(hF:z∈bgFutureApproach Ω):z∈bgEssentialBoundary Ω:=by
  by_cases h:z∈bgNormalBoundary Ω
  · exact Or.inl h
  · exact Or.inr ⟨⟨hz,h⟩,hF⟩

theorem actual_exit_future_approach {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    {z:SpaceTime n}(hz:z∈Ω){p:SpatialPath n}(hp:p 0=0)
    (hFin:exitTime .backward Ω z p≠⊤):
    exitPoint .backward Ω z p∈bgFutureApproach Ω:=by
  let τ:ℝ≥0:=(exitTime .backward Ω z p).toNNReal
  have hτ:0<τ:=ENNReal.toNNReal_pos (exitTime_pos_of_start_inside hΩ hz hp).ne' hFin
  let X:=exitPoint .backward Ω z p
  have hX:Continuous (trajectory .backward z p):=continuous_trajectory _ _ _
  intro r hr
  have hNh:{t:ℝ≥0|dist (trajectory .backward z p t) X<r}∈𝓝 τ:=
    hX.continuousAt (Metric.ball_mem_nhds _ hr)
  have hCl:τ∈closure (Ioo (0:ℝ≥0) τ):=by rw [closure_Ioo hτ.ne];exact ⟨hτ.le,le_rfl⟩
  obtain ⟨t,htNh,htI⟩:({t:ℝ≥0|dist (trajectory .backward z p t) X<r}∩Ioo 0 τ).Nonempty:=
    (mem_closure_iff_nhds.mp hCl) _ hNh
  refine ⟨trajectory .backward z p t,trajectory_before_exit_mem hΩ
    (by rw [←ENNReal.coe_toNNReal hFin];exact ENNReal.coe_lt_coe.mpr htI.2),?_,htNh⟩
  change timeValue z.2-(τ:ℝ)<timeValue z.2-(t:ℝ)
  exact sub_lt_sub_left (show (t:ℝ)<τ by exact_mod_cast htI.2) _

theorem actual_caloric_essential_support {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    {z:SpaceTime n}(hz:z∈Ω):
    caloricMeasure (wienerMeasure n) .backward Ω z (bgEssentialBoundary Ω)ᶜ=0:=by
  rw [caloricMeasure_apply _ hΩ z (bgEssentialBoundary_measurable Ω).compl]
  apply measure_mono_null (t:={p:SpatialPath n|p 0≠0}) _ (ae_iff.mp (wiener_zero_ae (wienerLaw_actual n)))
  rintro p ⟨hOut,hFin⟩ hp
  exact hOut (bgEssentialBoundary_of_future (exitPoint_mem_frontier hΩ hz hp hFin)
    (actual_exit_future_approach hΩ hz hp hFin))

theorem actual_immediate_normal_boundary {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    (hC:Ωᶜ.Nonempty){z:SpaceTime n}(hz:z∈frontier Ω)
    (hReg:wienerMeasure n (actualImmediateReturn .backward Ω z)=1):
    z∈bgNormalBoundary Ω:=by
  let P:=wienerMeasure n
  have hAE:∀ᵐp∂P,p∈actualImmediateReturn .backward Ω z:=by
    rw [ae_iff]
    change P (actualImmediateReturn .backward Ω z)ᶜ=0
    rw [measure_compl (actualImmediateReturn_measurable hΩ hC z) (measure_ne_top _ _),
      measure_univ,hReg,tsub_self]
  obtain ⟨p,hp,hp0⟩:=((hAE.and (wiener_zero_ae (wienerLaw_actual n))).exists)
  refine ⟨hz,?_⟩
  intro r hr
  have hTraj:Continuous (trajectory .backward z p):=continuous_trajectory _ _ _
  have hAt:trajectory .backward z p 0=z:=trajectory_zero _ _ _ hp0
  have hNh:{t:ℝ≥0|dist (trajectory .backward z p t) z<r}∈𝓝 0:=by
    have h:Tendsto (trajectory .backward z p) (𝓝 0) (𝓝 (trajectory .backward z p 0)):=hTraj.continuousAt
    rw [hAt] at h
    exact h (Metric.ball_mem_nhds _ hr)
  obtain ⟨δ,hδ,hB⟩:=Metric.mem_nhds_iff.mp hNh
  obtain ⟨t,ht,htδ,hOut⟩:=hp (Real.toNNReal (δ/2)) (Real.toNNReal_pos.mpr (half_pos hδ))
  have htR:(t:ℝ)≤δ/2:=by
    have h: (t:ℝ)≤(Real.toNNReal (δ/2):ℝ):=by exact_mod_cast htδ
    rwa [Real.coe_toNNReal _ (half_pos hδ).le] at h
  have hBall:t∈ball (0:ℝ≥0) δ:=by
    change dist t 0<δ
    rw [NNReal.dist_eq,NNReal.coe_zero,sub_zero]
    change |(t:ℝ)|<δ
    apply abs_lt.mpr
    constructor <;> linarith [show 0≤(t:ℝ) from t.2]
  exact ⟨trajectory .backward z p t,hOut,by change timeValue z.2-(t:ℝ)<timeValue z.2;linarith [show 0<(t:ℝ) from ht],
    hB hBall⟩

end Caloric.Actual
