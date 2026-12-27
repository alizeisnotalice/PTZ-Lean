import Caloric.ActualRenewalNestedMarkov
import Caloric.ActualAllPoleBackwardBlock
import Caloric.ActualRenewalStaticFrame
import Caloric.ActualExitSupport

/-! True nested physical cut exit laws and subprobability survival.
The nested kernel identity is applied to actual Wiener first exits.
Already-absorbed points cannot regain mass in the open domain.
Source-only until the sole compiler returns. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1500000

theorem actualPhysicalHitKernel_total_le_one {n:ℕ}{Ω:Set (SpaceTime n)}
    (hΩ:IsOpen Ω)(z:SpaceTime n):actualPhysicalHitKernel hΩ z univ≤1:=by
  rw [actualPhysicalHitKernel_apply hΩ z MeasurableSet.univ]
  exact (measure_mono (subset_univ _)).trans_eq measure_univ

theorem actualPhysicalHitKernel_outside_dirac {n:ℕ}{Ω:Set (SpaceTime n)}
    (hΩ:IsOpen Ω){z:SpaceTime n}(hz:z∉Ω):
    actualPhysicalHitKernel hΩ z=Measure.dirac z:=by
  let P:=wienerMeasure n
  have hAE:∀ᵐ p∂P,exitTime .forward Ω z p=0∧exitPoint .forward Ω z p=z:=by
    filter_upwards [wiener_zero_ae (wienerLaw_actual n)] with p hp
    have hT:=renewal_exitTime_zero_of_outside hΩ hz p hp
    exact ⟨hT,by unfold exitPoint;rw [hT,ENNReal.toNNReal_zero,trajectory_zero _ _ _ hp]⟩
  rw [actualPhysicalHitKernel_caloric]
  ext S hS
  rw [caloricMeasure_apply P hΩ z hS]
  have hEq:exitPoint .forward Ω z ⁻¹' S∩finiteExitSet .forward Ω z=ᵐ[P]
      {p:SpatialPath n|z∈S}:=by
    filter_upwards [hAE] with p hp
    simp [hp.1,hp.2,finiteExitSet]
  rw [measure_congr hEq,Measure.dirac_apply' _ hS]
  by_cases hzS:z∈S <;> simp [hzS]

def actualOpenCut {n:ℕ}(Ω:Set (SpaceTime n))(f:SpaceTime n→ℝ)(r:ℝ):Set (SpaceTime n):=
  Ω∩{w|f w<r}

theorem actualOpenCut_open {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    {f:SpaceTime n→ℝ}(hf:Continuous f)(r:ℝ):IsOpen (actualOpenCut Ω f r):=
  hΩ.inter (isOpen_lt hf continuous_const)

theorem actualOpenCut_mono {n:ℕ}(Ω:Set (SpaceTime n))(f:SpaceTime n→ℝ):
    Monotone (actualOpenCut Ω f):=by
  intro r s hrs w hw
  exact ⟨hw.1,hw.2.trans_le hrs⟩

theorem actualOpenCut_frontier_coord {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    {f:SpaceTime n→ℝ}(hf:Continuous f)(r:ℝ){w:SpaceTime n}
    (hw:w∈frontier (actualOpenCut Ω f r)):
    f w≤r∧(w∈Ω→f w=r):=by
  have hU:=actualOpenCut_open hΩ hf r
  have hC:closure (actualOpenCut Ω f r)⊆{w|f w≤r}:=
    closure_minimal (fun w hw=>show f w≤r from hw.2.le) (isClosed_le hf continuous_const)
  have hw':w∈closure (actualOpenCut Ω f r)∧w∉actualOpenCut Ω f r:=by
    simpa [frontier,hU.interior_eq] using hw
  have hle:=hC hw'.1
  refine ⟨hle,fun hIn=>le_antisymm hle (le_of_not_gt fun hlt=>hw'.2 ⟨hIn,hlt⟩)⟩

theorem actualOpenCut_ae_coord {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    {f:SpaceTime n→ℝ}(hf:Continuous f)(r:ℝ){z:SpaceTime n}
    (hz:z∈actualOpenCut Ω f r):
    ∀ᵐw∂actualPhysicalHitKernel (actualOpenCut_open hΩ hf r) z,
      f w≤r∧(w∈Ω→f w=r):=by
  rw [actualPhysicalHitKernel_caloric]
  have h:=caloricMeasure_frontier_full (wienerLaw_actual n) (c:=.forward)
    (actualOpenCut_open hΩ hf r) hz
  have hAE:∀ᵐw∂caloricMeasure (wienerMeasure n) .forward (actualOpenCut Ω f r) z,
      w∈frontier (actualOpenCut Ω f r):=by
    rw [ae_iff];exact h
  exact hAE.mono fun w hw=>actualOpenCut_frontier_coord hΩ hf r hw

/-- One actual subprobability step. All absorbed states are mapped
to their own atom, and all still-interior stopped states lie on the
previous level surface. -/
theorem actual_cut_survival_step {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    (hΩC:Ωᶜ.Nonempty){f:SpaceTime n→ℝ}(hf:Continuous f){r s:ℝ}(hrs:r≤s)
    {z:SpaceTime n}(hz:z∈actualOpenCut Ω f r){c:ℝ≥0∞}
    (hStep:∀w∈Ω,f w=r→actualPhysicalHitKernel (actualOpenCut_open hΩ hf s) w Ω≤c):
    actualPhysicalHitKernel (actualOpenCut_open hΩ hf s) z Ω≤
      c*actualPhysicalHitKernel (actualOpenCut_open hΩ hf r) z Ω:=by
  let U:=actualOpenCut Ω f r
  let V:=actualOpenCut Ω f s
  have hU:IsOpen U:=actualOpenCut_open hΩ hf r
  have hV:IsOpen V:=actualOpenCut_open hΩ hf s
  have hUC:Uᶜ.Nonempty:=hΩC.mono (compl_subset_compl.mpr inter_subset_left)
  let μ:=actualPhysicalHitKernel hU z
  have hLaw:μ.bind (actualPhysicalHitKernel hV)=actualPhysicalHitKernel hV z:=
    actualNestedPhysicalHitKernel_bind hU hUC hV (actualOpenCut_mono Ω f hrs) z
  change actualPhysicalHitKernel hV z Ω≤c*μ Ω
  rw [←hLaw,Measure.bind_apply hΩ.measurableSet (Kernel.measurable _).aemeasurable]
  have hAE:∀ᵐw∂μ,f w≤r∧(w∈Ω→f w=r):=actualOpenCut_ae_coord hΩ hf r hz
  have hPoint:∀ᵐw∂μ,actualPhysicalHitKernel hV w Ω≤Ω.indicator (fun _=>c) w:=by
    filter_upwards [hAE] with w hw
    by_cases hIn:w∈Ω
    · rw [indicator_of_mem hIn]
      exact hStep w hIn (hw.2 hIn)
    · have hOut:w∉V:=fun h=>hIn h.1
      rw [actualPhysicalHitKernel_outside_dirac hV hOut,indicator_of_notMem hIn,Measure.dirac_apply' _ hΩ.measurableSet]
      simp [hIn]
  refine (lintegral_mono_ae hPoint).trans_eq ?_
  rw [lintegral_indicator hΩ.measurableSet,setLIntegral_const]

theorem actual_cut_survival_geometric {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    (hΩC:Ωᶜ.Nonempty){f:SpaceTime n→ℝ}(hf:Continuous f)
    (r:ℕ→ℝ)(hr:Monotone r){z:SpaceTime n}(hz:z∈actualOpenCut Ω f (r 0))
    {c:ℝ≥0∞}(hStep:∀m,∀w∈Ω,f w=r m→
      actualPhysicalHitKernel (actualOpenCut_open hΩ hf (r (m+1))) w Ω≤c):
    ∀m,actualPhysicalHitKernel (actualOpenCut_open hΩ hf (r m)) z Ω≤c^m:=by
  intro m
  induction m with
  | zero=>
    rw [pow_zero]
    exact (measure_mono (subset_univ _)).trans (actualPhysicalHitKernel_total_le_one _ _)
  | succ m ih=>
    have hIn: z∈actualOpenCut Ω f (r m):=actualOpenCut_mono Ω f (hr (Nat.zero_le m)) hz
    have h:=actual_cut_survival_step hΩ hΩC hf (hr (Nat.le_succ m)) hIn (hStep m)
    rw [pow_succ,mul_comm]
    exact h.trans (mul_le_mul_right ih _)

/-- A terminal face at level L strictly beyond all the tested
surfaces has zero true caloric exit mass. -/
theorem actual_cut_terminal_face_null {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    (hΩC:Ωᶜ.Nonempty){f:SpaceTime n→ℝ}(hf:Continuous f)
    (r:ℕ→ℝ)(hr:Monotone r){L:ℝ}(hL:∀m,r m<L)
    {z:SpaceTime n}(hz:z∈actualOpenCut Ω f (r 0))
    {c:ℝ≥0∞}(hc:c<1)
    (hStep:∀m,∀w∈Ω,f w=r m→
      actualPhysicalHitKernel (actualOpenCut_open hΩ hf (r (m+1))) w Ω≤c):
    caloricMeasure (wienerMeasure n) .forward Ω z {w|f w=L}=0:=by
  let F:Set (SpaceTime n):={w|f w=L}
  have hF:MeasurableSet F:=measurableSet_eq_fun hf.measurable measurable_const
  have hSmall(m:ℕ):actualPhysicalHitKernel hΩ z F≤c^m:=by
    let U:=actualOpenCut Ω f (r m)
    have hU:IsOpen U:=actualOpenCut_open hΩ hf _
    have hUC:Uᶜ.Nonempty:=hΩC.mono (compl_subset_compl.mpr inter_subset_left)
    have hzU:z∈U:=actualOpenCut_mono Ω f (hr (Nat.zero_le m)) hz
    let μ:=actualPhysicalHitKernel hU z
    have hLaw:μ.bind (actualPhysicalHitKernel hΩ)=actualPhysicalHitKernel hΩ z:=
      actualNestedPhysicalHitKernel_bind hU hUC hΩ inter_subset_left z
    rw [←hLaw,Measure.bind_apply hF (Kernel.measurable _).aemeasurable]
    have hAE:∀ᵐw∂μ,f w≤r m∧(w∈Ω→f w=r m):=actualOpenCut_ae_coord hΩ hf _ hzU
    have hPoint:∀ᵐw∂μ,actualPhysicalHitKernel hΩ w F≤Ω.indicator (fun _=>1) w:=by
      filter_upwards [hAE] with w hw
      by_cases hIn:w∈Ω
      · rw [indicator_of_mem hIn]
        exact (measure_mono (subset_univ _)).trans (actualPhysicalHitKernel_total_le_one _ _)
      · rw [actualPhysicalHitKernel_outside_dirac hΩ hIn,indicator_of_notMem hIn,
          Measure.dirac_apply' _ hF]
        have hwF:w∉F:=fun he=>by change f w=L at he;linarith [hw.1,hL m]
        simp [hwF]
    calc
      _≤∫⁻w,Ω.indicator (fun _=>1) w∂μ:=lintegral_mono_ae hPoint
      _=μ Ω:=lintegral_indicator_one hΩ.measurableSet
      _≤c^m:=actual_cut_survival_geometric hΩ hΩC hf r hr hz hStep m
  rw [←actualPhysicalHitKernel_caloric hΩ z]
  apply le_antisymm _ zero_le
  have hT:Tendsto (fun m:ℕ=>c^m) atTop (𝓝 0):=ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hc
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hT hSmall

end Caloric.Actual
