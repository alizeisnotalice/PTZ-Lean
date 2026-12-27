import Caloric.PackingStageGeometry
import Caloric.ActualNestedCutCharge
import Caloric.ActualComponentExit
import Caloric.ActualCountableObstacleExit

/-! True scaled hits in every physical block, original actual
nested first-exit survival, and the terminal face has genuinely
zero measure. Source-only pending author-kernel validation. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Metric
set_option maxHeartbeats 1200000

theorem packStageSet_uniform_hit {n:ℕ}(hn:0<n):
    ∃p:ℝ≥0∞,0<p∧p≤1∧∀k:ℕ,∀z:SpaceTime n,
      timeValue z.2=packStageStart k→
      p≤wienerMeasure n {ω|exitTime .forward (packStageSet n k)ᶜ z ω≤
        ((packStageScale k*2:ℝ≥0):ℝ≥0∞)}:=by
  obtain ⟨p,hp,hp1,hHit⟩:=packLattice_uniform_hit hn
  refine ⟨p,hp,hp1,?_⟩
  intro k z hz
  let d:=packStageScale k
  let a:=packStageStart k
  let U:=actualParabolicNormalize d ⁻¹' (packLatticeSet n)ᶜ
  let z':=actualBlockTranslate (0:Spatial n) (-a) z
  have hU:IsOpen U:=(packLatticeSet_closed n).isOpen_compl.preimage
    (actualParabolicNormalize_continuous d)
  have hEq:(packStageSet n k)ᶜ=actualBlockTranslate (0:Spatial n) (-a) ⁻¹' U:=by
    rw [packStageSet_preimage]
    rfl
  simp_rw [hEq,actualBlockTranslate_exitTime]
  change p≤wienerMeasure n {ω|exitTime .forward U z' ω≤((d*2:ℝ≥0):ℝ≥0∞)}
  rw [actualForwardScaled_hitBy (packStageScale_pos k) (packLatticeSet_closed n).isOpen_compl z' 2]
  let w:=actualParabolicNormalize d z'
  have hw:w=paraMake (w.1,0):=by
    apply Prod.ext
    · rfl
    · change timeMake ((timeValue z.2-a)/(d:ℝ))=timeMake 0
      rw [hz]
      simp [a]
  change p≤wienerMeasure n {ω|exitTime .forward (packLatticeSet n)ᶜ w ω≤2}
  rw [hw]
  exact hHit _

theorem packRepeatedDomain_step {n:ℕ}(hn:0<n):
    ∃p:ℝ≥0∞,0<p∧p≤1∧∀k:ℕ,∀z∈packRepeatedDomain n,
      timeValue z.2=packStageStart k→
      actualPhysicalHitKernel
        (actualOpenCut_open (packRepeatedDomain_open n)
          (continuous_timeValue.comp continuous_snd) (packStageStart (k+1))) z
          (packRepeatedDomain n)≤1-p:=by
  obtain ⟨p,hp,hp1,hHit⟩:=packStageSet_uniform_hit hn
  refine ⟨p,hp,hp1,?_⟩
  intro k z hz hT
  let A:Set (SpatialPath n):={ω|exitTime .forward (packStageSet n k)ᶜ z ω≤
    ((packStageScale k*2:ℝ≥0):ℝ≥0∞)}
  have hA:MeasurableSet A:=measurableSet_le (exitTime_measurable (packStageSet_closed n k).isOpen_compl z) measurable_const
  have hP:p≤wienerMeasure n A:=hHit k z hT
  apply actual_cut_survival_of_good_event (packRepeatedDomain_open n)
    (continuous_timeValue.comp continuous_snd) _ z hA hP
  intro ω hω
  obtain ⟨u,hu,hOut⟩:=(exitTime_le_iff_hit (packStageSet_closed n k).isOpen_compl
    z ω (packStageScale k*2)).mp hω
  have hIn:trajectory .forward z ω u∈packStageSet n k:=not_not.mp hOut
  refine ⟨u,?_ ,?_⟩
  · intro hInΩ
    exact hInΩ.2 (mem_iUnion.mpr ⟨k,hIn⟩)
  · intro t ht
    change timeValue z.2+(t:ℝ)<packStageStart (k+1)
    have htR:(t:ℝ)≤u:=by exact_mod_cast ht
    have huR:(u:ℝ)≤(packStageScale k:ℝ)*2:=by exact_mod_cast hu
    have hpD:0<(packStageScale k:ℝ):=packStageScale_pos k
    rw [hT,packStageStart_succ]
    linarith

theorem packRepeated_terminal_null {n:ℕ}(hn:0<n):
    caloricMeasure (wienerMeasure n) .forward (packRepeatedDomain n) (originST n)
      {w|timeValue w.2=1}=0:=by
  obtain ⟨p,hp,hp1,hStep⟩:=packRepeatedDomain_step hn
  have hpT:p≠⊤:=ne_top_of_le_ne_top (by norm_num) hp1
  have hC:1-p<1:=by
    exact ENNReal.sub_lt_self (by norm_num) (by norm_num) hp.ne'
  let r(k:ℕ):ℝ:=packStageStart (k+1)
  have hr:Monotone r:=fun i j hij=>packStageStart_mono (Nat.add_le_add_right hij 1)
  have hz:originST n∈actualOpenCut (packRepeatedDomain n) (fun z=>timeValue z.2) (r 0):=by
    refine ⟨packRepeatedDomain_origin n,?_⟩
    change (0:ℝ)<packStageStart 1
    rw [show (1:ℕ)=0+1 by rfl,packStageStart_succ,packStageStart_zero,zero_add]
    have hD:0<(packStageScale 0:ℝ):=packStageScale_pos 0
    positivity
  exact actual_cut_terminal_face_null (packRepeatedDomain_open n)
    (packRepeatedDomain_compl_nonempty n) (continuous_timeValue.comp continuous_snd)
    r hr (fun k=>packStageStart_lt_one (k+1)) hz hC
    (fun m z hz hT=>hStep (m+1) z hz hT)

theorem packRepeated_exit_le_one {n:ℕ}(ω:SpatialPath n):
    exitTime .forward (packRepeatedDomain n) (originST n) ω≤1:=by
  have hOut:trajectory .forward (originST n) ω (1:ℝ≥0)∉packRepeatedDomain n:=by
    intro h
    have ht:timeValue (trajectory .forward (originST n) ω (1:ℝ≥0)).2<1:=h.1
    norm_num [trajectory,originST,clockTime,paraMake] at ht
  exact exitTime_le_of_outside_at (packRepeatedDomain_open n) (originST n) ω 1 hOut

def packRepeatedLaw (n:ℕ):Measure (SpaceTime n):=
  caloricMeasure (wienerMeasure n) .forward (packRepeatedDomain n) (originST n)

theorem packRepeatedLaw_probability (n:ℕ):packRepeatedLaw n univ=1:=by
  unfold packRepeatedLaw
  rw [caloricMeasure_total _ (packRepeatedDomain_open n)]
  have hFin:finiteExitSet .forward (packRepeatedDomain n) (originST n)=univ:=by
    ext w
    simp only [finiteExitSet,mem_setOf_eq,mem_univ,true_iff]
    exact iff_true_intro (ne_top_of_le_ne_top (by norm_num) (packRepeated_exit_le_one w))
  simp [hFin]

theorem packRepeated_exit_lt_one_ae {n:ℕ}(hn:0<n):
    ∀ᵐω∂wienerMeasure n,exitTime .forward (packRepeatedDomain n) (originST n) ω<1:=by
  let Ω:=packRepeatedDomain n
  have hB:MeasurableSet ({w:SpaceTime n|timeValue w.2=1}):=
    measurableSet_eq_fun (continuous_timeValue.comp continuous_snd).measurable measurable_const
  have hN:=packRepeated_terminal_null hn
  rw [caloricMeasure_finiteExitTarget _ _ (packRepeatedDomain_open n) _ hB] at hN
  apply ae_iff.mpr
  apply measure_mono_null _ hN
  intro ω hω
  have he:exitTime .forward Ω (originST n) ω=1:=le_antisymm
    (packRepeated_exit_le_one ω) (not_lt.mp hω)
  have hf:exitTime .forward Ω (originST n) ω≠⊤:=by rw [he];norm_num
  refine ⟨hf,?_⟩
  change timeValue (exitPoint .forward Ω (originST n) ω).2=1
  change (0:ℝ)+(exitTime .forward Ω (originST n) ω).toReal=1
  rw [he]
  simp

theorem packRepeatedLaw_supported {n:ℕ}(hn:0<n):
    packRepeatedLaw n (packRepeatedCarrier n)ᶜ=0:=by
  unfold packRepeatedLaw
  rw [caloricMeasure_finiteExitTarget _ _ (packRepeatedDomain_open n) _
    (packRepeatedCarrier_measurable n).compl]
  apply measure_mono_null _ (ae_iff.mp (packRepeated_exit_lt_one_ae hn))
  rintro ω ⟨hf,hNo⟩ hlt
  have hOut:= (exitTime_isLeast (packRepeatedDomain_open n) hf).1
  apply hOut
  refine ⟨?_,hNo⟩
  change timeValue (exitPoint .forward (packRepeatedDomain n) (originST n) ω).2<1
  change exitTime .forward (packRepeatedDomain n) (originST n) ω<1 at hlt
  have hR:(exitTime .forward (packRepeatedDomain n) (originST n) ω).toReal<1:=
    (ENNReal.toReal_lt_toReal hf (by norm_num)).mpr hlt
  simpa [exitPoint,trajectory,originST,clockTime,paraMake,ENNReal.coe_toNNReal_eq_toReal] using hR

theorem packRepeated_component_connected {n:ℕ}:
    IsConnected (connectedComponentIn (packRepeatedDomain n) (originST n)):=by
  exact isConnected_connectedComponentIn_iff.mpr (packRepeatedDomain_origin n)

end Caloric.Actual
