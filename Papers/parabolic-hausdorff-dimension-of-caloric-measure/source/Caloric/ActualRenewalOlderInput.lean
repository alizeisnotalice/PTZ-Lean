import Caloric.ActualRenewalFirstExperiment
import Caloric.ActualRenewalConditionalAE

/-! Actual source construction of the incoming conditional
location and left density at the previous finite stage, then
extension to the independent newest clock. This receiver does
not assume a version of Radon--Nikodym density is adapted;
the original left-ratio law is genuinely past measurable and
the older window support is enforced everywhere, including
bad clock/time values. Positive Borel transforms preserving
zero keep all needed properties (in particular the two powers
used in the source q interpolation). Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 900000

def renewalForgetNewest {n:ℕ}(w:RenewalFamily (n+1)):RenewalFamily n:=
  fun j=>w j.castSucc

theorem renewalForgetNewest_measurable {n:ℕ}:Measurable (renewalForgetNewest (n:=n)):=
  measurable_pi_iff.mpr (fun j=>measurable_pi_apply j.castSucc)

theorem renewalForgetNewest_commonPast {n:ℕ}(r:Fin (n+1)→ℝ)(hr:∀j,0<r j)(t:ℝ):
    Measurable[renewalFamilyFiltration r hr t,
      renewalFamilyFiltration (fun j:Fin n=>r j.castSucc) (fun j=>hr j.castSucc) t]
      (renewalForgetNewest (n:=n)):=by
  change Measurable[renewalFamilyFiltration r hr t,
    MeasurableSpace.comap (renewalFamilyHistory (fun j:Fin n=>r j.castSucc) t) inferInstance]
    renewalForgetNewest
  apply measurable_comap_iff.mpr
  let F:RenewalFamilyPast (n+1)→ RenewalFamilyPast n:=fun h j=>h j.castSucc
  have hF:Measurable F:=measurable_pi_iff.mpr (fun j=>measurable_pi_apply j.castSucc)
  have hHist:Measurable[renewalFamilyFiltration r hr t] (renewalFamilyHistory r t):=
    measurable_iff_comap_le.mpr le_rfl
  exact hF.comp hHist

def renewalOlderAllClosed {n:ℕ}(r:Fin (n+1)→ℝ)(v:RenewalIncomingParam n):Prop:=
  ∀j:Fin n,¬renewalActualOpenAt (v.2/r j.castSucc) (v.1 j.castSucc)

theorem renewalOlderAllClosed_measurable {n:ℕ}(r:Fin (n+1)→ℝ):
    MeasurableSet {v:RenewalIncomingParam n|renewalOlderAllClosed r v}:=by
  have h:{v:RenewalIncomingParam n|renewalOlderAllClosed r v}=
    ⋂j:Fin n,{v|¬renewalActualOpenAt (v.2/r j.castSucc) (v.1 j.castSucc)}:=by
      ext v;simp [renewalOlderAllClosed]
  rw [h]
  apply MeasurableSet.iInter
  intro j
  let F:RenewalIncomingParam n→ℝ×RenewalPhase:=fun v=>
    (v.2/r j.castSucc,v.1 j.castSucc)
  have hF:Measurable F:=(measurable_snd.div_const (r j.castSucc)).prodMk
    ((measurable_pi_apply j.castSucc).comp measurable_fst)
  exact (hF renewalActualOpenAt_joint_measurable).compl

theorem renewalOlderAllClosed_past {n:ℕ}(r:Fin (n+1)→ℝ)(hr:∀j,0<r j)(t:ℝ):
    MeasurableSet[renewalFamilyFiltration r hr t]
      {w|renewalOlderAllClosed r (w,t)}:=by
  let H:=renewalFamilyHistory r t
  have hH:Measurable[renewalFamilyFiltration r hr t] H:=measurable_iff_comap_le.mpr le_rfl
  have he:{w:RenewalFamily (n+1)|renewalOlderAllClosed r (w,t)}=
    ⋂j:Fin n,{w|¬(0<(H w j.castSucc).2∧(H w j.castSucc).2<1)}:=by
      ext w;simp only [renewalOlderAllClosed,mem_setOf_eq,mem_iInter]
      exact forall_congr' (fun j:Fin n=>
        not_congr (renewalActualOpenAt_age (t/r j.castSucc) (w j.castSucc)))
  rw [he]
  apply MeasurableSet.iInter
  intro j
  have hA:Measurable[renewalFamilyFiltration r hr t] (fun w=>(H w j.castSucc).2):=
    measurable_snd.comp ((measurable_pi_apply j.castSucc).comp hH)
  change MeasurableSet[renewalFamilyFiltration r hr t]
    ({w|0<(H w j.castSucc).2}∩{w|(H w j.castSucc).2<1})ᶜ
  exact ((measurableSet_lt (measurable_const : Measurable[renewalFamilyFiltration r hr t]
    (fun _:RenewalFamily (n+1)=>(0:ℝ))) hA).inter
    (measurableSet_lt hA (measurable_const : Measurable[renewalFamilyFiltration r hr t]
    (fun _:RenewalFamily (n+1)=>(1:ℝ))))).compl

def renewalOlderInputDensity {n:ℕ}(r:Fin (n+1)→ℝ)
    (κ:Kernel (RenewalFamily n) (ℝ×ℝ))(v:RenewalIncomingParam n):ℝ≥0∞:=
  {v|renewalOlderAllClosed r v}.indicator
    (fun v=>renewalLeftDensity (κ.fst (renewalForgetNewest v.1)) v.2) v

theorem renewalOlderInputDensity_measurable {n:ℕ}(r:Fin (n+1)→ℝ)
    (κ:Kernel (RenewalFamily n) (ℝ×ℝ))[IsFiniteKernel κ]:
    Measurable (renewalOlderInputDensity r κ):=
  ((renewalKernel_leftDensity_measurable κ.fst).comp
    ((renewalForgetNewest_measurable.comp measurable_fst).prodMk measurable_snd)).indicator
      (renewalOlderAllClosed_measurable r)

theorem renewalOlderInputDensity_adapted {n:ℕ}(r:Fin (n+1)→ℝ)(hr:∀j,0<r j)
    (κ:Kernel (RenewalFamily n) (ℝ×ℝ))[IsFiniteKernel κ]
    (hT:∀t,Measurable[renewalFamilyFiltration (fun j:Fin n=>r j.castSucc)
      (fun j=>hr j.castSucc) t] (fun w=>κ.fst w (Iic t))):
    renewalInputDensityAdapted r hr (renewalOlderInputDensity r κ):=by
  intro t
  let A:Set (RenewalFamily (n+1)):={w|renewalOlderAllClosed r (w,t)}
  have hA:=renewalOlderAllClosed_past r hr t
  have h:=adaptedKernel_leftDensity (renewalFamilyFiltration (fun j:Fin n=>r j.castSucc)
    (fun j=>hr j.castSucc)) κ.fst hT t
  change Measurable[renewalFamilyFiltration r hr t]
    (A.indicator (fun w=>renewalLeftDensity (κ.fst (renewalForgetNewest w)) t))
  exact (h.comp (renewalForgetNewest_commonPast r hr t)).indicator hA

theorem renewalOlderInputDensity_independent {n:ℕ}(r:Fin (n+1)→ℝ)
    (κ:Kernel (RenewalFamily n) (ℝ×ℝ)):
    renewalNewestIndependent (renewalOlderInputDensity r κ):=by
  intro w w' t h
  have he:renewalForgetNewest w=renewalForgetNewest w':=
    funext (fun j=>h j.castSucc j.castSucc_ne_last)
  have hc:renewalOlderAllClosed r (w,t)↔renewalOlderAllClosed r (w',t):=by
    unfold renewalOlderAllClosed
    simp_rw [show ∀j:Fin n,w j.castSucc=w' j.castSucc from fun j=>h _ j.castSucc_ne_last]
  unfold renewalOlderInputDensity
  simp only [indicator_apply,mem_setOf_eq,he,hc]

theorem renewalOlderInputDensity_closed {n:ℕ}(r:Fin (n+1)→ℝ)
    (κ:Kernel (RenewalFamily n) (ℝ×ℝ))(w:RenewalFamily (n+1))(t:ℝ)
    (i:Fin (n+1))(hi:i.val<n)
    (ho:renewalActualOpenAt (t/r i) (w i)):
    renewalOlderInputDensity r κ (w,t)=0:=by
  let j:Fin n:=⟨i.val,hi⟩
  have he:j.castSucc=i:=Fin.ext rfl
  unfold renewalOlderInputDensity
  refine indicator_of_notMem (show (w,t)∉{v|renewalOlderAllClosed r v} from ?_) _
  intro h
  exact (h j) (by simpa only [he] using ho)

def renewalOlderLocationKernel {n:ℕ}(κ:Kernel (RenewalFamily n) (ℝ×ℝ))[IsFiniteKernel κ]
    (G:Set ℝ)(x₀:ℝ):Kernel (RenewalIncomingParam n) ℝ:=
  (renewalGroupLocation κ G x₀).comap
    (fun v=>(renewalForgetNewest v.1,v.2))
    ((renewalForgetNewest_measurable.comp measurable_fst).prodMk measurable_snd)

theorem renewalOlderLocationKernel_markov {n:ℕ}(κ:Kernel (RenewalFamily n) (ℝ×ℝ))[IsFiniteKernel κ]
    (G:Set ℝ)(hG:MeasurableSet G)(x₀:ℝ):
    IsMarkovKernel (renewalOlderLocationKernel κ G x₀):=by
  letI:=renewalGroupLocation_markov κ G hG x₀
  unfold renewalOlderLocationKernel
  infer_instance

theorem renewalOlderLocationKernel_adapted {n:ℕ}(r:Fin (n+1)→ℝ)(hr:∀j,0<r j)
    (κ:Kernel (RenewalFamily n) (ℝ×ℝ))[IsFiniteKernel κ]
    {G:Set ℝ}(hG:MeasurableSet G)(x₀:ℝ)
    (hT:∀t,Measurable[renewalFamilyFiltration (fun j:Fin n=>r j.castSucc)
      (fun j=>hr j.castSucc) t] (fun w=>κ.fst w (Iic t)))
    (hQ:∀q:ℚ,∀t,Measurable[renewalFamilyFiltration (fun j:Fin n=>r j.castSucc)
      (fun j=>hr j.castSucc) t] (fun w=>renewalLocationRestricted κ q w (Iic t))):
    renewalInputLawAdapted r hr (renewalOlderLocationKernel κ G x₀):=by
  intro t
  unfold renewalOlderLocationKernel
  simp_rw [Kernel.comap_apply]
  exact (adaptedGroupLocation_past (renewalFamilyFiltration (fun j:Fin n=>r j.castSucc)
    (fun j=>hr j.castSucc)) κ hG x₀ hT hQ t).comp (renewalForgetNewest_commonPast r hr t)

theorem renewalOlderLocationKernel_independent {n:ℕ}(κ:Kernel (RenewalFamily n) (ℝ×ℝ))[IsFiniteKernel κ]
    (G:Set ℝ)(x₀:ℝ):renewalNewestIndependent (fun v=>renewalOlderLocationKernel κ G x₀ v):=by
  intro w w' t h
  have he:renewalForgetNewest w=renewalForgetNewest w':=
    funext (fun j=>h j.castSucc j.castSucc_ne_last)
  simp [renewalOlderLocationKernel,Kernel.comap_apply,he]

/-- Any actual measurable input scalar transformation preserving
zero preserves all the source Lemma9 density hypotheses. Use
powers at the source interpolation step. -/
theorem renewalInput_transform {n:ℕ}(r:Fin (n+1)→ℝ)(hr:∀j,0<r j)
    (f:RenewalIncomingParam n→ℝ≥0∞)(hf:Measurable f)
    (hfPast:renewalInputDensityAdapted r hr f)(hfInd:renewalNewestIndependent f)
    (hOlder:∀w t i,i.val<n→ renewalActualOpenAt (t/r i) (w i)→ f (w,t)=0)
    (F:ℝ≥0∞→ℝ≥0∞)(hF:Measurable F)(hF0:F 0=0):
    Measurable (F∘f)∧renewalInputDensityAdapted r hr (F∘f)∧
      renewalNewestIndependent (F∘f)∧
      (∀w t i,i.val<n→ renewalActualOpenAt (t/r i) (w i)→(F∘f) (w,t)=0):=
  ⟨hF.comp hf,fun t=>hF.comp (hfPast t),
    fun w w' t h=>congrArg F (hfInd w w' t h),
    fun w t i hi ho=>by change F (f (w,t))=0;rw [hOlder w t i hi ho,hF0]⟩


/-- The actual closed-support density modification preserves the
whole source time marginal on every good environment (AC and
actual previous hit supported where all older are closed). -/
theorem renewalOlderInputDensity_law {n:ℕ}(r:Fin (n+1)→ℝ)
    (κ:Kernel (RenewalFamily n) (ℝ×ℝ))[IsFiniteKernel κ](w:RenewalFamily (n+1))
    (hν:(κ (renewalForgetNewest w)).fst≪(volume:Measure ℝ))
    (hSupp:∀ᵐt∂(κ (renewalForgetNewest w)).fst,renewalOlderAllClosed r (w,t)):
    volume.withDensity (fun t=>renewalOlderInputDensity r κ (w,t))=
      (κ (renewalForgetNewest w)).fst:=by
  let ν:Measure ℝ:=(κ (renewalForgetNewest w)).fst
  let A:Set ℝ:={t|renewalOlderAllClosed r (w,t)}
  have hA:MeasurableSet A:=(measurable_const.prodMk measurable_id) (renewalOlderAllClosed_measurable r)
  have hFull:(volume:Measure ℝ).withDensity (renewalLeftDensity ν)=ν:=by
    rw [withDensity_congr_ae (renewalLeftDensity_ae_rnDeriv ν hν),
      Measure.withDensity_rnDeriv_eq _ _ hν]
  change volume.withDensity (A.indicator (renewalLeftDensity ν))=ν
  rw [withDensity_indicator hA,←restrict_withDensity hA,hFull,
    Measure.restrict_eq_self_of_ae_mem hSupp]

/-- The entire genuine joint previous hit law is restored by
Lebesgue incoming time weighted by the actual causal left density,
one independent uniform, and literal retracted sample from the
past-adapted conditional location kernel. This is true on each
good older environment, no arbitrary future-selected version. -/
theorem renewalOlderInput_joint_law {n:ℕ}(r:Fin (n+1)→ℝ)
    (κ:Kernel (RenewalFamily n) (ℝ×ℝ))[IsFiniteKernel κ](w:RenewalFamily (n+1))
    (hν:(κ (renewalForgetNewest w)).fst≪(volume:Measure ℝ))
    (hSupp:∀ᵐt∂(κ (renewalForgetNewest w)).fst,renewalOlderAllClosed r (w,t))
    {G:Set ℝ}(hG:MeasurableSet G){x₀:ℝ}(hx₀:x₀∈G)
    (hκ:κ (renewalForgetNewest w) (univ×ˢ Gᶜ)=0):
    letI:IsMarkovKernel (renewalOlderLocationKernel κ G x₀):=
      renewalOlderLocationKernel_markov κ G hG x₀
    Measure.map (fun v:ℝ×ℝ=>(v.1,renewalKernelGroupQuantile
        (renewalOlderLocationKernel κ G x₀) G x₀ ((w,v.1),v.2)))
      ((volume.withDensity (fun t=>renewalOlderInputDensity r κ (w,t))).prod renewalUnitUniform)=
      κ (renewalForgetNewest w):=by
  letI:IsMarkovKernel (renewalOlderLocationKernel κ G x₀):=
    renewalOlderLocationKernel_markov κ G hG x₀
  letI:IsMarkovKernel (renewalGroupLocation κ G x₀):=renewalGroupLocation_markov κ G hG x₀
  let g:=renewalForgetNewest w
  let K:=renewalOlderLocationKernel κ G x₀
  let Q:ℝ×ℝ→ℝ×ℝ:=fun v=>(v.1,renewalKernelGroupQuantile K G x₀ ((w,v.1),v.2))
  have hQ:Measurable Q:=measurable_fst.prodMk
    ((renewalKernelGroupQuantile_measurable K hG x₀).comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
  have hEq:∀t,K (w,t)=renewalGroupLocation κ G x₀ (g,t):=by
    intro t;simp [K,g,renewalOlderLocationKernel,Kernel.comap_apply]
  have hS:∀t,K (w,t) Gᶜ=0:=by
    intro t
    rw [hEq,measure_compl hG (by finiteness),renewalGroupLocation_support κ hG hx₀,
      measure_univ,tsub_self]
  have hTime:=renewalOlderInputDensity_law r κ w hν hSupp
  change Measure.map Q ((volume.withDensity (fun t=>renewalOlderInputDensity r κ (w,t))).prod
    renewalUnitUniform)=κ g
  rw [hTime]
  refine Eq.trans ?_ (renewalGroupLocation_disintegrates_at κ g hν hG x₀ hκ)
  ext A hA
  rw [Measure.map_apply hQ hA,Measure.prod_apply (hQ hA),Kernel.compProd_apply hA,
    renewalTimeMarginal_apply]
  apply lintegral_congr
  intro t
  let Y:ℝ→ℝ:=fun u=>renewalKernelGroupQuantile K G x₀ ((w,t),u)
  have hY:Measurable Y:=(renewalKernelGroupQuantile_measurable K hG x₀).comp
    (measurable_const.prodMk measurable_id)
  have hB:MeasurableSet (Prod.mk t ⁻¹' A):=(measurable_const.prodMk measurable_id) hA
  have H:=congrArg (fun ν:Measure ℝ=>ν (Prod.mk t ⁻¹' A))
    (renewalKernelGroupQuantile_law K hG x₀ (w,t) (hS t))
  rw [Measure.map_apply hY hB,hEq] at H
  exact H

end Caloric.Actual
