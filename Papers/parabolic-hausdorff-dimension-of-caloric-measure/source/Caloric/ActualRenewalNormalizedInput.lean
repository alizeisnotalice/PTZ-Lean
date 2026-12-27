import Caloric.ActualRenewalNormalizedLiveTail

/-! Literal causal normalized input data: retain discarded prefix
as fixed external clock realization, rebuild the entire original
clock family with a DUMMY newest phase, and prove that this
choice gives exactly the physical location law and density for
every actual newest realization. The actual first-hit operator
still uses the true newest phase. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 1000000

theorem renewalPrefixTailJoin_prefix {n m:ℕ}(hm:m≤n)
    (v:RenewalFamily m×RenewalFamily (n+1-m))(j:Fin m):
    renewalPrefixTailJoin hm v ⟨j.val,by have:=j.isLt;omega⟩=v.1 j:=by
  have he:renewalPrefixTailIndexEquiv hm (Sum.inl j)=(⟨j.val,by have:=j.isLt;omega⟩:Fin (n+1)):=by
    apply Fin.ext
    simp [renewalPrefixTailIndexEquiv,finSumFinEquiv_apply_left]
  rw [←he]
  unfold renewalPrefixTailJoin
  rw [MeasurableEquiv.trans_apply,MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

def renewalExtendActiveTail {n m:ℕ}(hm:m≤n)(g:RenewalFamily (n-m))(w:RenewalPhase):
    RenewalFamily (n+1-m):=
  fun j=>if h:j.val<n-m then g ⟨j.val,h⟩ else w

theorem renewalExtendActiveTail_measurable {n m:ℕ}(hm:m≤n):
    Measurable (fun v:RenewalFamily (n-m)×RenewalPhase=>renewalExtendActiveTail hm v.1 v.2):=by
  apply measurable_pi_iff.mpr
  intro j
  by_cases h:j.val<n-m
  · simp only [renewalExtendActiveTail,dif_pos h]
    exact (measurable_pi_apply (⟨j.val,h⟩:Fin (n-m))).comp measurable_fst
  · simpa [renewalExtendActiveTail,h] using
      (measurable_snd:Measurable (Prod.snd:RenewalFamily (n-m)×RenewalPhase→RenewalPhase))

def renewalActiveOlderTail {n m:ℕ}(hm:m≤n)(g:RenewalFamily (n+1-m)):RenewalFamily (n-m):=
  fun j=>g ⟨j.val,by have:=j.isLt;omega⟩

theorem renewalExtendActiveTail_recover {n m:ℕ}(hm:m≤n)(g:RenewalFamily (n+1-m)):
    renewalExtendActiveTail hm (renewalActiveOlderTail hm g)
      (g ⟨n-m,by omega⟩)=g:=by
  funext j
  by_cases hj:j.val<n-m
  · simp [renewalExtendActiveTail,renewalActiveOlderTail,hj]
  · have he:(⟨n-m,by omega⟩:Fin (n+1-m))=j:=by apply Fin.ext;change n-m=j.val;have:=j.isLt;omega
    simp [renewalExtendActiveTail,hj,he]

def renewalNormalizedFullClock {n m:ℕ}(hm:m≤n)
    (p:RenewalFamily m)(g:RenewalFamily (n-m))(w:RenewalPhase):RenewalFamily (n+1):=
  renewalPrefixTailJoin hm (p,renewalExtendActiveTail hm g w)

theorem renewalNormalizedFullClock_measurable {n m:ℕ}(hm:m≤n)
    (p:RenewalFamily m)(w:RenewalPhase):
    Measurable (fun g:RenewalFamily (n-m)=>renewalNormalizedFullClock hm p g w):=
  (renewalPrefixTailJoin hm).measurable.comp
    (measurable_const.prodMk ((renewalExtendActiveTail_measurable hm).comp
      (measurable_id.prodMk measurable_const)))

theorem renewalNormalizedFullClock_older {n m:ℕ}(hm:m≤n)
    (p:RenewalFamily m)(g:RenewalFamily (n-m))(w w':RenewalPhase)
    (j:Fin (n+1))(hj:j≠Fin.last n):
    renewalNormalizedFullClock hm p g w j=renewalNormalizedFullClock hm p g w' j:=by
  have hj':j.val<n:=by
    by_contra! h
    exact hj (Fin.ext (by change j.val=n;have:=j.isLt;omega))
  by_cases h:j.val<m
  · let i:Fin m:=⟨j.val,h⟩
    have he:(⟨i.val,by have:=i.isLt;omega⟩:Fin (n+1))=j:=rfl
    rw [←he,renewalNormalizedFullClock,renewalNormalizedFullClock,
      renewalPrefixTailJoin_prefix,renewalPrefixTailJoin_prefix]
  · let i:Fin (n+1-m):=⟨j.val-m,by have:=j.isLt;omega⟩
    have hi:i.val<n-m:=by dsimp [i];omega
    have he:renewalTailClockIndex i=j:=by apply Fin.ext;dsimp [renewalTailClockIndex,i];omega
    rw [←he,renewalNormalizedFullClock,renewalNormalizedFullClock,
      renewalPrefixTailJoin_tail,renewalPrefixTailJoin_tail]
    simp [renewalExtendActiveTail,hi]

theorem renewalNormalizedInput_independent {n m:ℕ}(hm:m≤n){V:Type*}
    (f:RenewalIncomingParam n→V)(hf:renewalNewestIndependent f)
    (p:RenewalFamily m)(g:RenewalFamily (n-m))(w w':RenewalPhase)(t:ℝ):
    f (renewalNormalizedFullClock hm p g w,t)=f (renewalNormalizedFullClock hm p g w',t):=
  hf _ _ t (renewalNormalizedFullClock_older hm p g w w')

/-- True normalized conditional location law on old active clocks,
time and external discarded prefix; the actual newest phase
is absent from its domain. -/
def renewalNormalizedSpatialInput {n m:ℕ}(hm:m≤n)(d:ℝ≥0)
    (K:Kernel (RenewalIncomingParam n) ℝ)(C:Set (Spatial 1))(x₀:ℝ)
    (p:RenewalFamily m)(w₀:RenewalPhase):Kernel (RenewalFamily (n-m)×ℝ) (Spatial 1):=
  (K.comap (fun v=>(renewalNormalizedFullClock hm p v.1 w₀,(d:ℝ)*v.2))
    (((renewalNormalizedFullClock_measurable hm p w₀).comp measurable_fst).prodMk
      (measurable_const.mul measurable_snd))).map
    (fun x=>(Real.sqrt (d:ℝ))⁻¹•renewalScalarPoint
      (renewalGroupRetract (renewalScalarCarrier C) x₀ x))

theorem renewalNormalizedSpatialInput_markov {n m:ℕ}(hm:m≤n)(d:ℝ≥0)
    (K:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel K]
    {C:Set (Spatial 1)}(hC:MeasurableSet C)(x₀:ℝ)(p:RenewalFamily m)(w₀:RenewalPhase):
    IsMarkovKernel (renewalNormalizedSpatialInput hm d K C x₀ p w₀):=by
  let T:RenewalFamily (n-m)×ℝ→RenewalIncomingParam n:=
    fun v=>(renewalNormalizedFullClock hm p v.1 w₀,(d:ℝ)*v.2)
  have hT:Measurable T:=((renewalNormalizedFullClock_measurable hm p w₀).comp measurable_fst).prodMk
      (measurable_const.mul measurable_snd)
  let Q:=K.comap T hT
  letI:IsMarkovKernel Q:=Kernel.IsMarkovKernel.comap K hT
  let P:ℝ→Spatial 1:=fun x=>(Real.sqrt (d:ℝ))⁻¹•renewalScalarPoint
      (renewalGroupRetract (renewalScalarCarrier C) x₀ x)
  have hP:Measurable P:=((continuous_id.const_smul ((Real.sqrt (d:ℝ))⁻¹)).measurable.comp
    renewalScalarPoint_continuous.measurable).comp
      (renewalGroupRetract_measurable (renewalScalarCarrier_measurable hC) x₀)
  exact Kernel.IsMarkovKernel.map Q hP

/-- Normalized old-domain kernel equals the normalized physical
sample law with EVERY actual newest-clock realization. -/
theorem renewalNormalizedSpatialInput_actual {n m:ℕ}(hm:m≤n)(d:ℝ≥0)
    (K:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel K]
    (hK:renewalNewestIndependent (fun v=>K v))
    {C:Set (Spatial 1)}(hC:MeasurableSet C)(x₀:ℝ)
    (p:RenewalFamily m)(g:RenewalFamily (n-m))(w₀ w:RenewalPhase)(u:ℝ):
    renewalNormalizedSpatialInput hm d K C x₀ p w₀ (g,u)=
      actualScaledLocationKernel d
        (renewalFixedSpatialKernel K C x₀ (renewalNormalizedFullClock hm p g w)) u:=by
  let R:=renewalScalarPoint∘renewalGroupRetract (renewalScalarCarrier C) x₀
  let S:Spatial 1→Spatial 1:=fun x=>(Real.sqrt (d:ℝ))⁻¹•x
  have hR:Measurable R:=renewalScalarPoint_continuous.measurable.comp
    (renewalGroupRetract_measurable (renewalScalarCarrier_measurable hC) x₀)
  have hS:Measurable S:=(continuous_id.const_smul ((Real.sqrt (d:ℝ))⁻¹)).measurable
  rw [actualScaledLocationKernel_apply,renewalFixedSpatialKernel,
    Kernel.map_apply _ hR,Kernel.comap_apply,Measure.map_map hS hR]
  unfold renewalNormalizedSpatialInput
  have hP:Measurable (fun x=>(Real.sqrt (d:ℝ))⁻¹•renewalScalarPoint
      (renewalGroupRetract (renewalScalarCarrier C) x₀ x)):=hS.comp hR
  rw [Kernel.map_apply _ hP]
  change Measure.map (S∘R) (K (renewalNormalizedFullClock hm p g w₀,(d:ℝ)*u))=
    Measure.map (S∘R) (K (renewalNormalizedFullClock hm p g w,(d:ℝ)*u))
  rw [renewalNormalizedInput_independent hm (fun v=>K v) hK p g w₀ w]

/-- Exact normalized density with time Jacobian; no dependence
on true newest phase in the input domain. -/
def renewalNormalizedInputWeight {n m:ℕ}(hm:m≤n)(d:ℝ≥0)
    (f:RenewalIncomingParam n→ℝ≥0∞)(p:RenewalFamily m)(w₀:RenewalPhase)
    (v:RenewalFamily (n-m)×ℝ):ℝ≥0∞:=
  (d:ℝ≥0∞)*f (renewalNormalizedFullClock hm p v.1 w₀,(d:ℝ)*v.2)

theorem renewalNormalizedInputWeight_measurable {n m:ℕ}(hm:m≤n)(d:ℝ≥0)
    (f:RenewalIncomingParam n→ℝ≥0∞)(hf:Measurable f)
    (p:RenewalFamily m)(w₀:RenewalPhase):
    Measurable (renewalNormalizedInputWeight hm d f p w₀):=
  measurable_const.mul (hf.comp (((renewalNormalizedFullClock_measurable hm p w₀).comp
    measurable_fst).prodMk (measurable_const.mul measurable_snd)))

theorem renewalNormalizedInputWeight_actual {n m:ℕ}(hm:m≤n)(d:ℝ≥0)
    (f:RenewalIncomingParam n→ℝ≥0∞)(hf:renewalNewestIndependent f)
    (p:RenewalFamily m)(g:RenewalFamily (n-m))(w₀ w:RenewalPhase)(u:ℝ):
    renewalNormalizedInputWeight hm d f p w₀ (g,u)=
      (d:ℝ≥0∞)*f (renewalNormalizedFullClock hm p g w,(d:ℝ)*u):=by
  unfold renewalNormalizedInputWeight
  rw [renewalNormalizedInput_independent hm f hf p g w₀ w]


/-- The normalized conditional kernel remains supported on the
correct spatial group whenever the original true conditional
law is supported there. Retraction on the full original carrier
does not lose the narrower group's support. -/
theorem renewalNormalizedSpatialInput_support {n m:ℕ}(hm:m≤n)(d:ℝ≥0)
    (K:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel K]
    {C:Set (Spatial 1)}(hC:MeasurableSet C)(x₀:ℝ)
    (p:RenewalFamily m)(w₀:RenewalPhase)
    {G:Set ℝ}(hGC:G⊆renewalScalarCarrier C)
    (hK:∀v,∀ᵐx∂K v,x∈G)
    {U:Set (Spatial 1)}(hU:MeasurableSet U)
    (hGU:∀x∈G,(Real.sqrt (d:ℝ))⁻¹•renewalScalarPoint x∈U)
    (v:RenewalFamily (n-m)×ℝ):
    ∀ᵐy∂renewalNormalizedSpatialInput hm d K C x₀ p w₀ v,y∈U:=by
  let P:ℝ→Spatial 1:=fun x=>(Real.sqrt (d:ℝ))⁻¹•renewalScalarPoint
      (renewalGroupRetract (renewalScalarCarrier C) x₀ x)
  have hP:Measurable P:=((continuous_id.const_smul ((Real.sqrt (d:ℝ))⁻¹)).measurable.comp
    renewalScalarPoint_continuous.measurable).comp
      (renewalGroupRetract_measurable (renewalScalarCarrier_measurable hC) x₀)
  unfold renewalNormalizedSpatialInput
  rw [Kernel.map_apply _ hP]
  change ∀ᵐy∂Measure.map P (K (renewalNormalizedFullClock hm p v.1 w₀,(d:ℝ)*v.2)),y∈U
  apply (ae_map_iff hP.aemeasurable hU).2
  filter_upwards [hK (renewalNormalizedFullClock hm p v.1 w₀,(d:ℝ)*v.2)] with x hx
  have hC':x∈renewalScalarCarrier C:=hGC hx
  simpa [P,renewalGroupRetract,hC'] using hGU x hx

end Caloric.Actual
