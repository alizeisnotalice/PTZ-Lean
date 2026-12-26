import R157.ActualPositiveMaskL2
namespace R157
open Set Filter MeasureTheory Function Finset
open scoped ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 1500000
variable {α E:Type*}[MeasurableSpace α][NormedAddCommGroup E][NormedSpace ℂ E]
variable {μ:Measure α}[SigmaFinite μ]

def actualFullMaskOp (P:ActualMaskData (E:=E) μ):Lp E 2 (maskMeasure μ)→L[ℂ]Lp E 2 (maskMeasure μ):=
  ∑j∈Finset.Icc 0 P.l,actualPositiveTerm P j

variable (P Q:ActualMaskData (E:=E) μ)
lemma fullMask_ae (f:Lp E 2 (maskMeasure μ)):
    actualFullMaskOp P f=ᵐ[maskMeasure μ]
      fun z=>∑j∈Finset.Icc 0 P.l,P.b j z.2 (f (maskShift P.τ j z)):=by
  unfold actualFullMaskOp
  rw [ContinuousLinearMap.sum_apply]
  have hEach:∀ᵐz∂maskMeasure μ,∀j∈Finset.Icc 0 P.l,
      actualPositiveTerm P j f z=P.b j z.2 (f (maskShift P.τ j z)):=
    (Filter.eventually_all_finset _).2 (fun j _=>actualPositiveTerm_ae P j f)
  refine (Lp.coeFn_finsetSum (Finset.Icc 0 P.l) (fun j=>actualPositiveTerm P j f)).trans ?_
  filter_upwards [hEach] with z hz
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl (fun j hj=>hz j hj)

def actualZeroMask (P:ActualMaskData (E:=E) μ):Lp E 2 (maskMeasure μ)→L[ℂ]Lp E 2 (maskMeasure μ):=
  vectorMaskOp (maskLift P 0) (maskLift_meas P 0) (P.hC 0) (maskLift_bound P 0)

lemma actual_zero_term_eq :actualPositiveTerm P 0=actualZeroMask P:=by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [actualPositiveTerm_ae P 0 f,vectorMaskOp_ae (maskLift P 0) (maskLift_meas P 0)
      (P.hC 0) (maskLift_bound P 0) f] with z h1 h2
  change actualZeroMask P f z=maskLift P 0 z (f z) at h2
  rw [h1,h2,maskLift,maskShift,Function.iterate_zero,id_eq,Nat.cast_zero,sub_zero]

/-- Actual pointwise all-positive mask factorization. The second
data set Q is the actual left-inverse-normalized masks; only
coefficientwise product equality is required. -/
theorem fullMask_factorization (hτ:Q.τ=P.τ)(hl:Q.l=P.l)
    (hm:∀j,1≤j→j≤P.l→∀x,P.b 0 x*(Q.b j x)=P.b j x):
    actualFullMaskOp P=(actualZeroMask P)*(1+actualPositiveMaskOp Q):=by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  have h0:=vectorMaskOp_ae (maskLift P 0) (maskLift_meas P 0)
    (P.hC 0) (maskLift_bound P 0) ((1+actualPositiveMaskOp Q) f)
  have hPos:=actualPositiveMaskOp_ae Q f
  have hAdd:=Lp.coeFn_add f (actualPositiveMaskOp Q f)
  have hF:=fullMask_ae P f
  filter_upwards [h0,hPos,hAdd,hF] with z h0 hPos hAdd hF
  change actualFullMaskOp P f z=actualZeroMask P (f+actualPositiveMaskOp Q f) z
  change actualZeroMask P (f+actualPositiveMaskOp Q f) z=P.b 0 z.2 ((f+actualPositiveMaskOp Q f) z) at h0
  simp only [Pi.add_apply] at hAdd
  rw [hF,h0,hAdd,hPos,positiveMaskAct,map_add,map_sum,hl,hτ]
  have hPart:Finset.Icc 0 P.l=insert 0 (Finset.Icc 1 P.l):=by ext k;simp;omega
  rw [hPart,Finset.sum_insert (by simp),maskShift,Function.iterate_zero,id_eq,Nat.cast_zero,sub_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have H:=hm j ((Finset.mem_Icc.mp hj).1) ((Finset.mem_Icc.mp hj).2) z.2
  change _ = P.b 0 z.2 (Q.b j z.2 (f (maskShift P.τ j z)))
  exact (congrArg (fun B:E→L[ℂ]E=>B (f (maskShift P.τ j z))) H).symm

theorem actualZeroMask_isUnit (c:α→E→L[ℂ]E)(hcMe:AEStronglyMeasurable c μ)
    {C:ℝ}(hC:0≤C)(hc:∀ᵐx∂μ,‖c x‖≤C)
    (hci:∀x,∀v:E,c x (P.b 0 x v)=v)
    (hic:∀x,∀v:E,P.b 0 x (c x v)=v):
    IsUnit (actualZeroMask P):=by
  let c0:ℤ×α→E→L[ℂ]E:=c∘Prod.snd
  have hMe:AEStronglyMeasurable c0 (maskMeasure μ):=hcMe.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hBd:∀ᵐz∂maskMeasure μ,‖c0 z‖≤C:=Measure.quasiMeasurePreserving_snd.ae hc
  let U:=vectorMaskOp c0 hMe hC hBd
  have hRight:actualZeroMask P*U=1:=by
    apply ContinuousLinearMap.ext
    intro f
    exact (vectorMaskOp_inverse (maskLift P 0) c0 (maskLift_meas P 0) hMe
      (P.hC 0) hC (maskLift_bound P 0) hBd
      (Eventually.of_forall (fun z=>hci z.2)) (Eventually.of_forall (fun z=>hic z.2)) f).2
  have hLeft:U*actualZeroMask P=1:=by
    apply ContinuousLinearMap.ext
    intro f
    exact (vectorMaskOp_inverse (maskLift P 0) c0 (maskLift_meas P 0) hMe
      (P.hC 0) hC (maskLift_bound P 0) hBd
      (Eventually.of_forall (fun z=>hci z.2)) (Eventually.of_forall (fun z=>hic z.2)) f).1
  exact ⟨⟨_,U,hRight,hLeft⟩,rfl⟩

/-- Literal bounded inverse of the entire actual count×torus mask
synthesis. Pointwise orbit block and zero masks imply positive
nilpotence; no spectral/abstract invertibility premise. -/
theorem actualFullMask_isUnit (hτ:Q.τ=P.τ)(hL:Q.l=P.l)
    (hm:∀j,1≤j→j≤P.l→∀x,P.b 0 x*(Q.b j x)=P.b j x)
    (c:α→E→L[ℂ]E)(hcMe:AEStronglyMeasurable c μ){C:ℝ}(hC:0≤C)
    (hc:∀ᵐx∂μ,‖c x‖≤C)(hci:∀x,∀v:E,c x (P.b 0 x v)=v)
    (hic:∀x,∀v:E,P.b 0 x (c x v)=v)
    (q:ℕ)(hl:0<Q.l)(S:Set α)(hErase:∀j,1≤j→j≤Q.l→∀x∈S,Q.b j x=0)
    (hBlock:∀x,∃s:ℕ,Q.l≤s∧s<Q.l+q∧∀ i : ℕ, s - Q.l + 1 ≤ i → i ≤ s → (Q.τ^[i]) x∈S):
    IsUnit (actualFullMaskOp P):=by
  rw [fullMask_factorization P Q hτ hL hm]
  exact (actualZeroMask_isUnit P c hcMe hC hc hci hic).mul
    (actualPositiveMask_invertible Q q hl S hErase hBlock)
end
end R157
