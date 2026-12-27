import Caloric.ActualRenewalPastDensity
import Mathlib.Probability.Kernel.Disintegration.CondCDF

/-! Actual finite time/location hit kernel. We construct a genuine
conditional probability of the location from left time densities,
not an arbitrary future-dependent disintegration version. Every
rational half-line is treated simultaneously by countability. The
right-continuous completion is a Borel function of these ratios,
including its default at exceptional inputs. Source-only pending
kernel check. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 700000

variable {W:Type*}[MeasurableSpace W]

def renewalLocationRestricted (κ:Kernel W (ℝ×ℝ))(q:ℚ):Kernel W ℝ:=
  (κ.restrict (MeasurableSet.univ.prod
    (measurableSet_Iic : MeasurableSet (Iic (q:ℝ))))).fst

instance (κ:Kernel W (ℝ×ℝ))[IsFiniteKernel κ](q:ℚ):
    IsFiniteKernel (renewalLocationRestricted κ q):=by
  unfold renewalLocationRestricted;infer_instance

theorem renewalLocationRestricted_apply (κ:Kernel W (ℝ×ℝ))(q:ℚ)(w:W):
    renewalLocationRestricted κ q w=(κ w).IicSnd (q:ℝ):=by
  rw [renewalLocationRestricted,Kernel.fst_apply,Kernel.restrict_apply]
  rfl

theorem renewalTimeMarginal_apply (κ:Kernel W (ℝ×ℝ))(w:W):
    κ.fst w=(κ w).fst:=Kernel.fst_apply _ _

def renewalRatLocationCDF (κ:Kernel W (ℝ×ℝ))(v:W×ℝ)(q:ℚ):ℝ:=
  (renewalLeftDensity (renewalLocationRestricted κ q v.1) v.2 /
    renewalLeftDensity (κ.fst v.1) v.2).toReal

theorem renewalRatLocationCDF_measurable (κ:Kernel W (ℝ×ℝ))[IsFiniteKernel κ]:
    Measurable (renewalRatLocationCDF κ):=by
  rw [measurable_pi_iff]
  intro q
  exact ((renewalKernel_leftDensity_measurable (renewalLocationRestricted κ q)).div
    (renewalKernel_leftDensity_measurable κ.fst)).ennreal_toReal

/-- The actual rational conditional law from the left quotients
equals the canonical RN ratio almost everywhere under the time
marginal. The denominator is neither zero nor infinite there. -/
theorem renewalRatLocationCDF_ae_preCDF (κ:Kernel W (ℝ×ℝ))[IsFiniteKernel κ]
    (w:W)(hν:(κ w).fst≪(volume:Measure ℝ))(q:ℚ):
    (fun t=>renewalRatLocationCDF κ (w,t) q)=ᵐ[(κ w).fst]
      (fun t=>(preCDF (κ w) q t).toReal):=by
  let ρ:=κ w
  let ν:=ρ.fst
  let νq:=ρ.IicSnd (q:ℝ)
  letI:IsFiniteMeasure νq:=Measure.IsFiniteMeasure.IicSnd _
  have hq:νq≪ν:=ρ.IicSnd_ac_fst _
  have hqvol:νq≪(volume:Measure ℝ):=hq.trans hν
  have h1:=hν.ae_le (renewalLeftDensity_ae_rnDeriv νq hqvol)
  have h2:=hν.ae_le (renewalLeftDensity_ae_rnDeriv ν hν)
  have hmul:=hν.ae_le (Measure.rnDeriv_mul_rnDeriv (κ:=volume) hq)
  have hpos:=Measure.rnDeriv_pos hν
  have hfinite:=hν.ae_le (Measure.rnDeriv_ne_top ν volume)
  filter_upwards [h1,h2,hmul,hpos,hfinite] with t ht1 ht2 htm htp htf
  unfold renewalRatLocationCDF
  rw [renewalLocationRestricted_apply,renewalTimeMarginal_apply]
  change (renewalLeftDensity νq t / renewalLeftDensity ν t).toReal =
    (νq.rnDeriv ν t).toReal
  rw [ht1,ht2,←show νq.rnDeriv ν t * ν.rnDeriv volume t=νq.rnDeriv volume t from htm,
    ENNReal.mul_div_cancel_right htp.ne' htf]

/-- A version of the conditional CDF that is Borel in the actual
environment, and has the exact source disintegration law. No
assumed disintegration identity. -/
theorem renewalRatLocationCDF_isCDF (κ:Kernel W (ℝ×ℝ))[IsFiniteKernel κ]
    (hν:∀w,(κ w).fst≪(volume:Measure ℝ)):
    IsRatCondKernelCDF (renewalRatLocationCDF κ) κ κ.fst:=by
  refine ⟨renewalRatLocationCDF_measurable κ,?_,?_,?_⟩
  · intro w
    rw [renewalTimeMarginal_apply]
    have h:= (isRatCondKernelCDF_preCDF (κ w)).isRatStieltjesPoint_ae ()
    change ∀ᵐt∂(κ w).fst,IsRatStieltjesPoint
      (fun (p:Unit×ℝ) r=>(preCDF (κ w) r p.2).toReal) ((),t) at h
    have hEq:∀ᵐt∂(κ w).fst,∀q,
        renewalRatLocationCDF κ (w,t) q=(preCDF (κ w) q t).toReal:=by
      rw [ae_all_iff]
      exact fun q=>renewalRatLocationCDF_ae_preCDF κ w (hν w) q
    filter_upwards [h,hEq] with t ht hE
    have he:(renewalRatLocationCDF κ (w,t))=(fun r=>(preCDF (κ w) r t).toReal):=
      funext hE
    exact ⟨by simpa only [he] using ht.mono,
      by simpa only [he] using ht.tendsto_atTop_one,
      by simpa only [he] using ht.tendsto_atBot_zero,
      by simpa only [he] using ht.iInf_rat_gt_eq⟩
  · intro w q
    rw [renewalTimeMarginal_apply,integrable_congr (renewalRatLocationCDF_ae_preCDF κ w (hν w) q)]
    exact integrable_preCDF _ _
  · intro w s hs q
    rw [renewalTimeMarginal_apply]
    calc
      (∫ t in s,renewalRatLocationCDF κ (w,t) q ∂(κ w).fst)=
          ∫ t in s,(preCDF (κ w) q t).toReal ∂(κ w).fst:=
            setIntegral_congr_ae hs (by
              filter_upwards [renewalRatLocationCDF_ae_preCDF κ w (hν w) q]
                with t ht using fun _=>ht)
      _=((κ w).IicSnd (q:ℝ)).real s:=setIntegral_preCDF_fst _ _ hs
      _=(κ w).real (s×ˢ Iic (q:ℝ)):=by
        simp only [measureReal_def,Measure.IicSnd_apply _ _ hs]

def renewalCondLocationCDF (κ:Kernel W (ℝ×ℝ))[IsFiniteKernel κ]:W×ℝ→ StieltjesFunction ℝ:=
  stieltjesOfMeasurableRat (renewalRatLocationCDF κ) (renewalRatLocationCDF_measurable κ)

def renewalCondLocation (κ:Kernel W (ℝ×ℝ))[IsFiniteKernel κ]:Kernel (W×ℝ) ℝ where
  toFun v:=(renewalCondLocationCDF κ v).measure
  measurable':=measurable_measure_stieltjesOfMeasurableRat
    (renewalRatLocationCDF_measurable κ)

instance (κ:Kernel W (ℝ×ℝ))[IsFiniteKernel κ]:IsMarkovKernel (renewalCondLocation κ):=
  ⟨fun v=>instIsProbabilityMeasure_stieltjesOfMeasurableRat
    (renewalRatLocationCDF_measurable κ) v⟩

/-- Genuine disintegration closure. Every conditional distribution
is a probability measure, even at null/inconsistent inputs. -/
theorem renewalCondLocation_disintegrates (κ:Kernel W (ℝ×ℝ))[IsFiniteKernel κ]
    (hν:∀w,(κ w).fst≪(volume:Measure ℝ)):
    κ.fst ⊗ₖ renewalCondLocation κ=κ:=by
  exact compProd_toKernel (isCondKernelCDF_stieltjesOfMeasurableRat
    (renewalRatLocationCDF_isCDF κ hν))

/-- The full Stieltjes law depends pointwise only on its sequence of
rational ratios. This algebraic identity allows us to change the
source σ-algebra, rather than selecting a new a.e. conditional law
after looking at the future. -/
theorem renewalStieltjes_through_id {V:Type*}[MeasurableSpace V]
    (f:V→ℚ→ℝ)(hf:Measurable f)(v:V):
    stieltjesOfMeasurableRat f hf v =
      stieltjesOfMeasurableRat (id:(ℚ→ℝ)→(ℚ→ℝ)) measurable_id (f v):=by
  have H: IsRatStieltjesPoint f v ↔
      IsRatStieltjesPoint (id:(ℚ→ℝ)→(ℚ→ℝ)) (f v):=by
    constructor <;> intro h <;> exact ⟨h.mono,h.tendsto_atTop_one,h.tendsto_atBot_zero,h.iInf_rat_gt_eq⟩
  ext x
  rw [←StieltjesFunction.iInf_rat_gt_eq,←StieltjesFunction.iInf_rat_gt_eq]
  congr 1
  funext r
  rw [stieltjesOfMeasurableRat_eq,stieltjesOfMeasurableRat_eq]
  unfold toRatCDF
  rw [H]
  rfl

/-- At a deterministic time, the chosen location kernel can be
read using precisely the same older-clock historical σ-algebra
as its input density. The time and rational spatial CDF premises
are measurable statements about actual stopping events. -/
theorem adaptedCondLocation_past (ℱ:Filtration ℝ (inferInstance:MeasurableSpace W))(κ:Kernel W (ℝ×ℝ))[IsFiniteKernel κ]
    (hT:∀t,Measurable[ℱ t]
      (fun w=>κ.fst w (Iic t)))
    (hQ:∀q:ℚ,∀t,Measurable[ℱ t]
      (fun w=>renewalLocationRestricted κ q w (Iic t)))(t:ℝ):
    Measurable[ℱ t] (fun w=>renewalCondLocation κ (w,t)):=by
  have hQd:∀q:ℚ,Measurable[ℱ t] (fun w=>renewalLeftDensity (renewalLocationRestricted κ q w) t):=
    fun q=>adaptedKernel_leftDensity ℱ (renewalLocationRestricted κ q) (hQ q) t
  have hTd:Measurable[ℱ t] (fun w=>renewalLeftDensity (κ.fst w) t):=
    adaptedKernel_leftDensity ℱ κ.fst hT t
  have hRat: Measurable[ℱ t] (fun w=>renewalRatLocationCDF κ (w,t)):=by
    letI : MeasurableSpace W := ℱ t
    apply measurable_pi_iff.mpr
    intro q
    exact ((hQd q).div hTd).ennreal_toReal
  have hM:Measurable (fun f:ℚ→ℝ=>
      (stieltjesOfMeasurableRat (id:(ℚ→ℝ)→(ℚ→ℝ)) measurable_id f).measure):=
    measurable_measure_stieltjesOfMeasurableRat measurable_id
  have hEq:(fun w=>renewalCondLocation κ (w,t))=(fun w=>
      (stieltjesOfMeasurableRat (id:(ℚ→ℝ)→(ℚ→ℝ)) measurable_id
        (renewalRatLocationCDF κ (w,t))).measure):=by
    funext w
    change (stieltjesOfMeasurableRat (renewalRatLocationCDF κ)
      (renewalRatLocationCDF_measurable κ) (w,t)).measure=_
    exact congrArg (fun F:StieltjesFunction ℝ=>F.measure)
      (renewalStieltjes_through_id (renewalRatLocationCDF κ)
        (renewalRatLocationCDF_measurable κ) (w,t))
  rw [hEq]
  exact hM.comp hRat


/-- Actual single older accepted-clock specialization. More generally
the receiver works for the simultaneous past σ-algebra of all
older clocks, not just each coordinate separately. -/
theorem renewalCondLocation_past (κ:Kernel RenewalPhase (ℝ×ℝ))[IsFiniteKernel κ]
    (hT:∀t,Measurable[renewalPastFiltration t]
      (fun w=>κ.fst w (Iic t)))
    (hQ:∀q:ℚ,∀t,Measurable[renewalPastFiltration t]
      (fun w=>renewalLocationRestricted κ q w (Iic t)))(t:ℝ):
    Measurable[renewalPastFiltration t] (fun w=>renewalCondLocation κ (w,t)):=
  adaptedCondLocation_past renewalPastFiltration κ hT hQ t

end Caloric.Actual
