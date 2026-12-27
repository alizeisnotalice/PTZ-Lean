import Caloric.ActualRenewalFixedAnalyticTail
import Caloric.ActualFiberJointRowColumn

/-! Exact full projected physical live-tail joint integral equals
the primary normalized analytic L7 joint integral averaged over
the actual independent discarded prefix. True count labels and
newest output phase are retained; input newest is projected out.
The common physical time Jacobian is exactly d. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 2200000


/-- Pull a positive finite scalar through two actual nested
integrals, where the normalized integrand's measurability is
inherited by division from the original one. -/
lemma actual_scaled_nested_lintegral {A B:Type*}[MeasurableSpace A][MeasurableSpace B]
    (μ:Measure A)(ν:Measure B)[SFinite ν]
    (d:ℝ≥0∞)(hd:d≠0)(hdF:d≠⊤)
    (f g:A×B→ℝ≥0∞)(hf:Measurable f)(h:∀v,f v=d*g v):
    (∫⁻a,∫⁻b,f (a,b)∂ν∂μ)=d*(∫⁻a,∫⁻b,g (a,b)∂ν∂μ):=by
  have he:(fun v=>d⁻¹*f v)=g:=by
    funext v
    rw [h v,←mul_assoc,ENNReal.inv_mul_cancel hd hdF,one_mul]
  have hg:Measurable g:=he ▸ measurable_const.mul hf
  have hInner(a:A):(∫⁻b,f (a,b)∂ν)=d*(∫⁻b,g (a,b)∂ν):=by
    simp_rw [h]
    exact lintegral_const_mul _ (hg.comp (measurable_const.prodMk measurable_id))
  simp_rw [hInner]
  exact lintegral_const_mul _ hg.lintegral_prod_right'

lemma renewalFullClock_nested_lintegral {n m:ℕ}(hm:m≤n)
    (F:RenewalFamily (n+1)→ℝ≥0∞)(hF:Measurable F):
    (∫⁻w,F w∂renewalEnvironment (n+1))=
      ∫⁻p,∫⁻g,∫⁻w,F (renewalNormalizedFullClock hm p g w)
        ∂renewalClockMeasure∂renewalEnvironment (n-m)∂renewalEnvironment m:=by
  let Q:RenewalFamily m×(RenewalFamily (n-m)×RenewalPhase)→ℝ≥0∞:=
    fun v=>F (renewalNormalizedFullClock hm v.1 v.2.1 v.2.2)
  have hM:=renewalFullClock_product_measurePreserving hm
  have hQ:Measurable Q:=hF.comp hM.measurable
  rw [←hM.map_eq,lintegral_map hF hM.measurable]
  change (∫⁻v,Q v∂(renewalEnvironment m).prod ((renewalEnvironment (n-m)).prod renewalClockMeasure))=_
  rw [lintegral_prod _ hQ.aemeasurable]
  apply lintegral_congr
  intro p
  have hFix:Measurable (fun v:RenewalFamily (n-m)×RenewalPhase=>(p,v)):=measurable_const.prodMk measurable_id
  exact lintegral_prod _ (hQ.comp hFix).aemeasurable

lemma actual_nested_measurable {A B C:Type*}[MeasurableSpace A][MeasurableSpace B][MeasurableSpace C]
    (μ:Measure B)[SFinite μ](ν:Measure C)[SFinite ν]
    (F:A×(B×C)→ℝ≥0∞)(hF:Measurable F):
    Measurable (fun a=>∫⁻b,∫⁻c,F (a,b,c)∂ν∂μ):=by
  have hP:Measurable (fun a=>∫⁻v,F (a,v)∂μ.prod ν):=hF.lintegral_prod_right'
  have he:(fun a=>∫⁻v,F (a,v)∂μ.prod ν)=(fun a=>∫⁻b,∫⁻c,F (a,b,c)∂ν∂μ):=by
    funext a
    have hFix:Measurable (fun v:B×C=>(a,v)):=measurable_const.prodMk measurable_id
    exact lintegral_prod _ (hF.comp hFix).aemeasurable
  rwa [he] at hP

/-- Generic integration receiver for actual prefix sections.
No dependence on their probabilistic implementation. -/
lemma actual_prefix_section_receiver {P G W I:Type*}
    [MeasurableSpace P][MeasurableSpace G][MeasurableSpace W][MeasurableSpace I]
    [Countable I][MeasurableSingletonClass I]
    (μ:Measure P)(ν:Measure G)[SFinite ν](τ:Measure W)[SFinite τ]
    (d:ℝ≥0∞)(hd:d≠0)(hdF:d≠⊤)
    (F:P×(G×W)→ℝ≥0∞)(hF:Measurable F)
    (N:P→G→W→I→ℝ≥0∞)(T:P→ℝ≥0∞)
    (hS:∀p g w,F (p,g,w)=d*(∫⁻i,N p g w i∂(Measure.count:Measure I)))
    (hT:∀p,T p=∫⁻g,∫⁻w,∫⁻i,N p g w i∂(Measure.count:Measure I)∂τ∂ν):
    (∫⁻p,∫⁻g,∫⁻w,F (p,g,w)∂τ∂ν∂μ)=d*∫⁻p,T p∂μ:=by
  let A:P→ℝ≥0∞:=fun p=>∫⁻g,∫⁻w,F (p,g,w)∂τ∂ν
  have hA:Measurable A:=actual_nested_measurable ν τ F hF
  have hEq(p:P):A p=d*T p:=by
    let f:G×W→ℝ≥0∞:=fun v=>F (p,v)
    let g:G×W→ℝ≥0∞:=fun v=>∫⁻i,N p v.1 v.2 i∂(Measure.count:Measure I)
    have hFix:Measurable (fun v:G×W=>(p,v)):=measurable_const.prodMk measurable_id
    have hf:Measurable f:=hF.comp hFix
    have hfg(v:G×W):f v=d*g v:=hS p v.1 v.2
    change (∫⁻x,∫⁻w,f (x,w)∂τ∂ν)=_
    rw [hT]
    exact actual_scaled_nested_lintegral ν τ d hd hdF f g hf hfg
  have he:(fun p=>d⁻¹*A p)=T:=by
    funext p
    rw [hEq,←mul_assoc,ENNReal.inv_mul_cancel hd hdF,one_mul]
  have hMeas:Measurable T:=he ▸ measurable_const.mul hA
  change (∫⁻p,A p∂μ)=_
  simp_rw [hEq]
  exact lintegral_const_mul _ hMeas

/-- The precise aggregate live tail with analytic old-only input
record and true full physical output clock/time/label. -/
def renewalProjectedAggregateLiveTail {n B k:ℕ}(a:ℝ≥0)(ρ:ℝ)
    (K:CantorLabel k→Kernel (RenewalIncomingParam n) ℝ)
    (C:Set (Spatial 1))(x₀:CantorLabel k→ℝ)(m:ℕ):=
  actualJointInputMap
    (renewalAggregateJointLiveTail (B:=B) a K C x₀ m
      (renewalAnalyticPhysicalReport (k:=k) ρ (renewalYoungestLength B a n)))
    renewalOldInputRecord

theorem renewalProjectedAggregateLiveTail_normalized_integral {n m B k:ℕ}
    (hm:m≤n)(hB:0<B){a:ℝ≥0}(ha:0<a){ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3)
    (K:CantorLabel k→Kernel (RenewalIncomingParam n) ℝ)[∀i,IsMarkovKernel (K i)]
    (hK:∀i,renewalNewestIndependent (fun v=>K i v))
    {C:Set (Spatial 1)}(hC:IsClosed C)
    (hCarrier:renewalNormalizedCarrier (renewalYoungestLength B a n) C=actualRescaledCantor ρ k)
    (x₀:CantorLabel k→ℝ)(w₀:RenewalPhase)
    (H:(RenewalFamily (n+1)×(ℝ×CantorLabel k))×(RenewalOldInput n×CantorLabel k)→ℝ≥0∞)
    (hH:Measurable H):
    let d:=renewalYoungestLength B a n
    (∫⁻z,H z∂renewalProjectedAggregateLiveTail (B:=B) a ρ K C x₀ m)=
      (d:ℝ≥0∞)*∫⁻p,∫⁻z,H (renewalNormalizedOutMap hm d p z.1,renewalNormalizedOldMap hm d p z.2)
        ∂actualListJointTransport B ρ (renewalNormalizedLabelInput hm d K C x₀ p w₀)
        ∂renewalEnvironment m:=by
  intro d
  let L:=renewalAnalyticPhysicalReport (n:=n) (k:=k) ρ d
  have hL:Measurable L:=renewalAnalyticPhysicalReport_measurable hρ hρ3 d
  let H':(RenewalFamily (n+1)×(ℝ×CantorLabel k))×(RenewalIncomingParam n×CantorLabel k)→ℝ≥0∞:=
    fun v=>H (v.1,renewalOldInputRecord v.2)
  have hH':Measurable H':=hH.comp (measurable_fst.prodMk (renewalOldInputRecord_measurable.comp measurable_snd))
  let J(i:CantorLabel k):RenewalIncomingParam n→RenewalIncomingParam n×CantorLabel k:=fun v=>(v,i)
  have hJ(i:CantorLabel k):Measurable (J i):=measurable_id.prodMk measurable_const
  let F(i:CantorLabel k)(w:RenewalFamily (n+1)):ℝ≥0∞:=
    ∫⁻v,H (L (w,renewalPhysicalToReleaseState v.1),renewalOldInputRecord ((w,v.2),i))
      ∂actualPhysicalJointHit (renewalTailDomain_open B a w hC m)
        (volume.restrict (renewalFixedOpenTime B a w)) (renewalFixedSpatialKernel (K i) C (x₀ i) w)
  have hF(i:CantorLabel k):Measurable (F i):=
    renewalActualJointLiveTail_integrand_measurable hB ha (K i) hC (x₀ i) m L (J i) hL (hJ i) H' hH'
  let Fsum(w:RenewalFamily (n+1)):ℝ≥0∞:=∑'i,F i w
  have hFsum:Measurable Fsum:=Measurable.tsum hF
  let G(p:RenewalFamily m)(g:RenewalFamily (n-m))(w:RenewalPhase):RenewalFamily (n+1):=
    renewalNormalizedFullClock hm p g w
  have hGfull:Measurable (fun v:RenewalFamily m×(RenewalFamily (n-m)×RenewalPhase)=>G v.1 v.2.1 v.2.2):=
    (renewalFullClock_product_measurePreserving hm).measurable
  have hFullMeas:Measurable (fun v:RenewalFamily m×(RenewalFamily (n-m)×RenewalPhase)=>Fsum (G v.1 v.2.1 v.2.2)):=hFsum.comp hGfull
  let Q(p:RenewalFamily m)(v:RenewalNormalizedOut n m (CantorLabel k)×
      RenewalNormalizedOld n m (CantorLabel k)):ℝ≥0∞:=
    H (renewalNormalizedOutMap hm d p v.1,renewalNormalizedOldMap hm d p v.2)
  have hQ(p:RenewalFamily m):Measurable (Q p):=
    hH.comp (((renewalNormalizedOutMap_measurable hm d).comp
      (measurable_const.prodMk measurable_fst)).prodMk
      ((renewalNormalizedOldMap_measurable hm d).comp
        (measurable_const.prodMk measurable_snd)))
  have hd:=renewalYoungestLength_pos hB ha n
  have hd0:(d:ℝ≥0∞)≠0:=by exact_mod_cast hd.ne'
  have hdF:(d:ℝ≥0∞)≠⊤:=ENNReal.coe_ne_top
  have hFull:(∫⁻z,H z∂renewalProjectedAggregateLiveTail (B:=B) a ρ K C x₀ m)=
      ∫⁻p,∫⁻g,∫⁻w,Fsum (G p g w)∂renewalClockMeasure∂renewalEnvironment (n-m)∂renewalEnvironment m:=by
    unfold renewalProjectedAggregateLiveTail actualJointInputMap
    have hProj:Measurable (fun v:(RenewalFamily (n+1)×(ℝ×CantorLabel k))×(RenewalIncomingParam n×CantorLabel k)=>(v.1,renewalOldInputRecord v.2)):=
      measurable_fst.prodMk (renewalOldInputRecord_measurable.comp measurable_snd)
    rw [lintegral_map hH hProj]
    change (∫⁻z,H' z∂renewalAggregateJointLiveTail (B:=B) a K C x₀ m L)=_
    unfold renewalAggregateJointLiveTail
    rw [lintegral_sum_measure]
    have hEach(i:CantorLabel k):
        (∫⁻z,H' z∂renewalActualJointLiveTail (B:=B) a (K i) C (x₀ i) m L (J i))=
          ∫⁻w,F i w∂renewalEnvironment (n+1):=
      renewalActualJointLiveTail_integral hB ha (K i) hC (x₀ i) m L (J i) hL (hJ i) H' hH'
    change (∑'i:CantorLabel k,∫⁻z,H' z∂renewalActualJointLiveTail (B:=B) a (K i) C (x₀ i) m L (J i))=_
    rw [show (∑'i:CantorLabel k,∫⁻z,H' z∂renewalActualJointLiveTail (B:=B) a (K i) C (x₀ i) m L (J i))=
      (∑'i:CantorLabel k,∫⁻w,F i w∂renewalEnvironment (n+1)) from congrArg tsum (funext hEach)]
    rw [←lintegral_tsum (fun i=>(hF i).aemeasurable)]
    change (∫⁻w,Fsum w∂renewalEnvironment (n+1))=_
    exact renewalFullClock_nested_lintegral hm Fsum hFsum
  -- Each retained realization has the exact normalized output-
  -- input test integral. It is Borel by the original physical
  -- integral and division by the fixed positive finite d.
  let N(p:RenewalFamily m)(g:RenewalFamily (n-m))(w:RenewalPhase)(i:CantorLabel k):ℝ≥0∞:=
    ∫⁻v,H (renewalNormalizedOutMap hm d p ((g,w),timeValue v.1.2,actualSpatialLabel ρ v.1.1),
      renewalNormalizedOldMap hm d p (g,v.2,i))
      ∂actualPhysicalJointHit
        (actualListDomain_open (actualRescaledCantor_compact (k:=k) hρ (by linarith)).isClosed
          (normalizedListLength B (n-m+1)) (normalizedListOnset B (n-m+1)) (listPhaseAssembly (g,w)))
      (volume.restrict (renewalUnitOpenTime w))
      (listFixedLocation (renewalNormalizedLabelInput hm d K C x₀ p w₀) g i)
  have hPoint(p:RenewalFamily m)(g:RenewalFamily (n-m))(w:RenewalPhase)(i:CantorLabel k):
      F i (G p g w)=(d:ℝ≥0∞)*N p g w i:=
    renewalFixedAnalyticTail_integral hm hB ha hρ hρ3 K hK hC hCarrier x₀ p g w w₀ i H hH
  have hSum(p:RenewalFamily m)(g:RenewalFamily (n-m))(w:RenewalPhase):
      Fsum (G p g w)=(d:ℝ≥0∞)*∫⁻i,N p g w i∂(Measure.count:Measure (CantorLabel k)):=by
    unfold Fsum
    rw [lintegral_count]
    simp_rw [hPoint]
    rw [ENNReal.tsum_mul_left]
  let T(p:RenewalFamily m):ℝ≥0∞:=
    ∫⁻v,Q p v∂actualListJointTransport B ρ (renewalNormalizedLabelInput hm d K C x₀ p w₀)
  have hT(p:RenewalFamily m):T p=∫⁻g,∫⁻w,∫⁻i,N p g w i∂(Measure.count:Measure (CantorLabel k))
      ∂renewalClockMeasure∂renewalEnvironment (n-m):=by
    letI:IsMarkovKernel (renewalNormalizedLabelInput hm d K C x₀ p w₀):=
      renewalNormalizedLabelInput_markov hm d K hC.measurableSet x₀ p w₀
    exact actualListJointTransport_fixedPhysical_integral B hρ hρ3
      (renewalNormalizedLabelInput hm d K C x₀ p w₀) (Q p) (hQ p)
  rw [hFull]
  exact actual_prefix_section_receiver (renewalEnvironment m) (renewalEnvironment (n-m)) renewalClockMeasure
    _ hd0 hdF (fun v=>Fsum (G v.1 v.2.1 v.2.2)) hFullMeas N T hSum hT

end Caloric.Actual
