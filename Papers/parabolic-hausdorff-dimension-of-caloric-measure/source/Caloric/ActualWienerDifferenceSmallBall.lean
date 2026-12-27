import Caloric.ActualFullFutureIndependence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Moments.Covariance
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.Compact

/-! Positive probability of every uniform neighborhood of zero on
a finite Brownian segment. Use independent actual continuous
paths, their difference at half time (again true Wiener by
finite Gaussian laws), and a countable cover of the compact-
segment continuous-map metric space. No bridge positivity,
Cameron–Martin theorem or support assumption is imported. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real Metric
set_option maxHeartbeats 2000000

def realWienerDifference (v:RealPath×RealPath):RealPath where
  toFun t:=v.1 (t/2)-v.2 (t/2)
  continuous_toFun:=(v.1.continuous.comp (continuous_id.div_const 2)).sub
    (v.2.continuous.comp (continuous_id.div_const 2))

theorem realWienerDifference_measurable:Measurable realWienerDifference:=by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact ((ContinuousMap.measurable_eval (t/2)).comp measurable_fst).sub
    ((ContinuousMap.measurable_eval (t/2)).comp measurable_snd)

theorem realWienerDifference_gaussian:
    IsGaussianProcess (fun t v=>realWienerDifference v t) (realWienerMeasure.prod realWienerMeasure):=by
  constructor
  intro I
  let P:=realWienerMeasure
  let Q:RealPath→(I→ℝ):=fun p i=>p ((i:ℝ≥0)/2)
  have hQ:Measurable Q:=measurable_pi_iff.mpr (fun i=>ContinuousMap.measurable_eval ((i:ℝ≥0)/2))
  have hGP:IsGaussianProcess (fun t (p:RealPath)=>p (t/2)) P:=
    realWiener_brownian.toIsPreBrownianReal.isGaussianProcess.comp_right (fun t:ℝ≥0=>t/2)
  have hQG:HasGaussianLaw Q P:=hGP.hasGaussianLaw I
  have hFst:MeasurePreserving (Prod.fst:RealPath×RealPath→RealPath) (P.prod P) P:=measurePreserving_fst
  have hSnd:MeasurePreserving (Prod.snd:RealPath×RealPath→RealPath) (P.prod P) P:=measurePreserving_snd
  have h1:HasGaussianLaw (fun v:RealPath×RealPath=>Q v.1) (P.prod P):=by
    constructor
    · exact (hQ.comp measurable_fst).aemeasurable
    · change IsGaussian (Measure.map (Q∘Prod.fst) (P.prod P))
      rw [←Measure.map_map hQ measurable_fst,hFst.map_eq]
      exact hQG.isGaussian_map
  have h2:HasGaussianLaw (fun v:RealPath×RealPath=>Q v.2) (P.prod P):=by
    constructor
    · exact (hQ.comp measurable_snd).aemeasurable
    · change IsGaussian (Measure.map (Q∘Prod.snd) (P.prod P))
      rw [←Measure.map_map hQ measurable_snd,hSnd.map_eq]
      exact hQG.isGaussian_map
  exact iIndepFun.hasGaussianLaw_fun_sub h1 h2 (indepFun_prod hQ hQ)

theorem realWienerDifference_preBrownian:
    IsPreBrownianReal (fun t v=>realWienerDifference v t) (realWienerMeasure.prod realWienerMeasure):=by
  let P:=realWienerMeasure
  let Q:=P.prod P
  let B(t:ℝ≥0)(p:RealPath):ℝ:=p (t/2)
  let F(t:ℝ≥0)(v:RealPath×RealPath):ℝ:=B t v.1
  let G(t:ℝ≥0)(v:RealPath×RealPath):ℝ:=B t v.2
  let hB:=realWiener_brownian.toIsPreBrownianReal
  have hFst:MeasurePreserving (Prod.fst:RealPath×RealPath→RealPath) Q P:=measurePreserving_fst
  have hSnd:MeasurePreserving (Prod.snd:RealPath×RealPath→RealPath) Q P:=measurePreserving_snd
  have hBmem(t:ℝ≥0):MemLp (B t) 2 P:=(hB.isGaussianProcess.hasGaussianLaw_eval (t/2)).memLp_two
  have hFm(t:ℝ≥0):MemLp (F t) 2 Q:=(hBmem t).comp_measurePreserving hFst
  have hGm(t:ℝ≥0):MemLp (G t) 2 Q:=(hBmem t).comp_measurePreserving hSnd
  refine realWienerDifference_gaussian.isPreBrownianReal_of_covariance (fun t=>?_) (fun s t hst=>?_)
  · change (∫v,F t v-G t v∂Q)=0
    have hm:Measurable (B t):=ContinuousMap.measurable_eval (t/2)
    rw [integral_sub (MemLp.integrable (by norm_num) (hFm t)) (MemLp.integrable (by norm_num) (hGm t))]
    have h1:(∫v,F t v∂Q)=∫p,B t p∂P:=by
      rw [←hFst.map_eq,integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable]
    have h2:(∫v,G t v∂Q)=∫p,B t p∂P:=by
      rw [←hSnd.map_eq,integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable]
    rw [h1,h2,sub_self]
  · change cov[F s-G s,F t-G t;Q]=(s:ℝ)
    have hm(u:ℝ≥0):Measurable (B u):=ContinuousMap.measurable_eval (u/2)
    have hFF:cov[F s,F t;Q]=((s/2:ℝ≥0):ℝ):=by
      have hM(u:ℝ≥0):AEStronglyMeasurable (B u) (Q.map Prod.fst):=by
        rw [hFst.map_eq];exact (hm u).aestronglyMeasurable
      have he:=covariance_map_fun (μ:=Q) (Z:=Prod.fst) (hM s) (hM t) measurable_fst.aemeasurable
      rw [hFst.map_eq] at he
      change cov[B s,B t;P]=cov[F s,F t;Q] at he
      rw [←he]
      change cov[fun p:RealPath=>p (s/2),fun p=>p (t/2);P]=_
      rw [hB.covariance_eval,min_eq_left (by gcongr :s/2≤t/2)]
    have hGG:cov[G s,G t;Q]=((s/2:ℝ≥0):ℝ):=by
      have hM(u:ℝ≥0):AEStronglyMeasurable (B u) (Q.map Prod.snd):=by
        rw [hSnd.map_eq];exact (hm u).aestronglyMeasurable
      have he:=covariance_map_fun (μ:=Q) (Z:=Prod.snd) (hM s) (hM t) measurable_snd.aemeasurable
      rw [hSnd.map_eq] at he
      change cov[B s,B t;P]=cov[G s,G t;Q] at he
      rw [←he]
      change cov[fun p:RealPath=>p (s/2),fun p=>p (t/2);P]=_
      rw [hB.covariance_eval,min_eq_left (by gcongr :s/2≤t/2)]
    have hFG:cov[F s,G t;Q]=0:=(indepFun_prod (hm s) (hm t)).covariance_eq_zero (hFm s) (hGm t)
    have hGF:cov[G s,F t;Q]=0:=(indepFun_prod (hm t) (hm s)).symm.covariance_eq_zero (hGm s) (hFm t)
    rw [covariance_sub_sub (hFm s) (hGm s) (hFm t) (hGm t),hFF,hGG,hFG,hGF]
    push_cast
    ring

theorem realWienerDifference_law:
    Measure.map realWienerDifference (realWienerMeasure.prod realWienerMeasure)=realWienerMeasure:=by
  apply actual_realWiener_unique
  constructor
  · constructor
    intro I
    let Q:RealPath→(I→ℝ):=fun p i=>p i
    have hQ:Measurable Q:=measurable_pi_iff.mpr (fun i=>ContinuousMap.measurable_eval (i:ℝ≥0))
    refine ⟨hQ.aemeasurable,?_⟩
    change Measure.map Q (Measure.map realWienerDifference (realWienerMeasure.prod realWienerMeasure))=_
    rw [Measure.map_map hQ realWienerDifference_measurable]
    exact (realWienerDifference_preBrownian.hasLaw I).map_eq
  · exact ae_of_all _ (fun p=>p.continuous)

def actualRealSegment (T:ℝ≥0)(p:RealPath):C(Icc (0:ℝ≥0) T,ℝ):=
  ⟨fun t=>p t.val,p.continuous.comp continuous_subtype_val⟩

def actualRealHalfSegment (T:ℝ≥0)(p:RealPath):C(Icc (0:ℝ≥0) T,ℝ):=
  ⟨fun t=>p (t.val/2),p.continuous.comp (continuous_subtype_val.div_const 2)⟩

theorem actualRealSegment_measurable (T:ℝ≥0):Measurable (actualRealSegment T):=by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact ContinuousMap.measurable_eval t.val

theorem actualRealHalfSegment_measurable (T:ℝ≥0):Measurable (actualRealHalfSegment T):=by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact ContinuousMap.measurable_eval (t.val/2)

theorem actualRealWiener_smallBall (T:ℝ≥0){r:ℝ}(hr:0<r):
    letI:CompactSpace (Icc (0:ℝ≥0) T):=isCompact_iff_compactSpace.mp isCompact_Icc
    0<realWienerMeasure ((actualRealSegment T)⁻¹' ball 0 r):=by
  letI:CompactSpace (Icc (0:ℝ≥0) T):=isCompact_iff_compactSpace.mp isCompact_Icc
  let E:=C(Icc (0:ℝ≥0) T,ℝ)
  let P:=realWienerMeasure
  let S:=actualRealHalfSegment T
  let R:=actualRealSegment T
  obtain ⟨D,hD,hDense⟩:=TopologicalSpace.exists_countable_dense (α:=E)
  letI:Countable D:=hD.to_subtype
  let U(i:D):Set RealPath:=S⁻¹' ball i.val (r/3)
  have hU(i:D):MeasurableSet (U i):=actualRealHalfSegment_measurable T measurableSet_ball
  have hCover:(⋃i:D,U i)=univ:=by
    ext p
    constructor
    · intro _;exact mem_univ _
    · intro _
      obtain ⟨x,hx,hxD⟩: (ball (S p) (r/3)∩D).Nonempty:=
        (Metric.dense_iff.mp hDense) _ _ (by positivity)
      apply mem_iUnion.mpr
      refine ⟨⟨x,hxD⟩,?_⟩
      change dist (S p) x<r/3
      simpa [dist_comm] using hx
  have hPos:∃i:D,0<P (U i):=by
    by_contra! hn
    have hZero:∀i,P (U i)=0:=fun i=>le_antisymm (hn i) zero_le
    have he:=measure_iUnion_null hZero
    rw [hCover,measure_univ] at he
    exact one_ne_zero he
  obtain ⟨i,hi⟩:=hPos
  let A:Set RealPath:=R⁻¹' ball 0 r
  have hA:MeasurableSet A:=actualRealSegment_measurable T measurableSet_ball
  have hSub:U i×ˢU i⊆realWienerDifference⁻¹' A:=by
    intro v hv
    have hL:dist (S v.1) i.val<r/3:=hv.1
    have hR:dist (S v.2) i.val<r/3:=hv.2
    have hNorm:dist (S v.1) (S v.2)<r:=by
      have h:=dist_triangle (S v.1) i.val (S v.2)
      rw [dist_comm i.val (S v.2)] at h
      linarith
    have he:R (realWienerDifference v)=S v.1-S v.2:=by ext t;rfl
    change dist (R (realWienerDifference v)) 0<r
    rw [he,dist_zero_right,←dist_eq_norm]
    exact hNorm
  have hLaw:Measure.map realWienerDifference (P.prod P)=P:=realWienerDifference_law
  change 0<P A
  rw [←hLaw,Measure.map_apply realWienerDifference_measurable hA]
  apply (show 0<(P.prod P) (U i×ˢU i) by
    rw [Measure.prod_prod];exact ENNReal.mul_pos_iff.mpr ⟨hi,hi⟩).trans_le
  exact measure_mono hSub

end Caloric.Actual
