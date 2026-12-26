import R324.ActualShortOffsetAELimit
import R324.ActualSublinearInterpolation
import R324.ActualHeatSquareSequenceLp
namespace R324
open MeasureTheory Set Filter Real Finset Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3500000
lemma shiftConvolution_add_plane {P:Type*}[MeasurableSpace P](ν:Measure P)(K:P→ℂ)(z:P→Plane)
    (hK:Integrable K ν)(hz:Measurable z){f g:Plane→ℂ}(hf:BoundedData volume f)(hg:BoundedData volume g)(x:Plane):
    shiftConvolution ν K z (f+g) x=shiftConvolution ν K z f x+shiftConvolution ν K z g x:=by
  obtain ⟨hmf,hif,M,hM,hBf⟩:=hf
  obtain ⟨hmg,hig,N,hN,hBg⟩:=hg
  have hIf:Integrable (fun p=>K p*f (x-z p)) ν:=by
    simpa [mul_comm] using hK.bdd_mul (hmf.comp (measurable_const.sub hz)).aestronglyMeasurable ⟨M,fun p=>hBf _⟩
  have hIg:Integrable (fun p=>K p*g (x-z p)) ν:=by
    simpa [mul_comm] using hK.bdd_mul (hmg.comp (measurable_const.sub hz)).aestronglyMeasurable ⟨N,fun p=>hBg _⟩
  unfold shiftConvolution
  simp only [Pi.add_apply,mul_add]
  exact integral_add hIf hIg

lemma BoundedData.add_plane {f g:Plane→ℂ}(hf:BoundedData volume f)(hg:BoundedData volume g):BoundedData volume (f+g):=by
  obtain ⟨hmf,hif,M,hM,hBf⟩:=hf
  obtain ⟨hmg,hig,N,hN,hBg⟩:=hg
  refine ⟨hmf.add hmg,hif.add hig,M+N,add_nonneg hM hN,fun x=>?_⟩
  exact (norm_add_le _ _).trans (add_le_add (hBf x) (hBg x))
lemma BoundedData.heatDifference {f:Plane→ℂ}(hf:BoundedData volume f)(j:ℤ):
    BoundedData volume (heatDifference j f):=by
  obtain ⟨hm,hi,M,hM,hB⟩:=hf
  refine ⟨heatDifference_measurable_actual j hm,?_,2*M,by positivity,heatDifference_bound_actual j hm hB⟩
  exact (heatConvolution_integrable _ hm hi).sub (heatConvolution_integrable _ hm hi)
lemma heatDifference_add_bounded (j:ℤ){f g:Plane→ℂ}(hf:BoundedData volume f)(hg:BoundedData volume g):
    heatDifference j (f+g)=heatDifference j f+heatDifference j g:=by
  funext x
  unfold heatDifference
  simp_rw [heatConvolution_eq_shift]
  rw [shiftConvolution_add_plane _ _ _ (integrable_const _) measurable_id hf hg,
    shiftConvolution_add_plane _ _ _ (integrable_const _) measurable_id hf hg]
  change _=shiftConvolution _ _ _ f x-shiftConvolution _ _ _ f x+(shiftConvolution _ _ _ g x-shiftConvolution _ _ _ g x)
  ring
lemma shortAbsAmplitude_finite {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (R:ℝ){f:Plane→ℂ}(hf:BoundedData volume f)(x:Plane):shortAbsAmplitude K R f x≠⊤:=by
  obtain ⟨hm,hi,M,hM,hB⟩:=hf
  rw [shortAbsAmplitude_eq_integral hmK hK R hm hB]
  exact ENNReal.ofReal_ne_top
lemma shortAbsAmplitude_add {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (R:ℝ){f g:Plane→ℂ}(hf:BoundedData volume f)(hg:BoundedData volume g)(x:Plane):
    shortAbsAmplitude K R (f+g) x≤shortAbsAmplitude K R f x+shortAbsAmplitude K R g x:=by
  unfold shortAbsAmplitude
  have hm:Measurable (fun t:ℝ=>ENNReal.ofReal ‖circularConvolution K (R*t) f x‖):=
    ((circularConvolution_joint_measurable hmK hf.1).comp ((measurable_const.mul measurable_id).prodMk measurable_const)).norm.ennreal_ofReal
  rw [←lintegral_add_left hm]
  apply lintegral_mono
  intro t
  unfold circularConvolution
  dsimp only
  rw [shiftConvolution_add_plane _ _ _ hK (circularShift_measurable _) hf hg]
  exact (ENNReal.ofReal_le_ofReal (norm_add_le _ _)).trans_eq (ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _))
def shortOffsetOperator (K:Circle→ℂ)(S:Finset ℤ)(h:ℤ)(f:Plane→ℂ)(x:Plane):ℝ:=
  Real.sqrt (∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) (heatDifference (j-h) f) x).toReal^2)
lemma shortOffsetOperator_measurable {K:Circle→ℂ}(hmK:Measurable K)(S:Finset ℤ)(h:ℤ){f:Plane→ℂ}(hmf:Measurable f):
    Measurable (shortOffsetOperator K S h f):=
  (Finset.measurable_sum _ (fun j _=>((shortAbsAmplitude_measurable hmK _ (heatDifference_measurable_actual _ hmf)).ennreal_toReal).pow_const (2:ℕ))).sqrt
lemma shortOffsetOperator_nonnegative (K:Circle→ℂ)(S:Finset ℤ)(h:ℤ)(f:Plane→ℂ)(x:Plane):
    0≤shortOffsetOperator K S h f x:=Real.sqrt_nonneg _
lemma shortOffsetOperator_coarse_sublinear {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(h:ℤ){f g:Plane→ℂ}(hf:BoundedData volume f)(hg:BoundedData volume g)(x:Plane):
    shortOffsetOperator K S h (f+g) x≤2*(shortOffsetOperator K S h f x+shortOffsetOperator K S h g x):=by
  let a:=fun j:ℤ=>(shortAbsAmplitude K ((2:ℝ)^j) (heatDifference (j-h) f) x).toReal
  let b:=fun j:ℤ=>(shortAbsAmplitude K ((2:ℝ)^j) (heatDifference (j-h) g) x).toReal
  let c:=fun j:ℤ=>(shortAbsAmplitude K ((2:ℝ)^j) (heatDifference (j-h) (f+g)) x).toReal
  have hC:∀j,c j≤a j+b j:=by
    intro j
    unfold a b c
    rw [heatDifference_add_bounded _ hf hg]
    have hFin1:=shortAbsAmplitude_finite hmK hK ((2:ℝ)^j) (hf.heatDifference (j-h)) x
    have hFin2:=shortAbsAmplitude_finite hmK hK ((2:ℝ)^j) (hg.heatDifference (j-h)) x
    exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hFin1,hFin2⟩) (shortAbsAmplitude_add hmK hK _ (hf.heatDifference _) (hg.heatDifference _) x)).trans_eq (ENNReal.toReal_add hFin1 hFin2)
  have hP:∑j∈S,(c j)^2≤2*(∑j∈S,(a j)^2)+2*(∑j∈S,(b j)^2):=by
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j hj
    have h:=pow_le_pow_left₀ (ENNReal.toReal_nonneg (a:=shortAbsAmplitude K ((2:ℝ)^j) (heatDifference (j-h) (f+g)) x)) (hC j) 2
    exact h.trans (by nlinarith [sq_nonneg (a j-b j)])
  change Real.sqrt (∑j∈S,(c j)^2)≤2*(Real.sqrt (∑j∈S,(a j)^2)+Real.sqrt (∑j∈S,(b j)^2))
  have hA:=Real.sq_sqrt (show 0≤∑j∈S,(a j)^2 from Finset.sum_nonneg fun _ _=>sq_nonneg _)
  have hB:=Real.sq_sqrt (show 0≤∑j∈S,(b j)^2 from Finset.sum_nonneg fun _ _=>sq_nonneg _)
  apply (Real.sqrt_le_iff).2
  constructor
  · positivity
  · nlinarith [mul_nonneg (Real.sqrt_nonneg (∑j∈S,(a j)^2)) (Real.sqrt_nonneg (∑j∈S,(b j)^2))]
lemma shortOffsetOperator_power {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(S:Finset ℤ)(h:ℤ)
    {f:Plane→ℂ}(hf:BoundedData volume f)(p:ℝ)(hp:0<p)(x:Plane):
    ENNReal.ofReal ((shortOffsetOperator K S h f x)^p)=
      (∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) (heatDifference (j-h) f) x)^2)^(p/2):=by
  unfold shortOffsetOperator
  rw [Real.sqrt_eq_rpow,←Real.rpow_mul (by positivity),show (1/2:ℝ)*p=p/2 by ring]
  rw [←ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),ENNReal.ofReal_sum_of_nonneg (fun j _=>sq_nonneg _)]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (shortAbsAmplitude_finite hmK hK _ (hf.heatDifference _) x)]
end
end R324
