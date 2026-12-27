import Caloric.ActualAlignedGapCoupling
import Caloric.ActualStaticGapEndpoints
import Caloric.ActualGaussianShiftL1

/-! Actual first-return comparison for source Lemma8 b₁.
A contact outside the isolated pair can occur before this source
representative only if the path exits the true protective interval
on the foreign side. The exact gambler's-ruin probability controls
it, and integration uses the true Gaussian displacement mean. -/
noncomputable section
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory Topology
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real

def earlyForeignContact (C:Set (Spatial 1))(x:Spatial 1)(z:SpaceTime 1) : Set (SpatialPath 1):=
  {p | renewalCompactReturnTime C z p < pointReturnTime x z p}

lemma earlyForeignContact_measurable {C:Set (Spatial 1)}(hC:IsClosed C)(x:Spatial 1)(z:SpaceTime 1):
    MeasurableSet (earlyForeignContact C x z):=
  measurableSet_lt (exitTime_measurable (renewalCompactReturnDomain_open hC) z)
    (exitTime_measurable (pointReturnDomain_open x) z)

lemma intervalEnd_left_probability {a b:ℝ}{z:SpaceTime 1}(hz:z∈intervalDomain a b):
    (wienerMeasure 1) {p|exactIntervalEnd a b z p=a}=ENNReal.ofReal ((b-z.1 0)/(b-a)) := by
  have he:=actual_intervalLeft_mass hz
  let P:=wienerMeasure 1
  let τ(p:SpatialPath 1):=exitTime .forward (intervalDomain a b) z p
  have hτ:Measurable τ:=exitTime_measurable (intervalDomain_open a b) z
  change Measure.map (fun p=>(τ p).toReal) (P.restrict {p|τ p≠⊤∧exactIntervalEnd a b z p=a}) univ=_ at he
  have hT:Measurable (fun p=>(τ p).toReal):=ENNReal.measurable_toReal.comp hτ
  rw [Measure.map_apply hT MeasurableSet.univ,preimage_univ,
    Measure.restrict_apply_univ] at he
  have hAE:{p:SpatialPath 1|τ p≠⊤∧exactIntervalEnd a b z p=a}=ᵐ[P]{p|exactIntervalEnd a b z p=a}:=by
    filter_upwards [actual_interval_exit_finite hz] with p hp
    simp [τ,hp]
  rwa [measure_congr hAE] at he

lemma intervalEnd_right_probability {a b:ℝ}{z:SpaceTime 1}(hz:z∈intervalDomain a b):
    (wienerMeasure 1) {p|exactIntervalEnd a b z p=b}=ENNReal.ofReal ((z.1 0-a)/(b-a)) := by
  rw [←ENNReal.ofReal_toReal (measure_ne_top (wienerMeasure 1) _)]
  exact congrArg ENNReal.ofReal (actual_interval_right_probability hz)

/-- Protective interval around the release base: actual strictly
premature contact is dominated by the far-side escape probability.
`C` itself may be an arbitrary closed point family. -/
theorem actual_early_foreign_probability {C:Set (Spatial 1)}(hC:IsClosed C)
    {x:Spatial 1}(hx:x∈C){G:ℝ}(hG:0<G)
    (hSep:∀u∈C,u≠x→G≤|u 0-x 0|)(z:SpaceTime 1):
    (wienerMeasure 1) (earlyForeignContact C x z)≤ENNReal.ofReal (|z.1 0-x 0| / G) := by
  let P:=wienerMeasure 1
  let T(p:SpatialPath 1):=renewalCompactReturnTime C z p
  let R(p:SpatialPath 1):=pointReturnTime x z p
  by_cases hFar:G≤|z.1 0-x 0|
  · exact (prob_le_one : P (earlyForeignContact C x z)≤1).trans (by
      rw [←ENNReal.ofReal_one];exact ENNReal.ofReal_le_ofReal ((one_le_div hG).2 hFar))
  · have hNear:|z.1 0-x 0|<G:=lt_of_not_ge hFar
    rcases lt_trichotomy (z.1 0) (x 0) with hLeft|hEqual|hRight
    · let a:=x 0-G
      let b:=x 0
      have hz:z∈intervalDomain a b:=⟨by dsimp [a];have h:=abs_lt.mp hNear;linarith,hLeft⟩
      let τ(p:SpatialPath 1):=exitTime .forward (intervalDomain a b) z p
      have hDom:intervalDomain a b⊆renewalCompactReturnDomain C := by
        intro w hw hwC
        have hne:w.1≠x:=fun h=>hw.2.ne (congrArg (fun v:Spatial 1=>v 0) h)
        have hD:=hSep w.1 hwC hne
        have hN:|w.1 0-x 0|<G:=abs_lt.mpr ⟨by dsimp [a] at hw;linarith [hw.1],by dsimp [b] at hw;linarith [hw.2]⟩
        exact hN.not_ge hD
      have hAE:∀ᵐ p ∂P,p∈earlyForeignContact C x z→exactIntervalEnd a b z p=a:=by
        filter_upwards [actual_interval_exit_finite hz,actual_interval_end_ae hz] with p hf he hE
        rcases he with he|he
        · exact he
        · have hL:τ p≤T p:=actual_exitTime_domain_mono (intervalDomain_open a b)
            (renewalCompactReturnDomain_open hC) hDom z p
          have hHit: (τ p).toNNReal∈hitTimes .forward (pointReturnDomain x) z p:=by
            change ¬(trajectory .forward z p (τ p).toNNReal).1≠x
            apply not_not.mpr
            apply spatial_one_coord_injective
            exact he
          have hR: R p≤(τ p).toNNReal:=
            (exitTime_le_iff_hit (pointReturnDomain_open x) z p (τ p).toNNReal).2 ⟨_,le_rfl,hHit⟩
          rw [ENNReal.coe_toNNReal hf] at hR
          exact False.elim (not_lt_of_ge (hR.trans hL) hE)
      apply (measure_mono_ae (μ:=P) (s:=earlyForeignContact C x z) (t:={p|exactIntervalEnd a b z p=a}) hAE).trans_eq
      rw [intervalEnd_left_probability hz,abs_of_neg (sub_neg.mpr hLeft)]
      congr 1
      unfold a b
      rw [show x 0-(x 0-G)=G by ring,show x 0-z.1 0= -(z.1 0-x 0) by ring]
    · have hZ:z.1=x:=spatial_one_coord_injective hEqual
      have hAE:∀ᵐ p∂P,p∉earlyForeignContact C x z:=by
        filter_upwards [wiener_zero_ae (wienerLaw_actual 1)] with p hp
        have hHit:(0:ℝ≥0)∈hitTimes .forward (pointReturnDomain x) z p:=by
          change ¬(trajectory .forward z p 0).1≠x
          rw [trajectory_zero _ _ _ hp,hZ];simp
        have hR:R p≤0:=by unfold R pointReturnTime;simpa using
          (exitTime_le_iff_hit (pointReturnDomain_open x) z p 0).2 ⟨0,le_rfl,hHit⟩
        have hT:¬T p<R p:=not_lt_of_ge (hR.trans zero_le)
        exact hT
      have h0:P (earlyForeignContact C x z)=0:=by change P {p|p∈earlyForeignContact C x z}=0;simpa only [not_not] using (ae_iff.mp hAE)
      rw [h0];exact zero_le
    · let a:=x 0
      let b:=x 0+G
      have hz:z∈intervalDomain a b:=⟨hRight,by dsimp [b];have h:=abs_lt.mp hNear;linarith⟩
      let τ(p:SpatialPath 1):=exitTime .forward (intervalDomain a b) z p
      have hDom:intervalDomain a b⊆renewalCompactReturnDomain C:=by
        intro w hw hwC
        have hne:w.1≠x:=fun h=>hw.1.ne' (congrArg (fun v:Spatial 1=>v 0) h)
        have hD:=hSep w.1 hwC hne
        have hN:|w.1 0-x 0|<G:=abs_lt.mpr ⟨by dsimp [a] at hw;linarith [hw.1],by dsimp [b] at hw;linarith [hw.2]⟩
        exact hN.not_ge hD
      have hAE:∀ᵐ p∂P,p∈earlyForeignContact C x z→exactIntervalEnd a b z p=b:=by
        filter_upwards [actual_interval_exit_finite hz,actual_interval_end_ae hz] with p hf he hE
        rcases he with he|he
        · have hL:τ p≤T p:=actual_exitTime_domain_mono (intervalDomain_open a b)
            (renewalCompactReturnDomain_open hC) hDom z p
          have hHit:(τ p).toNNReal∈hitTimes .forward (pointReturnDomain x) z p:=by
            change ¬(trajectory .forward z p (τ p).toNNReal).1≠x
            apply not_not.mpr
            apply spatial_one_coord_injective
            exact he
          have hR:R p≤(τ p).toNNReal:=
            (exitTime_le_iff_hit (pointReturnDomain_open x) z p (τ p).toNNReal).2 ⟨_,le_rfl,hHit⟩
          rw [ENNReal.coe_toNNReal hf] at hR
          exact False.elim (not_lt_of_ge (hR.trans hL) hE)
        · exact he
      apply (measure_mono_ae (μ:=P) (s:=earlyForeignContact C x z) (t:={p|exactIntervalEnd a b z p=b}) hAE).trans_eq
      rw [intervalEnd_right_probability hz,abs_of_pos (sub_pos.mpr hRight)]
      congr 1
      unfold a b
      rw [show x 0+G-x 0=G by ring]


/-- Enlarging the actual contact set from an isolated sibling pair A
by truly foreign points F changes the first contact only on an event
controlled by early foreign contact before returning to the original
release representative x. Importantly, the other sibling need not be
G-separated from x, and hence is not included in the foreign set. -/
theorem actual_isolated_full_early_contact {A F:Set (Spatial 1)}(hA:IsClosed A)(hF:IsClosed F)
    {x:Spatial 1}(hx:x∈A){G:ℝ}(hG:0<G)
    (hSep:∀u∈F,G≤|u 0-x 0|)(z:SpaceTime 1):
    (wienerMeasure 1) {p|renewalCompactReturnTime (A∪F) z p<renewalCompactReturnTime A z p}
      ≤ENNReal.ofReal (|z.1 0-x 0| / G) := by
  let C:={x}∪F
  have hC:IsClosed C:=isClosed_singleton.union hF
  have hX:x∈C:=Or.inl rfl
  have hFar:∀u∈C,u≠x→G≤|u 0-x 0|:=by
    intro u hu hne
    rcases hu with he|hf
    · exact False.elim (hne he)
    · exact hSep u hf
  have hSub:{p|renewalCompactReturnTime (A∪F) z p<renewalCompactReturnTime A z p}⊆earlyForeignContact C x z:=by
    intro p hp
    let T:=renewalCompactReturnTime (A∪F) z p
    have hFin:T≠⊤:=ne_top_of_lt hp
    let u:Spatial 1:=(trajectory .forward z p T.toNNReal).1
    have hU:u∈A∪F:=renewalCompactReturnTime_at_C (hA.union hF) z p hFin
    have hA':u∉A := by
      intro hu
      have hh:T.toNNReal∈hitTimes .forward (renewalCompactReturnDomain A) z p:=by
        change ¬u∉A
        exact not_not.mpr hu
      have ht:renewalCompactReturnTime A z p≤(T.toNNReal:ℝ≥0∞):=
        (exitTime_le_iff_hit (renewalCompactReturnDomain_open hA) z p T.toNNReal).2 ⟨_,le_rfl,hh⟩
      rw [ENNReal.coe_toNNReal hFin] at ht
      exact not_lt_of_ge ht hp
    have hForeign:u∈F:=hU.resolve_left hA'
    have hHit:T.toNNReal∈hitTimes .forward (renewalCompactReturnDomain C) z p:=by
      change ¬u∉C
      exact not_not.mpr (Or.inr hForeign)
    have hT:renewalCompactReturnTime C z p≤(T.toNNReal:ℝ≥0∞):=
      (exitTime_le_iff_hit (renewalCompactReturnDomain_open hC) z p T.toNNReal).2 ⟨_,le_rfl,hHit⟩
    rw [ENNReal.coe_toNNReal hFin] at hT
    have hB:=renewalCompactReturnTime_le_point hA hx z p
    exact hT.trans_lt (hp.trans_le hB)
  exact (measure_mono hSub).trans (actual_early_foreign_probability hC hX hG hFar z)

/-- True Gaussian-averaged one-attempt escape cost, before any
renewal or time-stationary summation. Uses the literal first-contact
law and exact positive Gaussian absolute displacement. -/
theorem actual_isolated_full_Gaussian_error {A F:Set (Spatial 1)}(hA:IsClosed A)(hF:IsClosed F)
    {x:Spatial 1}(hx:x∈A){G:ℝ}(hG:0<G)(hSep:∀u∈F,G≤|u 0-x 0|)
    {h:ℝ≥0}(hh:0<h)(t:ℝ):
    (∫⁻u:ℝ,ENNReal.ofReal (releaseGaussian h u)*
      (wienerMeasure 1) {p|renewalCompactReturnTime (A∪F) (x+WithLp.toLp 2 (fun _=>u),timeMake t) p<
        renewalCompactReturnTime A (x+WithLp.toLp 2 (fun _=>u),timeMake t) p})≤
      ENNReal.ofReal (2*√(h:ℝ)/(√π*G)) := by
  have hI:Integrable (fun u:ℝ=>|u| * releaseGaussian h u / G):=
    (actual_releaseGaussian_abs_weight_integrable hh).div_const G
  calc
    _≤∫⁻u:ℝ,ENNReal.ofReal (releaseGaussian h u)*ENNReal.ofReal (|u| / G):=by
      apply lintegral_mono;intro u
      apply mul_le_mul_right
      have H:=actual_isolated_full_early_contact hA hF hx hG hSep (x+WithLp.toLp 2 (fun _=>u),timeMake t)
      simpa [show ∀u:ℝ,(x+WithLp.toLp 2 (fun _:Fin 1=>u)) 0-x 0=u by intro u;simp <;> ring] using H
    _=ENNReal.ofReal (∫u:ℝ,|u| * releaseGaussian h u/G):=by
      rw [ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun u=>div_nonneg (mul_nonneg (abs_nonneg _) (releaseGaussian_nonneg _ _)) hG.le)]
      apply lintegral_congr;intro u
      rw [←ENNReal.ofReal_mul (releaseGaussian_nonneg _ _)]
      congr 1;ring
    _=_:=by rw [MeasureTheory.integral_div,actual_releaseGaussian_abs_weight_integral hh];congr 1;ring

end Caloric.Actual
