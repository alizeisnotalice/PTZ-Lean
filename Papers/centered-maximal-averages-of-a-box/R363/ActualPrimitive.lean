import R363.Occupation
namespace R363
open MeasureTheory Set Real Filter Topology Finset
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2800000

def stieltjesOf (f:ℝ→ℝ) (hm:Monotone f) (hc:Continuous f):StieltjesFunction:=
  ⟨f,hm,fun x=>hc.continuousAt.continuousWithinAt⟩

/-- For a continuous monotone real function, local absolute continuity
is equivalently absolute continuity of its associated (locally finite)
Lebesgue--Stieltjes measure. The density is constructed below. -/
def MonotoneLocallyAC (f:ℝ→ℝ) (hm:Monotone f) (hc:Continuous f):Prop:=
  (stieltjesOf f hm hc).measure ≪ (volume:Measure ℝ)

structure Primitive (f a:ℝ→ℝ):Prop where
  meas:Measurable a
  integrable:∀ u v:ℝ,IntervalIntegrable a volume u v
  increment:∀ u v:ℝ,∫ t in u..v,a t=f v-f u

lemma Primitive.continuous {f a:ℝ→ℝ} (h:Primitive f a):Continuous f:=by
  have hEq:(fun x=>f 0+∫ t in (0:ℝ)..x,a t)=f:=by
    funext x;rw [h.increment];ring
  rw [←hEq]
  exact continuous_const.add (intervalIntegral.continuous_primitive h.integrable 0)

theorem primitive_of_stieltjes_AC (f:ℝ→ℝ) (hm:Monotone f) (hc:Continuous f)
    (hAC:MonotoneLocallyAC f hm hc):
    ∃ a:ℝ→ℝ,(∀ x,0≤a x) ∧ Primitive f a:=by
  let μ:Measure ℝ:=(stieltjesOf f hm hc).measure
  let ρ:=μ.rnDeriv (volume:Measure ℝ)
  let a:=fun x:ℝ=>(ρ x).toReal
  have hρ:∀ᵐ x ∂(volume:Measure ℝ),ρ x≠⊤:=Measure.rnDeriv_ne_top μ volume
  have hA:Measurable a:=(Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hEq:volume.withDensity (fun x=>ENNReal.ofReal (a x))=μ:=by
    calc
      _=volume.withDensity ρ:=withDensity_congr_ae (by filter_upwards [hρ] with x hx;exact ENNReal.ofReal_toReal hx)
      _=μ:=Measure.withDensity_rnDeriv_eq μ volume hAC
  have hL (u v:ℝ):∫⁻ x in Ioc u v,ENNReal.ofReal (a x)=ENNReal.ofReal (f v-f u):=by
    rw [←withDensity_apply _ measurableSet_Ioc,hEq]
    exact (stieltjesOf f hm hc).measure_Ioc u v
  refine ⟨a,fun _=>ENNReal.toReal_nonneg,⟨hA,?_,?_⟩⟩
  · intro u v
    rw [intervalIntegrable_iff]
    have hN:∀ᵐ x ∂volume.restrict (uIoc u v),0≤a x:=Eventually.of_forall (fun _=>ENNReal.toReal_nonneg)
    change Integrable (fun x=>(ρ x).toReal) (volume.restrict (uIoc u v))
    rw [integrable_toReal_iff (Measure.measurable_rnDeriv _ _).aemeasurable (show ∀ᵐ x ∂volume.restrict (uIoc u v),ρ x≠⊤ from ae_restrict_of_ae hρ)]
    have H:=hL (min u v) (max u v)
    have hEq' :∫⁻ x in uIoc u v,ρ x=∫⁻ x in uIoc u v,ENNReal.ofReal (a x):=
      lintegral_congr_ae (by filter_upwards [ae_restrict_of_ae hρ] with x hx; exact (ENNReal.ofReal_toReal hx).symm)
    rw [hEq']
    exact H.symm ▸ ENNReal.ofReal_ne_top
  · intro u v
    have hI (u v:ℝ) (huv:u≤v):∫ t in u..v,a t=f v-f u:=by
      rw [intervalIntegral.integral_of_le huv]
      have hReal:0≤f v-f u:=sub_nonneg.mpr (hm huv)
      have hInt:IntegrableOn a (Ioc u v):=by
        apply integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv _ _).aemeasurable
        have H:=hL u v
        rw [←lintegral_congr_ae (by filter_upwards [ae_restrict_of_ae hρ] with x hx; exact (ENNReal.ofReal_toReal hx).symm)] at H
        exact H.symm ▸ ENNReal.ofReal_ne_top
      have hEq' := ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun x=>ENNReal.toReal_nonneg)
      rw [hL] at hEq'
      exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (fun _=>ENNReal.toReal_nonneg)) hReal).mp hEq'
    rcases le_total u v with huv|huv
    · exact hI u v huv
    · rw [intervalIntegral.integral_symm,hI v u huv];ring

lemma Primitive.density_eq_stieltjes {f a:ℝ→ℝ} (hf:Monotone f) (hc:Continuous f)
    (ha:∀ x,0≤a x) (h:Primitive f a):
    volume.withDensity (fun x=>ENNReal.ofReal (a x))=(stieltjesOf f hf hc).measure:=by
  apply (Measure.ext_of_Ioc (stieltjesOf f hf hc).measure _ ?_).symm
  intro u v huv
  rw [StieltjesFunction.measure_Ioc,withDensity_apply _ measurableSet_Ioc]
  have hI:IntegrableOn a (Ioc u v):=(h.integrable u v).1
  rw [←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall ha),←intervalIntegral.integral_of_le huv.le,h.increment]
  rfl

/-- Distribution-function substitution through a continuous monotone map:
Lebesgue--Stieltjes mass on a compact parameter interval maps to ordinary
Lebesgue mass on the image interval, including possible flat pieces. -/
theorem stieltjes_map_interval {f:ℝ→ℝ} (hm:Monotone f) (hc:Continuous f)
    (u v:ℝ) (huv:u≤v):
    Measure.map f ((stieltjesOf f hm hc).measure.restrict (Ioc u v))=
      volume.restrict (Ioc (f u) (f v)):=by
  let μ:Measure ℝ:=(stieltjesOf f hm hc).measure
  have hμ (a b:ℝ):μ (Ioc a b)=ENNReal.ofReal (f b-f a):=(stieltjesOf f hm hc).measure_Ioc a b
  letI:IsFiniteMeasure (μ.restrict (Ioc u v)):=⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,hμ];exact ENNReal.ofReal_lt_top⟩
  letI:IsFiniteMeasure (Measure.map f (μ.restrict (Ioc u v))):=Measure.isFiniteMeasure_map _ _
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply hc.measurable measurableSet_Iic,Measure.restrict_apply (hc.measurable measurableSet_Iic),
    Measure.restrict_apply measurableSet_Iic]
  by_cases hx:x<f u
  · have hEmpty:f ⁻¹' Iic x ∩ Ioc u v=∅:=eq_empty_iff_forall_notMem.mpr (fun y hy=>
      (not_le_of_gt hx) ((hm hy.2.1.le).trans hy.1))
    have hEmpty':Iic x∩Ioc (f u) (f v)=∅:=eq_empty_iff_forall_notMem.mpr (fun y hy=>not_le_of_gt hx (hy.2.1.le.trans hy.1))
    rw [hEmpty,hEmpty',measure_empty,measure_empty]
  by_cases hy:f v≤x
  · have hEq:f ⁻¹' Iic x ∩ Ioc u v=Ioc u v:=inter_eq_right.mpr (fun y hz=>(hm hz.2).trans hy)
    have hEq':Iic x∩Ioc (f u) (f v)=Ioc (f u) (f v):=inter_eq_right.mpr (fun y hz=>hz.2.trans hy)
    rw [hEq,hEq',hμ,Real.volume_Ioc]
  have hmid:x∈Icc (f u) (f v):=⟨le_of_not_gt hx,le_of_lt (lt_of_not_ge hy)⟩
  obtain ⟨w,hw,hfx⟩:=intermediate_value_Icc huv hc.continuousOn hmid
  let S:=Icc u v∩f ⁻¹' Iic x
  have hSC:IsCompact S:=isCompact_Icc.inter_right (isClosed_Iic.preimage hc)
  have hSCne:S.Nonempty:=⟨w,hw,hfx.le⟩
  obtain ⟨z,hz,hmax⟩:=hSC.exists_isMaxOn hSCne continuous_id.continuousOn
  have hzVal:f z=x:=le_antisymm hz.2 (hfx ▸ hm (hmax ⟨hw,hfx.le⟩))
  have hEq:f ⁻¹' Iic x∩Ioc u v=Ioc u z:=by
    ext y
    constructor
    · rintro ⟨hfy,hy⟩;exact ⟨hy.1,hmax ⟨⟨hy.1.le,hy.2⟩,hfy⟩⟩
    · intro hy
      exact ⟨(hm hy.2).trans hz.2,hy.1,hy.2.trans hz.1.2⟩
  have hEq':Iic x∩Ioc (f u) (f v)=Ioc (f u) x:=by
    ext y;constructor
    · rintro ⟨h1,h2⟩;exact ⟨h2.1,h1⟩
    · intro hy';exact ⟨hy'.2,hy'.1,hy'.2.trans hmid.2⟩
  rw [hEq,hEq',hμ,hzVal,Real.volume_Ioc]

end
end R363
