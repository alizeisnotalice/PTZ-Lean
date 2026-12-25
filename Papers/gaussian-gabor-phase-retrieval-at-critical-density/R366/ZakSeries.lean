import R366.ZakBasis
import R366.HeatPointwise
namespace R366
open Set Filter Complex MeasureTheory
open scoped Classical BigOperators Topology ENNReal Interval ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000
attribute [local instance] Real.fact_zero_lt_one
local instance zakSeriesMS : MeasureSpace UnitAddCircle := ⟨torusHaar⟩
local instance zakSeriesHaar : Measure.IsAddHaarMeasure (volume:Measure UnitAddCircle):=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance zakSeriesProb : IsProbabilityMeasure (volume:Measure UnitAddCircle):=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

lemma intRep_integer_shift (k:ℤ)(u:UnitAddCircle):intRep (-(k:ℝ)) u=intRep 0 u-k := by
  have hR:=intRep_mem 0 u
  have hI:intRep 0 u-k∈Ioc (-(k:ℝ)) (-(k:ℝ)+1):=⟨by linarith [hR.1],by linarith [hR.2]⟩
  have hQ:((intRep 0 u-k:ℝ):UnitAddCircle)=u:=by
    rw [AddCircle.coe_sub,intRep_coe]
    have hk:((k:ℝ):UnitAddCircle)=0:=by
      rw [←zsmul_one k,AddCircle.coe_zsmul]
      simp [AddCircle.coe_period]
    rw [hk,sub_zero]
  exact (congrArg (intRep (-(k:ℝ))) hQ).symm.trans (intRep_ofReal hI)

def zakSeriesTerm (f:ℝ→ℂ)(k:ℤ)(z:Torus2):ℂ:=
    f (intRep 0 (z 0)-k)*fourier k (z 1)
def zakSeriesFunction (f:ℝ→ℂ)(z:Torus2):ℂ:=∑' k:ℤ,zakSeriesTerm f k z

lemma zakSeriesTerm_measurable {f:ℝ→ℂ} (hf:Measurable f)(k:ℤ):
    Measurable (zakSeriesTerm f k):=
  (hf.comp ((intRep_measurable 0).comp (measurable_pi_apply (0:Fin 2)) |>.sub_const _)).mul
    ((fourier (T:=1) k).continuous.measurable.comp (measurable_pi_apply (1:Fin 2)))

lemma zakSeriesTerm_norm {f:ℝ→ℂ}(k:ℤ)(z:Torus2):
    ‖zakSeriesTerm f k z‖=‖f (intRep 0 (z 0)-k)‖:=by
  rw [zakSeriesTerm,norm_mul,fourier_apply,Circle.norm_coe,mul_one]

lemma zakSeries_memLp {f:ℝ→ℂ} (hf:Measurable f) {b:ℤ→ℝ}(hb:∀k,0≤b k)(hS:Summable b)
    (hB:∀ k:ℤ,∀ x∈Ioc (0:ℝ) 1,‖f (x-k)‖≤b k):MemLp (zakSeriesFunction f) 2 volume:=by
  have hM:Measurable (zakSeriesFunction f):=by
    apply measurable_of_tendsto_metrizable' (atTop:Filter (Finset ℤ))
        (f:=fun F z=>∑ k∈F,zakSeriesTerm f k z)
    · intro F
      exact Finset.measurable_sum _ (fun k _=>zakSeriesTerm_measurable hf k)
    · rw [tendsto_pi_nhds]
      intro z
      exact (hS.of_nonneg_of_le (fun k=>norm_nonneg _) (fun k=>by rw [zakSeriesTerm_norm];exact hB k _ (by simpa using intRep_mem 0 (z 0)))).of_norm.hasSum
  apply MemLp.of_le_mul (g:=fun _ : Torus2=>(1:ℂ)) (c:=∑' k,b k) (memLp_const _) hM.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun z=>by
    rw [norm_one,mul_one]
    unfold zakSeriesFunction
    calc
      _≤∑' k:ℤ,‖zakSeriesTerm f k z‖:=norm_tsum_le_tsum_norm ((hS.of_nonneg_of_le (fun _=>norm_nonneg _) (fun k=>by rw [zakSeriesTerm_norm];exact hB k _ (by simpa using intRep_mem 0 (z 0)))))
      _≤_:=((hS.of_nonneg_of_le (fun _=>norm_nonneg _) (fun k=>by rw [zakSeriesTerm_norm];exact hB k _ (by simpa using intRep_mem 0 (z 0))))).tsum_le_tsum
        (fun k=>by rw [zakSeriesTerm_norm];exact hB k _ (by simpa using intRep_mem 0 (z 0))) hS)

/-- Fubini on genuine product Haar measure for finite-dimensional circle torus. -/
lemma integral_torus_product (f g:UnitAddCircle→ℂ):
    (∫ z:Torus2,f (z 0)*g (z 1))=(∫ u:UnitAddCircle,f u)*(∫ v:UnitAddCircle,g v) := by
  have h := (volume_preserving_piFinTwo (fun _:Fin 2=>UnitAddCircle)).integral_comp'
    (fun z:UnitAddCircle×UnitAddCircle=>f z.1*g z.2)
  change (∫ z:Torus2,f (z 0)*g (z 1))=∫ z:UnitAddCircle×UnitAddCircle,f z.1*g z.2 at h
  rw [h]
  change (∫ z:UnitAddCircle×UnitAddCircle,f z.1*g z.2 ∂torusHaar.prod torusHaar)=(∫ u:UnitAddCircle,f u ∂torusHaar)*(∫ v:UnitAddCircle,g v ∂torusHaar)
  letI : IsProbabilityMeasure torusHaar := inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
  exact integral_prod_mul f g

lemma circle_fourier_gram (k l:ℤ):
    (∫ u:UnitAddCircle,conj (fourier l u)*fourier k u) = if l=k then 1 else 0 := by
  have h:inner ℂ (fourierLp (T:=1) 2 l) (fourierLp (T:=1) 2 k)=if l=k then 1 else 0:=
    (orthonormal_iff_ite.mp (orthonormal_fourier (T:=1))) _ _
  rw [ContinuousMap.inner_toLp] at h
  simpa [torusHaar,mul_comm] using h

theorem actualZak_of_summable_fibers (f:ℝ→ℂ)(hf:Measurable f)(hf2:MemLp f 2 volume)
    {b:ℤ→ℝ}(hb:∀k,0≤b k)(hS:Summable b)(hB:∀ k:ℤ,∀ x∈Ioc (0:ℝ) 1,‖f (x-k)‖≤b k):
    actualZak (hf2.toLp f)=(zakSeries_memLp hf hb hS hB).toLp (zakSeriesFunction f) := by
  apply (UnitAddTorus.mFourierBasis (d:=Fin 2)).repr.injective
  apply lp.ext
  funext i
  rw [UnitAddTorus.mFourierBasis_repr,UnitAddTorus.mFourierBasis_repr,actualZak_coeff,←signalSlice_fourier]
  rw [fourierBasis_repr]
  let term(k:ℤ)(z:Torus2):ℂ:=UnitAddTorus.mFourier (-i) z*zakSeriesTerm f k z
  have hM:∀ k,Measurable (term k):=fun k=>(UnitAddTorus.mFourier (-i)).continuous.measurable.mul (zakSeriesTerm_measurable hf k)
  have hN:∀ k z,‖term k z‖≤b k:=by
    intro k z
    unfold term
    rw [norm_mul,UnitAddTorus.mFourier,ContinuousMap.coe_mk,norm_prod]
    simp only [fourier_apply,Circle.norm_coe,Finset.prod_const_one,one_mul]
    rw [zakSeriesTerm_norm]
    exact hB k _ (by simpa using intRep_mem 0 (z 0))
  have hInt:∀ k,Integrable (term k):=fun k=>Integrable.mono' (integrable_const (b k)) (hM k).aestronglyMeasurable
    (Filter.Eventually.of_forall (hN k))
  have hSum:Summable (fun k=>∫ z:Torus2,‖term k z‖):=hS.of_nonneg_of_le
    (fun k=>integral_nonneg (fun _=>norm_nonneg _))
    (fun k=>by
      have H:=integral_mono_ae (hInt k).norm (integrable_const (b k)) (Filter.Eventually.of_forall (hN k))
      simpa using H)
  have hF:∀ k, (∫ z:Torus2,term k z)=
    (if i 1=k then (∫ u:UnitAddCircle,conj (fourier (i 0) u)*f (intRep 0 u-k)) else 0):=by
      intro k
      have he:term k=(fun z=> (conj (fourier (i 0) (z 0))*f (intRep 0 (z 0)-k))*
          (conj (fourier (i 1) (z 1))*fourier k (z 1))):=by
        funext z
        unfold term zakSeriesTerm
        simp only [UnitAddTorus.mFourier,ContinuousMap.coe_mk,Fin.prod_univ_two,Pi.neg_apply,fourier_neg]
        ring
      rw [he]
      change (∫ z:Torus2,(conj (fourier (i 0) (z 0))*f (intRep 0 (z 0)-k))*(conj (fourier (i 1) (z 1))*fourier k (z 1)))=_
      rw [integral_torus_product (fun u=>conj (fourier (i 0) u)*f (intRep 0 u-k))
        (fun v=>conj (fourier (i 1) v)*fourier k v),circle_fourier_gram]
      split_ifs <;> simp
  have hEq:UnitAddTorus.mFourierCoeff ((zakSeries_memLp hf hb hS hB).toLp (zakSeriesFunction f)) i=
      ∫ z:Torus2,∑' k:ℤ,term k z := by
    rw [UnitAddTorus.mFourierCoeff]
    apply integral_congr_ae
    filter_upwards [(zakSeries_memLp hf hb hS hB).coeFn_toLp] with z hz
    rw [hz,smul_eq_mul,zakSeriesFunction,←tsum_mul_left]
  rw [hEq,←integral_tsum_of_summable_integral_norm hInt hSum]
  simp_rw [hF]
  have hT:(∑' k:ℤ,if i 1=k then (∫ u:UnitAddCircle,conj (fourier (i 0) u)*f (intRep 0 u-k)) else 0)=
       ∫ u:UnitAddCircle,conj (fourier (i 0) u)*f (intRep 0 u-i 1):=by
    classical
    rw [tsum_eq_single (i 1)]
    · simp
    · intro k hk;simp [Ne.symm hk]
  rw [hT,fourierCoeff]
  apply integral_congr_ae
  have hAE:(hf2.toLp f)=ᵐ[volume] f:=hf2.coeFn_toLp
  have hAE' := (intRep_measurePreserving (-(i 1:ℤ):ℝ)).quasiMeasurePreserving.ae (ae_restrict_of_ae hAE)
  filter_upwards [signalSlice_ae (hf2.toLp f) (i 1),hAE'] with u hu hv
  rw [hu,hv,smul_eq_mul,fourier_neg,intRep_integer_shift]

end
end R366
