import Directional.PolynomialProfile
namespace Directional
open MeasureTheory Set Filter Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2100000

def productProfile {n:ℕ}(z:Fin n → ℝ):ℝ≥0∞:=∏i,polynomialProfile (z i)
lemma productProfile_measurable (n:ℕ):Measurable (@productProfile n):=
  Finset.univ.measurable_prod (fun i _=> polynomialProfile_measurable.comp (measurable_pi_apply i))
def productDyadicProbability (n:ℕ):Measure (Fin n → ℝ):=
  Measure.pi (fun _=> dyadicProbability unitRadius)
instance productDyadicProbability_prob (n:ℕ):IsProbabilityMeasure (productDyadicProbability n):=by
  unfold productDyadicProbability
  infer_instance

def consSplit (n:ℕ):(Fin (n+1) → ℝ)≃ᵐ ℝ×(Fin n → ℝ):=
  MeasurableEquiv.piFinSuccAbove (fun _=> ℝ) 0
lemma consSplit_symm_val (n:ℕ)(s:ℝ)(z:Fin n → ℝ):
    (consSplit n).symm (s,z)=Fin.cons s z:=by
  unfold consSplit
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNth_zero]
  rfl
lemma consSplit_volume (n:ℕ):MeasurePreserving (consSplit n) volume volume:=
  volume_preserving_piFinSuccAbove (fun _:Fin (n+1)=> ℝ) 0
lemma consSplit_probability (n:ℕ):
    MeasurePreserving (consSplit n) (productDyadicProbability (n+1))
      ((dyadicProbability unitRadius).prod (productDyadicProbability n)):=
  measurePreserving_piFinSuccAbove (fun _:Fin (n+1)=> dyadicProbability unitRadius) 0

lemma productProfile_cons {n:ℕ}(s:ℝ)(z:Fin n → ℝ):
    productProfile (Fin.cons s z)=polynomialProfile s*productProfile z:=by
  unfold productProfile
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]

/-- The true tensor probability domination of the product polynomial
profile, with all dimensions and all nonnegative measurable data. -/
theorem productProfile_lintegral (n:ℕ)(h:(Fin n → ℝ) → ℝ≥0∞)(hm:Measurable h):
    (∫⁻z,productProfile z*h z) ≤ (16:ℝ≥0∞)^n*(∫⁻z,h z ∂productDyadicProbability n):=by
  induction n with
  |zero => 
    have hEmpty:IsEmpty (Fin 0):=inferInstance
    have hVol:(volume:Measure (Fin 0 → ℝ))=productDyadicProbability 0:=by
      rw [Measure.volume_pi_eq_dirac,show productDyadicProbability 0=Measure.dirac (fun i:Fin 0=> isEmptyElim i) from Measure.pi_of_empty _ _]
    simp [productProfile,hVol]
  |succ n ih => 
    let e:=consSplit n
    let H:ℝ×(Fin n → ℝ) → ℝ≥0∞:=fun z=> h (e.symm z)
    let J:=fun z:Fin n → ℝ=> ∫⁻s:ℝ,H (s,z) ∂dyadicProbability unitRadius
    have hmH:Measurable H:=hm.comp e.symm.measurable
    have hmJ:Measurable J:=hmH.lintegral_prod_left'
    have hV: (∫⁻z:Fin (n+1) → ℝ,productProfile z*h z)=
        ∫⁻z:ℝ×(Fin n → ℝ),polynomialProfile z.1*productProfile z.2*H z ∂(volume:Measure ℝ).prod volume:=by
      let A:=fun z:Fin (n+1) → ℝ=> productProfile z*h z
      have hmeas:Measurable A:=(productProfile_measurable _).mul hm
      rw [←((consSplit_volume n).symm e).lintegral_comp hmeas]
      apply lintegral_congr
      intro z
      unfold A H e
      rw [consSplit_symm_val,productProfile_cons]
    have hP:(∫⁻z:Fin (n+1) → ℝ,h z ∂productDyadicProbability (n+1))=
        ∫⁻z:Fin n → ℝ,J z ∂productDyadicProbability n:=by
      rw [←((consSplit_probability n).symm e).lintegral_comp hm]
      change (∫⁻z:ℝ×(Fin n → ℝ),H z ∂(dyadicProbability unitRadius).prod (productDyadicProbability n))=_
      rw [lintegral_prod_symm H hmH.aemeasurable]
    rw [hV,hP]
    have hmeas:Measurable (fun z:ℝ×(Fin n → ℝ)=> polynomialProfile z.1*productProfile z.2*H z):=
      ((polynomialProfile_measurable.comp measurable_fst).mul ((productProfile_measurable n).comp measurable_snd)).mul hmH
    rw [lintegral_prod_symm _ hmeas.aemeasurable]
    have hPay:∀z:Fin n → ℝ,(∫⁻s:ℝ,polynomialProfile s*productProfile z*H (s,z)) ≤ 16*(productProfile z*J z):=by
      intro z
      have hM:Measurable (fun s:ℝ=> H (s,z)):=hmH.comp (measurable_id.prodMk measurable_const)
      have he:∀s:ℝ,polynomialProfile s*productProfile z*H (s,z)=productProfile z*(polynomialProfile s*H (s,z)):=fun s=> by ring
      simp_rw [he]
      rw [lintegral_const_mul _ (polynomialProfile_measurable.mul hM)]
      refine (mul_le_mul_left' (polynomialProfile_lintegral hM) _).trans_eq ?_
      unfold J
      ring
    refine (lintegral_mono hPay).trans ?_
    rw [lintegral_const_mul _ ((productProfile_measurable n).mul hmJ),pow_succ]
    exact (mul_le_mul_left' (ih J hmJ) _).trans_eq (by ring)

variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℝ V][FiniteDimensional ℝ V][MeasurableSpace V][BorelSpace V]
def productAxisAverage {n:ℕ}(u:Fin n → V)(r:Fin n → PosRadius)(f:V → ℝ≥0∞)(x:V):ℝ≥0∞:=
  ∫⁻z:Fin n → ℝ,f (x+∑i,((r i).val*z i)•u i) ∂productDyadicProbability n
-- Keep scalar multiplication and coordinate products explicit.
lemma productAxisAverage_measurable {n:ℕ}(u:Fin n → V)(r:Fin n → PosRadius){f:V → ℝ≥0∞}(hf:Measurable f):
    Measurable (productAxisAverage u r f):=by
  unfold productAxisAverage
  have hS:Measurable (fun z:V×(Fin n → ℝ)=> ∑i:Fin n,((r i).val*z.2 i)•u i):=
    Finset.univ.measurable_sum (fun i _=> (((measurable_pi_apply i).comp measurable_snd).const_mul _).smul_const _)
  exact (hf.comp (measurable_fst.add hS)).lintegral_prod_right'

/-- The literal product probability average factors into actual
one-coordinate probability averages, with no assumed independence of
the physical directions. -/
lemma productAxisAverage_succ {n:ℕ}(u:Fin (n+1) → V)(r:Fin (n+1) → PosRadius)(f:V → ℝ≥0∞)(hf:Measurable f)(x:V):
    productAxisAverage u r f x=
      positiveAxisConv (dyadicProbability (r 0)) (u 0)
        (productAxisAverage (fun i:Fin n=> u i.succ) (fun i:Fin n=> r i.succ) f) x:=by
  unfold productAxisAverage
  let e:=consSplit n
  let A:=fun z:Fin (n+1) → ℝ=> f (x+∑i:Fin (n+1),((r i).val*z i)•u i)
  have hmA:Measurable A:=hf.comp (measurable_const.add (Finset.univ.measurable_sum
    (fun i _=> ((measurable_pi_apply i).const_mul _).smul_const _)))
  change (∫⁻z,A z ∂productDyadicProbability (n+1))=_
  rw [←((consSplit_probability n).symm e).lintegral_comp hmA]
  let H:ℝ×(Fin n → ℝ) → ℝ≥0∞:=fun z=> A (e.symm z)
  have hmH:Measurable H:=hmA.comp e.symm.measurable
  change (∫⁻z,H z ∂(dyadicProbability unitRadius).prod (productDyadicProbability n))=_
  rw [lintegral_prod H hmH.aemeasurable]
  have he:∀s:ℝ,∀z:Fin n → ℝ,H (s,z)=
      f ((x+((r 0).val*s)•u 0)+∑i:Fin n,((r i.succ).val*z i)•u i.succ):=by
    intro s z
    unfold H A e
    rw [consSplit_symm_val,Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    congr 1
    abel
  simp_rw [he]
  unfold positiveAxisConv
  have hm:Measurable (fun s:ℝ=> ∫⁻z:Fin n → ℝ,f ((x+s•u 0)+∑i:Fin n,((r i.succ).val*z i)•u i.succ) ∂productDyadicProbability n):=
    (productAxisAverage_measurable (fun i:Fin n=> u i.succ) (fun i:Fin n=> r i.succ) hf).comp
      (measurable_const.add (measurable_id.smul_const _))
  rw [←lintegral_map hm (show Measurable (fun s:ℝ=> (r 0).val*s) from measurable_const.mul measurable_id),dyadicProbability_scale (r 0)]

end
end Directional
