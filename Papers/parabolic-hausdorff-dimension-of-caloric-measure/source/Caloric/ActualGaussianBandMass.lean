import Caloric.ActualSpatialGaussianSmall
import Caloric.ActualGaussianShiftL1

/-! Actual Gaussian mass of a union of bands around the two
separated families in the literal Cantor construction. The pointwise
Gaussian count is integrated after translating EACH band, with no
assumption that the band events are disjoint. -/
noncomputable section
open scoped ENNReal NNReal BigOperators Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Finset Function

lemma GaussianBand_transport {h:ℝ≥0}(hh:0<h)(c x:ℝ){a:ℝ}(ha:0≤a):
    (∫⁻ y in Icc (c-a) (c+a),ENNReal.ofReal (releaseGaussian h (y-x)))=
      ∫⁻ v in Icc (-a) a,ENNReal.ofReal (releaseGaussian h (c+v-x)) := by
  let F(y:ℝ):=ENNReal.ofReal (releaseGaussian h (y-x))
  let G(v:ℝ):=c+v
  have hG:=measurePreserving_add_left (volume:Measure ℝ) c
  have hF:Measurable F:=ENNReal.measurable_ofReal.comp (by unfold releaseGaussian;fun_prop)
  have hA:MeasurableSet (Icc (c-a) (c+a)):=measurableSet_Icc
  have hPre:G ⁻¹'(Icc (c-a) (c+a))=Icc (-a) a := by
    ext v;change c-a≤c+v∧c+v≤c+a↔-a≤v∧v≤a
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  change (∫⁻ y,F y∂volume.restrict (Icc (c-a) (c+a)))=
    ∫⁻v,F (G v)∂volume.restrict (Icc (-a) a)
  have hMap:(∫⁻y,F y∂(Measure.map G volume).restrict (Icc (c-a) (c+a)))=
      ∫⁻v,F (G v)∂volume.restrict (Icc (-a) a) := by
    rw [Measure.restrict_map hG.measurable hA,hPre,lintegral_map hF hG.measurable]
  rw [hG.map_eq] at hMap
  exact hMap

/-- Generic true band union bound for an arbitrary finite point family
with a uniform translated Gaussian-count bound. -/
theorem actual_Gaussian_band_union_bound {E:Type*}[Fintype E]{h:ℝ≥0}(hh:0<h)
    (x:E→ℝ)(y:ℝ){a K:ℝ}(ha:0≤a)(hK:0≤K)
    (hCount:∀v:ℝ,(∑e:E,releaseGaussian h (x e-v))≤K):
    (∫⁻u in ⋃e:E,Icc (x e-a) (x e+a),ENNReal.ofReal (releaseGaussian h (u-y)))≤
      ENNReal.ofReal (2*a*K) := by
  classical
  let F(u:ℝ):=ENNReal.ofReal (releaseGaussian h (u-y))
  have hF:Measurable F:=ENNReal.measurable_ofReal.comp (by unfold releaseGaussian;fun_prop)
  have hUn:MeasurableSet (⋃e:E,Icc (x e-a) (x e+a)):=MeasurableSet.iUnion fun e=>measurableSet_Icc
  have h1:(∫⁻u in ⋃e:E,Icc (x e-a) (x e+a),F u)≤
      ∑e:E,∫⁻u in Icc (x e-a) (x e+a),F u := by
    exact (lintegral_iUnion_le (fun e:E=>Icc (x e-a) (x e+a)) F).trans_eq (tsum_fintype _)
  apply h1.trans
  unfold F
  simp_rw [GaussianBand_transport hh _ _ ha]
  let g(e:E)(v:ℝ):ℝ≥0∞:=ENNReal.ofReal (releaseGaussian h (x e+v-y))
  have hg:∀e:E,Measurable (g e):=fun e=>ENNReal.measurable_ofReal.comp (by unfold releaseGaussian;fun_prop)
  change (∑e:E,∫⁻v in Icc (-a) a,g e v)≤_
  rw [←MeasureTheory.lintegral_finsetSum (f:=g) Finset.univ (fun e _=>hg e)]
  calc
    _≤∫⁻v in Icc (-a) a,ENNReal.ofReal K:=by
      apply lintegral_mono
      intro v
      simp only [g,Finset.sum_apply]
      rw [←ENNReal.ofReal_sum_of_nonneg (fun e _=>releaseGaussian_nonneg _ _)]
      exact ENNReal.ofReal_le_ofReal (by simpa [show ∀e:E,x e+v-y=x e-(y-v) by intro e;ring] using hCount (y-v))
    _=_:=by
      rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc,show a- -a=2*a by ring,
        ←ENNReal.ofReal_mul hK]
      congr 1;ring

/-- The true source Gaussian band mass for all original representative
choices and h≤1: radius a has mass at most 8a/√h. -/
theorem actual_cantor_Gaussian_bands {ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3)
    (hSep:2*ρ≤(1/2:ℝ)^18){k:ℕ}(hk:0<k)
    (x:(Fin k→Bool)→ℝ)(hx:∀e,x e∈rescaledCantorPiece ((1/2:ℝ)^18) ρ e)
    (y:ℝ){h:ℝ≥0}(hh:0<h)(hh1:h≤1){a:ℝ}(ha:0≤a):
    (∫⁻u in ⋃e:Fin k→Bool,Icc (x e-a) (x e+a),ENNReal.ofReal (releaseGaussian h (u-y)))≤
      ENNReal.ofReal (8*a/√(h:ℝ)) := by
  have hCount(v:ℝ):(∑e:Fin k→Bool,releaseGaussian h (x e-v))≤4*(h:ℝ)^(-1/2:ℝ):=
    actual_cantor_gaussian_small hρ hρ3 hSep hk x hx v (show (0:ℝ)<h from hh)
      (show (h:ℝ)≤1 from hh1) le_rfl
  have hB:=actual_Gaussian_band_union_bound hh x y ha (by positivity) hCount
  apply hB.trans_eq
  congr 1
  rw [show (-1/2:ℝ)= -(1/2) by ring,Real.rpow_neg (show (0:ℝ)≤h from hh.le),←sqrt_eq_rpow]
  ring

/-- Sum of variable shifts on ANY finite disjoint family of measurable
aligned gaps, using the actual integrated derivative envelope.
The subintervals do not need to cover the entire line. -/
theorem actual_batch_Gaussian_alignment_error {E:Type*}[Fintype E]
    {h:ℝ≥0}(hh:0<h){a:ℝ}(ha:0≤a)(D:E→Set ℝ)
    (hD:∀e,MeasurableSet (D e))(hDis:Pairwise (Disjoint on D))
    (s:E→ℝ)(hs:∀e,|s e|≤a)(x:ℝ):
    (∑e:E,∫⁻u in D e,ENNReal.ofReal |releaseGaussian h (u-x+s e)-releaseGaussian h (u-x)|)≤
      ENNReal.ofReal (2*a/√(π*(h:ℝ))) := by
  classical
  let F(u:ℝ):=releaseGaussianShiftEnvelope h a (u-x)
  have hF:Measurable F:=by
    have hM:Measurable (fun v:ℝ×ℝ=>ENNReal.ofReal |releaseGaussianDerivative h (v.1-x+v.2)|):=
      ENNReal.measurable_ofReal.comp (by unfold releaseGaussianDerivative releaseGaussian;fun_prop)
    exact hM.lintegral_prod_right' (ν:=volume.restrict (Icc (-a) a))
  calc
    _≤∑e:E,∫⁻u in D e,F u:=Finset.sum_le_sum fun e _=>setLIntegral_mono' (hD e) fun u _=>
      actual_Gaussian_shift_envelope hh ha (u-x) (s e) (hs e)
    _=∫⁻u in ⋃e:E,D e,F u:=by
      rw [lintegral_iUnion hD hDis]
      exact (tsum_fintype _).symm
    _≤∫⁻u,F u:=lintegral_mono' Measure.restrict_le_self le_rfl
    _≤_:=by
      let G(v:ℝ):=releaseGaussianShiftEnvelope h a v
      have hG:Measurable G:=by
        have hM:Measurable (fun v:ℝ×ℝ=>ENNReal.ofReal |releaseGaussianDerivative h (v.1+v.2)|):=
          ENNReal.measurable_ofReal.comp (by unfold releaseGaussianDerivative releaseGaussian;fun_prop)
        exact hM.lintegral_prod_right' (ν:=volume.restrict (Icc (-a) a))
      have hP:=measurePreserving_add_right (volume:Measure ℝ) (-x)
      have he:(∫⁻u,F u)=∫⁻v,G v:=by
        change (∫⁻u,G (u-x))=_
        simp_rw [sub_eq_add_neg]
        rw [←lintegral_map hG hP.measurable,hP.map_eq]
      rw [he]
      exact actual_Gaussian_shift_envelope_lintegral hh ha

end Caloric.Actual
