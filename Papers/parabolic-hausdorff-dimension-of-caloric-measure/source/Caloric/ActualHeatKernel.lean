import Caloric.ActualWienerProduct
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Actual product Gaussian law, transported to ordinary Euclidean
Lebesgue measure, with generator Δ and the exact heat density of the
public manuscript. Draft. -/
noncomputable section
open scoped ENNReal NNReal Topology BigOperators MeasureTheory
namespace Caloric.Actual
open Set Filter Real MeasureTheory ProbabilityTheory

/-- Real heat kernel extended by zero for nonpositive time. -/
def heatKernel {n : ℕ} (x : Spatial n) (t : ℝ) : ℝ :=
  if 0<t then (4*π*t)^(-(n:ℝ)/2)*exp (-‖x‖^2/(4*t)) else 0

theorem heatKernel_nonneg {n : ℕ} (x : Spatial n) (t : ℝ) :
    0≤heatKernel x t := by
  unfold heatKernel
  split_ifs with ht
  · positivity
  · exact le_rfl

theorem heatKernel_pos {n : ℕ} (x : Spatial n) {t : ℝ} (ht : 0<t) :
    0<heatKernel x t := by
  simp only [heatKernel,if_pos ht]
  positivity

theorem heatKernel_measurable {n : ℕ} :
    Measurable (fun z : Spatial n×ℝ=>heatKernel z.1 z.2) := by
  unfold heatKernel
  exact Measurable.ite (measurableSet_lt measurable_const measurable_snd)
    (by fun_prop) measurable_const

theorem heatKernel_le_prefactor {n : ℕ} (x : Spatial n) {t : ℝ} (ht : 0<t) :
    heatKernel x t≤(4*π*t)^(-(n:ℝ)/2) := by
  rw [heatKernel,if_pos ht]
  apply mul_le_of_le_one_right (by positivity)
  rw [←Real.exp_zero,Real.exp_le_exp]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

/-- Finite-dimensional product Tonelli formula, proved using the
measurable coordinate splitting and true finite product measures. -/
theorem lintegral_fin_product {n : ℕ} (μ : Fin n→Measure ℝ)
    [∀ i,SigmaFinite (μ i)] (f : Fin n→ℝ→ℝ≥0∞) (hf : ∀ i,Measurable (f i)) :
    (∫⁻ x : Fin n→ℝ,∏ i,f i (x i) ∂Measure.pi μ)=∏ i,∫⁻ x,f i x ∂μ i := by
  induction n with
  | zero =>
    simp [Measure.pi_of_empty]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>ℝ) 0
    have he := measurePreserving_piFinSuccAbove μ (0:Fin (n+1))
    let μ' : Fin n→Measure ℝ := fun i=>μ ((0:Fin (n+1)).succAbove i)
    let f' : Fin n→ℝ→ℝ≥0∞ := fun i=>f ((0:Fin (n+1)).succAbove i)
    let G : ℝ×(Fin n→ℝ)→ℝ≥0∞ := fun w=>f 0 w.1*∏ i,f' i (w.2 i)
    have hG : Measurable G := by
      unfold G f'
      apply Measurable.mul
      · exact (hf 0).comp measurable_fst
      · exact Finset.measurable_prod _ (fun i _=>(hf _).comp ((measurable_pi_apply _).comp measurable_snd))
    have hcomp : (fun x : Fin (n+1)→ℝ=>∏ i,f i (x i))=G∘e := by
      funext x
      unfold G e f'
      rw [(0:Fin (n+1)).prod_univ_succAbove]
      rfl
    rw [hcomp,lintegral_comp hG e.measurable]
    change (∫⁻ w,G w ∂Measure.map (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>ℝ) 0) (Measure.pi μ))=_
    rw [he.map_eq]
    have hprod : Measurable (fun x : Fin n→ℝ=>∏ i,f' i (x i)) :=
      Finset.measurable_prod _ (fun i _=>(hf _).comp (measurable_pi_apply _))
    unfold G
    rw [lintegral_prod_mul (by exact (hf 0).aemeasurable) hprod.aemeasurable]
    rw [ih μ' f' (fun i=>hf _),(0:Fin (n+1)).prod_univ_succAbove]

/-- Product Gaussian measure equals Lebesgue measure weighted by the
actual product of its one-dimensional densities. -/
theorem gaussianProduct_withDensity (n : ℕ) (m : Fin n→ℝ) {t : ℝ≥0} (ht : 0<t) :
    Measure.pi (fun i : Fin n=>gaussianReal (m i) (2*t))=
      (volume : Measure (Fin n→ℝ)).withDensity
        (fun x=>∏ i,gaussianPDF (m i) (2*t) (x i)) := by
  apply Measure.pi_eq
  intro S hS
  rw [withDensity_apply _ (MeasurableSet.univ_pi hS)]
  rw [volume_pi,Measure.restrict_pi_pi]
  rw [lintegral_fin_product (fun i=>(volume : Measure ℝ).restrict (S i))
    (fun i=>gaussianPDF (m i) (2*t)) (fun _=>measurable_gaussianPDF _ _)]
  congr 1
  funext i
  rw [gaussianReal_of_var_ne_zero _ (by positivity : (2*t:ℝ≥0)≠0),
    withDensity_apply _ (hS i)]

/-- Exact identity of the true physical heat density and the product
of the N real Gaussian densities of variance 2t. -/
theorem heatKernel_eq_product {n : ℕ} (x : Spatial n) {t : ℝ≥0} (ht : 0<t) :
    ENNReal.ofReal (heatKernel x (t:ℝ))=∏ i : Fin n,gaussianPDF 0 (2*t) (x i) := by
  have htR : 0<(t:ℝ) := by exact_mod_cast ht
  rw [heatKernel,if_pos htR]
  simp only [gaussianPDF_def,gaussianPDFReal_def,NNReal.coe_mul,NNReal.coe_ofNat,sub_zero]
  rw [←ENNReal.ofReal_prod_of_nonneg (fun i _=>by positivity)]
  congr 1
  have hC : 0<4*π*(t:ℝ) := by positivity
  have hfour : 2*π*(2*(t:ℝ))=4*π*(t:ℝ) := by ring
  simp_rw [hfour,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,←Real.exp_sum]
  have hsum : ∑ i : Fin n,x i ^ 2=‖x‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs,sq_abs]
  have hex : (∑ i : Fin n,-(x i)^2/(2*(2*(t:ℝ))))=-‖x‖^2/(4*(t:ℝ)) := by
    rw [←Finset.sum_div,Finset.sum_neg_distrib,hsum]
    congr 1
    ring
  rw [hex]
  have hPow : (√(4*π*(t:ℝ)))⁻¹^n=(4*π*(t:ℝ))^(-(n:ℝ)/2) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_neg hC.le,←Real.rpow_natCast,←Real.rpow_mul hC.le]
    congr 1
    ring
  rw [hPow]

/-- Free position law of the actual continuous-path particle
X+√2B_t. The proof uses the already-constructed coordinate Wiener
law; not a postulated transition density. -/
theorem freeCoords_law {n : ℕ} {P : Measure (SpatialPath n)} (hP : WienerLaw P)
    (x : Spatial n) (t : ℝ≥0) :
    Measure.map (fun p : SpatialPath n=>fun i : Fin n=>
      x i+√(2:ℝ)*p t i) P=Measure.pi (fun i=>gaussianReal (x i) (2*t)) := by
  letI := hP.probability
  have hInd := (iIndepFun_iff_map_fun_eq_pi_map (fun i : Fin n=>
    (scalarPath_measurable i).aemeasurable)).mp hP.independent
  let g (p : Fin n→RealPath) (i : Fin n) := x i+√(2:ℝ)*p i t
  have hg : Measurable g := measurable_pi_iff.mpr (fun i=>by
    unfold g
    exact measurable_const.add (measurable_const.mul ((ContinuousMap.measurable_eval t).comp (measurable_pi_apply i))))
  have hm : Measurable (fun p : SpatialPath n=>fun i : Fin n=>scalarPath i p) :=
    measurable_pi_iff.mpr scalarPath_measurable
  have he : (fun p : SpatialPath n=>fun i : Fin n=>x i+√(2:ℝ)*p t i)=
      g∘(fun p=>fun i=>scalarPath i p) := rfl
  rw [he,←Measure.map_map hg hm,hInd]
  have hLaw (i : Fin n) : Measure.map (fun p : RealPath=>x i+√(2:ℝ)*p t)
      (Measure.map (scalarPath i) P)=gaussianReal (x i) (2*t) := by
    have hReal : Measurable (fun p : RealPath=>x i+√(2:ℝ)*p t) :=
      measurable_const.add (measurable_const.mul (ContinuousMap.measurable_eval t))
    have hEval : Measurable (fun p : SpatialPath n=>p t i) :=
      (PiLp.continuous_apply 2 (fun _ : Fin n=>ℝ) i).measurable.comp (ContinuousMap.measurable_eval t)
    rw [Measure.map_map hReal (scalarPath_measurable i)]
    have he' : (fun p : RealPath=>x i+√(2:ℝ)*p t)∘scalarPath i=
        (fun u=>x i+√(2:ℝ)*u)∘(fun p=>p t i) := rfl
    rw [he',←Measure.map_map (by fun_prop) hEval,
      ((hP.scalarBrownian i).hasLaw_eval t).map_eq]
    have he'' : (fun u : ℝ=>x i+√(2:ℝ)*u)=
        (fun u=>x i+u)∘(fun u=>√(2:ℝ)*u) := rfl
    rw [he'',←Measure.map_map (by fun_prop) (by fun_prop),
      gaussianReal_map_const_mul,gaussianReal_map_const_add,mul_zero,zero_add]
    congr 2
    apply NNReal.eq
    simp [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  letI (i : Fin n) : SigmaFinite (Measure.map (fun p : RealPath=>x i+√(2:ℝ)*p t)
    (Measure.map (scalarPath i) P)) := by rw [hLaw];infer_instance
  change Measure.map (fun p i=> (fun q : RealPath=>x i+√(2:ℝ)*q t) (p i)) (Measure.pi _) = _
  rw [Measure.pi_map_pi (f:=fun i (q : RealPath)=>x i+√(2:ℝ)*q t)
    (fun i=>((measurable_const.add (measurable_const.mul (ContinuousMap.measurable_eval t)) : Measurable (fun q : RealPath=>x i+√(2:ℝ)*q t))).aemeasurable)]
  simp_rw [hLaw]


/-- The actual physical Euclidean transition law is exactly the
heat kernel against genuine Lebesgue measure. -/
theorem freePosition_heatLaw {n : ℕ} {P : Measure (SpatialPath n)} (hP : WienerLaw P)
    (x : Spatial n) {t : ℝ≥0} (ht : 0<t) :
    Measure.map (fun p : SpatialPath n=>x+√(2:ℝ) • p t) P=
      (volume : Measure (Spatial n)).withDensity
        (fun y=>ENNReal.ofReal (heatKernel (y-x) (t:ℝ))) := by
  let e := MeasurableEquiv.toLp 2 (Fin n→ℝ)
  let C (p : SpatialPath n) (i : Fin n) := x i+√(2:ℝ)*p t i
  have hC : Measurable C := measurable_pi_iff.mpr (fun i=>by
    unfold C
    exact measurable_const.add (measurable_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin n=>ℝ) i).measurable.comp (ContinuousMap.measurable_eval t))))
  have he : (fun p : SpatialPath n=>x+√(2:ℝ) • p t)=e∘C := by
    funext p
    ext i
    rfl
  rw [he,←Measure.map_map e.measurable hC,freeCoords_law hP x t,
    gaussianProduct_withDensity n (fun i=>x i) ht]
  let H (y : Spatial n) := ENNReal.ofReal (heatKernel (y-x) (t:ℝ))
  have hH : Measurable H :=
    ENNReal.measurable_ofReal.comp (heatKernel_measurable.comp
      ((continuous_id.sub continuous_const).measurable.prodMk measurable_const))
  ext E hE
  rw [Measure.map_apply e.measurable hE,
    withDensity_apply _ (e.measurable hE),withDensity_apply _ hE,
    ←lintegral_indicator (e.measurable hE),←lintegral_indicator hE]
  have hf : (e ⁻¹' E).indicator (fun q : Fin n→ℝ=>∏ i,gaussianPDF (x i) (2*t) (q i))=
      E.indicator H∘e := by
    funext q
    by_cases hq : e q∈E
    · rw [indicator_of_mem (show q∈e ⁻¹' E from hq)]
      simp only [Function.comp_apply,indicator_of_mem hq,H]
      rw [heatKernel_eq_product _ ht]
      apply Finset.prod_congr rfl
      intro i hi
      change gaussianPDF (x i) (2*t) (q i)=gaussianPDF 0 (2*t) (q i-x i)
      unfold gaussianPDF
      rw [gaussianPDFReal_sub,zero_add]
    · rw [indicator_of_notMem (show q∉e ⁻¹' E from hq)]
      simp [hq]
  rw [hf,lintegral_comp (hH.indicator hE) e.measurable]
  have hV : Measure.map e (volume : Measure (Fin n→ℝ))=volume :=
    (PiLp.volume_preserving_toLp (Fin n)).map_eq
  rw [hV]

theorem heatKernel_lintegral_one {n : ℕ} {t : ℝ≥0} (ht : 0<t) :
    (∫⁻ y : Spatial n,ENNReal.ofReal (heatKernel y (t:ℝ)))=1 := by
  have h := freePosition_heatLaw (wienerLaw_actual n) (0:Spatial n) ht
  have h' := congrArg (fun μ : Measure (Spatial n)=>μ univ) h
  have hm : Measurable (fun p : SpatialPath n=>(0:Spatial n)+√(2:ℝ) • p t) := by
    change Measurable ((fun _ : SpatialPath n => (0:Spatial n)) +
      (√(2:ℝ) • (fun p : SpatialPath n=>p t)))
    exact measurable_const.add ((ContinuousMap.measurable_eval t).const_smul (√(2:ℝ)))
  rw [Measure.map_apply hm MeasurableSet.univ,preimage_univ,measure_univ,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h'
  simpa using h'.symm

end Caloric.Actual
