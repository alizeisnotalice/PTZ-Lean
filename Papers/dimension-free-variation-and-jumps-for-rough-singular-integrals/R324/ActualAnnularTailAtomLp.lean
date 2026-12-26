import R324.ActualGaugeLimitLp
import R324.ActualProbabilityShiftLp
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3500000
variable {N:ℕ}
lemma actual_longAtom_class_Lp {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ)(hLA:annularL1 K≤1)(hAtom:annularL2 K≤(2:ℝ≥0∞)^m)
    (kind:Fin 3)(S:Finset ℤ)(l:Time N→ℤ)(hl:StrictMono l){f:Plane→ℂ}(hf:FourierFunctionClass f)
    {p q lam:ℝ}(hp:1<p)(hq:2<q)(hlam:0<lam):
    (∫⁻x,(pathNorm kind q lam (fun i=>annularTail K S (l i) f x))^p)≤
      (longAtomNormC kind p q*((m:ℝ≥0∞)+1))^p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  let a:=fun n x i=>∑h∈centeredOffsets n,doubleLocalizedTail K S h (l i) f x
  let b:=fun x i=>(3:ℝ)•annularTail K S (l i) f x
  have hB:BoundedData volume f:=⟨hf.continuous.measurable,hf.integrable,hf.bounded.choose,
      le_trans (norm_nonneg (f 0)) (hf.bounded.choose_spec 0),hf.bounded.choose_spec⟩
  have hma:∀n i,Measurable (fun x=>a n x i):=fun n i=>Finset.measurable_sum _ (fun h _=>
    (doubleLocalizedTotal_boundedData hmK hK (S.filter fun j=>l i≤j) h hB).1)
  have hAE:∀ᵐx:Plane ∂volume,∀i,Tendsto (fun n=>a n x i) atTop (𝓝 (b x i)):=by
    apply Eventually.of_forall
    intro x i
    simpa [a,b,Complex.real_smul] using actual_doubleOffset_tendsto hmK hK hZero S (l i) hf x
  have h:=actual_gauge_path_ae_limit volume kind a b hma hAE (p:=p) (q:=q) (lam:=3*lam)
    (by linarith) hq (by positivity) _ (fun n=>actual_doubleSummedOffset_Lp hmK hK hZero m hLA hAtom kind S (centeredOffsets n) l hl hB hp hq (by positivity))
  refine (lintegral_mono (fun x=>?_)).trans h
  unfold b
  rw [pathNorm_scale kind q lam _ (by norm_num:0<(3:ℝ)) hq]
  exact ENNReal.rpow_le_rpow (le_mul_of_one_le_left' (by norm_num)) (by linarith)
lemma annularTail_measurable_actual {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(l:ℤ){f:Plane→ℂ}(hmf:Measurable f):Measurable (annularTail K S l f):=
  Finset.measurable_sum _ (fun j _=>actualAnnulusAt_measurable hmK hK _ hmf)
lemma annularTail_actual_ae_limit {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(S:Finset ℤ)(l:ℤ)
    (g:ℕ→Plane→ℂ)(f:Plane→ℂ)(hmg:∀n,Measurable (g n))(hmf:Measurable f){M:ℝ}(hM:∀n x,‖g n x‖≤M)
    (hLim:∀ᵐx:Plane ∂volume,Tendsto (fun n=>g n x) atTop (𝓝 (f x))):
    ∀ᵐx:Plane ∂volume,Tendsto (fun n=>annularTail K S l (g n) x) atTop (𝓝 (annularTail K S l f x)):=by
  letI:SigmaFinite annulusParamMeasure:=by unfold annulusParamMeasure;infer_instance
  have hEach:∀j:ℤ,∀ᵐx:Plane ∂volume,Tendsto (fun n=>dyadicAnnulusOperator K j (g n) x) atTop (𝓝 (dyadicAnnulusOperator K j f x)):=by
    intro j
    exact actual_shiftConvolution_ae_limit annulusParamMeasure (annulusWeight_measurable hmK) (annulusWeight_integrable hmK hK)
      (annulusShift_measurable _) g f hmg hmf hM hLim
  filter_upwards [ae_all_iff.mpr hEach] with x hx
  unfold annularTail dyadicAnnuliSum
  exact tendsto_finset_sum _ (fun j _=>hx j)

/-- Genuine cancellation atom bound on arbitrary bounded integrable
data, every finite strict list of dyadic truncation labels. -/
theorem actual_longAtom_bounded_Lp {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ)(hLA:annularL1 K≤1)(hAtom:annularL2 K≤(2:ℝ≥0∞)^m)
    (kind:Fin 3)(S:Finset ℤ)(l:Time N→ℤ)(hl:StrictMono l){f:Plane→ℂ}(hf:BoundedData volume f)
    {p q lam:ℝ}(hp:1<p)(hq:2<q)(hlam:0<lam):
    (∫⁻x,(pathNorm kind q lam (fun i=>annularTail K S (l i) f x))^p)≤
      (longAtomNormC kind p q*((m:ℝ≥0∞)+1))^p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  obtain ⟨hmf,hif,M,hM,hB⟩:=hf
  let g:=inputMollified f
  have hmg:∀n,Measurable (g n):=fun n=>(inputMollifiedSchwartz hmf hB n).continuous.measurable
  have hBg:∀n x,‖g n x‖≤M:=fun n=>inputMollified_bound hmf hB n
  let a:=fun n x i=>annularTail K S (l i) (g n) x
  let b:=fun x i=>annularTail K S (l i) f x
  have hma:∀n i,Measurable (fun x=>a n x i):=fun n i=>annularTail_measurable_actual hmK hK S (l i) (hmg n)
  have hAE:∀ᵐx:Plane ∂volume,∀i,Tendsto (fun n=>a n x i) atTop (𝓝 (b x i)):=
    ae_all_iff.mpr (fun i=>annularTail_actual_ae_limit hmK hK S (l i) g f hmg hmf hBg (actual_inputMollified_ae_tendsto hmf hB))
  refine actual_gauge_path_ae_limit volume kind a b hma hAE (by linarith) hq hlam _ (fun n=>?_)
  exact (actual_longAtom_class_Lp hmK hK hZero m hLA hAtom kind S l hl
    (fourierFunction_schwartz (inputMollifiedSchwartz hmf hB n)) hp hq hlam).trans
    (mul_le_mul_left' (actual_inputMollified_Lp_contraction hmf n (p:=p) hp.le) _)
end
end R324
