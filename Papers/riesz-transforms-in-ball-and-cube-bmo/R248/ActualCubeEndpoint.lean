import R248.ActualCubeAffine
import R248.ActualCubeConstants

/-! Actual full cube atom endpoint and sharp-order upper bound on the
genuine bounded L² truncation class. The arbitrary bounded-data local
extension is handled separately. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset Complex Metric
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2200000

def normalizedAtomComponent {d:ℕ} (S:Set (Space d)) (A:Fin d→L2Space d) (c:Space d) (r:ℝ)
    (L:ℂ→L[ℝ]ℝ) (i:Fin d):R245.HeatSpace d→ℝ:=
    normalizedAffineDatum (fun x=>L (atomRep S (A i) x)) c r

theorem normalizedAtomComponent_actual {d:ℕ} (c:Space d) {r:ℝ} (hr:0<r)
    {A:Fin d→L2Space d} (hA:IsBMOAtom (geometricRegion .cube c r) A)
    (L:ℂ→L[ℝ]ℝ) (hL:∀ z,|L z|≤‖z‖):
    (∀ i,Measurable (normalizedAtomComponent (geometricRegion .cube c r) A c r L i)) ∧
    (∀ i,Integrable (normalizedAtomComponent (geometricRegion .cube c r) A c r L i) (cubeProb d)) ∧
    (∀ i,Integrable (fun y=>(normalizedAtomComponent (geometricRegion .cube c r) A c r L i y)^2) (cubeProb d)) ∧
    (∀ i,∫ y,normalizedAtomComponent (geometricRegion .cube c r) A c r L i y ∂cubeProb d=0) ∧
    (∑ i:Fin d,∫ y,(normalizedAtomComponent (geometricRegion .cube c r) A c r L i y)^2 ∂cubeProb d)≤1:=by
  let S:=geometricRegion .cube c r
  let f:=fun i:Fin d=>fun x=>L (atomRep S (A i) x)
  let q:=normalizedAtomComponent S A c r L
  have hS:MeasurableSet S:=(geometricRegion_closed .cube c r).measurableSet
  have hp:=region_volume_pos_finite .cube c r hr
  have hf:∀ i:Fin d,Measurable (f i):=fun i=>L.continuous.measurable.comp (atomRep_measurable hS (A i))
  have hI (i:Fin d):Integrable (f i):=
    L.integrable_comp (atomRep_integrable hS hp.2 hA i)
  have hA2 (i:Fin d):Integrable (fun x=>‖atomRep S (A i) x‖^2):=
    (l2_norm_sq_integrable (A i)).congr ((atomRep_ae hA i).symm.mono (fun x h=>congrArg (fun z:ℂ=>‖z‖^2) h))
  have hf2 (i:Fin d):Integrable (fun x=>(f i x)^2):=by
    apply (hA2 i).mono' ((hf i).pow_const (2:ℕ)).aestronglyMeasurable
    exact Eventually.of_forall fun x=>by
      rw [Real.norm_of_nonneg (sq_nonneg _),←sq_abs (f i x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hL _) 2
  have hs:∀ i:Fin d,∀ y,y∉S→f i y=0:=by
    intro i y hy
    unfold f atomRep
    rw [indicator_of_notMem hy,map_zero]
  have hZ:∀ i:Fin d,∫ x,f i x=0:=by
    intro i
    unfold f
    rw [L.integral_comp_comm (atomRep_integrable hS hp.2 hA i),atomRep_integral_zero hS hA i,map_zero]
  refine ⟨(fun i=>normalizedAffineDatum_measurable (hf i) c r),
    (fun i=>normalizedAffineDatum_integrable (hI i) (hf i) c hr (hs i)),
    (fun i=>normalizedAffineDatum_sq_integrable (hf2 i) (hf i) c hr (hs i)),?_,?_⟩
  · intro i
    exact (normalizedAffineDatum_mean c hr (hs i)).trans (hZ i)
  · have H:∀ i:Fin d,(∫ y,(q i y)^2 ∂cubeProb d)=(2*r)^d*∫ x,(f i x)^2:=fun i=>normalizedAffineDatum_square c hr (hs i)
    have hEn:∀ i:Fin d,(∫ x,(f i x)^2)≤‖A i‖^2:=by
      intro i
      rw [l2_norm_sq_integral]
      calc
        _≤∫ x,‖atomRep S (A i) x‖^2:=integral_mono (hf2 i) (hA2 i)
          (fun x=>by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hL (atomRep S (A i) x)) 2)
        _=_:=integral_congr_ae ((atomRep_ae hA i).mono (fun x h=>congrArg (fun z:ℂ=>‖z‖^2) h))
    change (∑ i,∫ y,(q i y)^2 ∂cubeProb d)≤_
    simp_rw [H,←Finset.mul_sum]
    have hVol:0<(2*r)^d:=by positivity
    have hSum:=hA.2.2
    rw [cubeRegion_volume_real c hr] at hSum
    calc
      _≤(2*r)^d*∑ i,‖A i‖^2:=mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _=>hEn i) hVol.le
      _≤(2*r)^d*((2*r)^d)⁻¹:=mul_le_mul_of_nonneg_left hSum hVol.le
      _=_:=mul_inv_cancel₀ hVol.ne'

theorem classical_convolution_integrand {d:ℕ} {f:Space d→ℂ} (hf:Integrable f) (hfm:Measurable f)
    (i:Fin d) (x:Space d) {δ:ℝ} (hδ:0<δ) (hsep:∀ y,f y≠0→δ≤‖x-y‖):
    Integrable (fun y=>classicalKernel i (x-y)*f y):=by
  apply (hf.norm.const_mul (rieszConstant d/δ^d)).mono' ((classicalKernel_measurable i).comp (measurable_const.sub measurable_id) |>.mul hfm).aestronglyMeasurable
  exact Eventually.of_forall fun y=>by
    by_cases hy:f y=0
    · simp [hy]
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (classicalKernel_far_norm i _ hδ (hsep y hy)) (norm_nonneg _)

theorem complex_normalized_atom_exterior {n:ℕ} (c:Space (n+1)) {r:ℝ} (hr:0<r)
    {A:Fin (n+1)→L2Space (n+1)} (hA:IsBMOAtom (geometricRegion .cube c r) A):
    ∫⁻ x in physicalCubeExterior (n+1),ENNReal.ofReal
       ‖∑ i,convolution (classicalKernel i) (affineScaled (atomRep (geometricRegion .cube c r) (A i)) c r) x‖≤
      2*(ENNReal.ofReal (Real.sqrt Real.pi)⁻¹*cubeWholeTimeBound (n+1)):=by
  let d:=n+1
  let S:=geometricRegion .cube c r
  let Qr:=normalizedAtomComponent S A c r Complex.reCLM
  let Qi:=normalizedAtomComponent S A c r Complex.imCLM
  obtain ⟨hrm,hri,hri2,hrz,hrE⟩:=normalizedAtomComponent_actual c hr hA Complex.reCLM Complex.abs_re_le_norm
  obtain ⟨him,hii,hii2,hiz,hiE⟩:=normalizedAtomComponent_actual c hr hA Complex.imCLM Complex.abs_im_le_norm
  have Hr:=normalized_cube_unbounded_classical_exterior Qr hrm hri hri2 hrz hrE
  have Hi:=normalized_cube_unbounded_classical_exterior Qi him hii hii2 hiz hiE
  have hS:∀ i:Fin d,∀ y,y∉S→atomRep S (A i) y=0:=fun i y hy=>indicator_of_notMem hy _
  have he:∀ i:Fin d,∀ x:Space d,affineScaled (atomRep S (A i)) c r x=
      euclideanCubeInput (Qr i) x+Complex.I*euclideanCubeInput (Qi i) x:=by
    intro i x
    have hR:=normalizedAffineDatum_input_eq (f:=fun z=>(atomRep S (A i) z).re) c hr (fun y hy=>by dsimp only;rw [hS i y hy];rfl) x
    have hI:=normalizedAffineDatum_input_eq (f:=fun z=>(atomRep S (A i) z).im) c hr (fun y hy=>by dsimp only;rw [hS i y hy];rfl) x
    unfold affineScaled euclideanCubeInput Qr Qi normalizedAtomComponent
    change (r^d:ℝ) • atomRep S (A i) (c+r • x)=
      (↑(cubeInput (normalizedAffineDatum (fun y=>(atomRep S (A i) y).re) c r) (heatCoordEquiv d x)):ℂ)+
        Complex.I*(↑(cubeInput (normalizedAffineDatum (fun y=>(atomRep S (A i) y).im) c r) (heatCoordEquiv d x)):ℂ)
    rw [hR,hI]
    apply Complex.ext <;> simp [d,Complex.mul_re,Complex.mul_im,Complex.real_smul] <;> ring
  have hPair:∀ x∈physicalCubeExterior d,
      ‖∑ i:Fin d,convolution (classicalKernel i) (affineScaled (atomRep S (A i)) c r) x‖≤
        ‖∑ i:Fin d,convolution (classicalKernel i) (euclideanCubeInput (Qr i)) x‖+
        ‖∑ i:Fin d,convolution (classicalKernel i) (euclideanCubeInput (Qi i)) x‖:=by
    intro x hx
    have hEq:∀ i:Fin d,convolution (classicalKernel i) (affineScaled (atomRep S (A i)) c r) x=
        convolution (classicalKernel i) (euclideanCubeInput (Qr i)) x+
        Complex.I*convolution (classicalKernel i) (euclideanCubeInput (Qi i)) x:=by
      intro i
      simp_rw [convolution_commute_source,he,mul_add,show ∀ y:Space d,
        classicalKernel i (x-y)*(Complex.I*euclideanCubeInput (Qi i) y)=
        Complex.I*(classicalKernel i (x-y)*euclideanCubeInput (Qi i) y) from fun y=>by ring]
      have hIR:=classical_convolution_integrand (euclideanCubeInput_integrable_of_prob (hrm i) (hri i))
        (euclideanCubeInput_measurable (hrm i)) i x (by positivity : 0<1/(d:ℝ)) (euclideanCubeInput_separated (Qr i) hx)
      have hII:=classical_convolution_integrand (euclideanCubeInput_integrable_of_prob (him i) (hii i))
        (euclideanCubeInput_measurable (him i)) i x (by positivity : 0<1/(d:ℝ)) (euclideanCubeInput_separated (Qi i) hx)
      rw [integral_add hIR (hII.const_mul _),integral_const_mul]
    simp_rw [hEq,Finset.sum_add_distrib,←Finset.mul_sum]
    exact (norm_add_le _ _).trans_eq (by rw [norm_mul,Complex.norm_I,one_mul])
  have hMR:Measurable (fun x=>ENNReal.ofReal ‖∑ i:Fin d,convolution (classicalKernel i) (euclideanCubeInput (Qr i)) x‖):=
    (Finset.measurable_sum _ (fun i _=>convolution_measurable_actual (classicalKernel_measurable i) (euclideanCubeInput_measurable (hrm i)))).norm.ennreal_ofReal
  have hMI:Measurable (fun x=>ENNReal.ofReal ‖∑ i:Fin d,convolution (classicalKernel i) (euclideanCubeInput (Qi i)) x‖):=
    (Finset.measurable_sum _ (fun i _=>convolution_measurable_actual (classicalKernel_measurable i) (euclideanCubeInput_measurable (him i)))).norm.ennreal_ofReal
  calc
    _≤∫⁻ x in physicalCubeExterior d,ENNReal.ofReal ‖∑ i:Fin d,convolution (classicalKernel i) (euclideanCubeInput (Qr i)) x‖+
      ENNReal.ofReal ‖∑ i:Fin d,convolution (classicalKernel i) (euclideanCubeInput (Qi i)) x‖:=by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (physicalCubeExterior_measurable d)] with x hx
      exact (ENNReal.ofReal_le_ofReal (hPair x hx)).trans_eq (ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _))
    _≤_:=by
      rw [lintegral_add_right _ hMI,two_mul]
      exact add_le_add Hr Hi

theorem cubeAtom_actual_exterior {n:ℕ} (c:Space (n+1)) {r:ℝ} (hr:0<r)
    {A:Fin (n+1)→L2Space (n+1)} (hA:IsBMOAtom (geometricRegion .cube c r) A):
    ∫⁻ x in (geometricRegion .cube c (r*(1+1/((n+1:ℕ):ℝ))))ᶜ,
      ENNReal.ofReal ‖rieszDivergence A x‖≤
      ENNReal.ofReal (2*cubeExteriorUniversal*Real.sqrt (Real.log (((n+1:ℕ):ℝ)+2))):=by
  let d:=n+1
  let S:=geometricRegion .cube c r
  let T:=geometricRegion .cube c (r*(1+1/(d:ℝ)))
  let f:=fun i:Fin d=>atomRep S (A i)
  have hS:MeasurableSet S:=(geometricRegion_closed .cube c r).measurableSet
  have hT:MeasurableSet T:=(geometricRegion_closed .cube c _).measurableSet
  have hp:=region_volume_pos_finite .cube c r hr
  have hsep:∀ x∈Tᶜ,∀ i:Fin d,∀ y,f i y≠0 → r/(d:ℝ) ≤ ‖x-y‖:=by
    intro x hx i y hy
    have hyS:y∈S:=Classical.byContradiction (fun h=>hy (indicator_of_notMem h _))
    change ¬ (∀ j:Fin d,|x j-c j|≤r*(1+1/(d:ℝ))) at hx
    push_neg at hx
    obtain ⟨j,hj⟩:=hx
    have hY:|y j-c j|≤r:=hyS j
    have H:=abs_sub_abs_le_abs_sub (x j-c j) (y j-c j)
    rw [show x j-c j-(y j-c j)=x j-y j by ring] at H
    have hD:|x j-y j|≤‖x-y‖:=by simpa [Real.norm_eq_abs,PiLp.sub_apply] using PiLp.norm_apply_le (x-y) j
    have hj' : r+r/(d:ℝ) < |x j-c j| := by
      rw [show r+r/(d:ℝ)=r*(1+1/(d:ℝ)) by ring]
      exact hj
    linarith
  have hEq (i:Fin d):∀ᵐ x ∂volume.restrict Tᶜ,riesz i (A i) x=convolution (classicalKernel i) (f i) x:=by
    have H:=riesz_ae_classical_off_support i (atomRep_integrable hS hp.2 hA i)
        (atomRep_measurable hS (A i)) (atomRep_memLp hA i)
    rw [atomRep_toLp hA i] at H
    filter_upwards [ae_restrict_of_ae (s:=Tᶜ) H,ae_restrict_mem hT.compl] with x hx hxt
    exact hx ⟨r/(d:ℝ),by positivity,hsep x hxt i⟩
  have hAll:=ae_all_iff.mpr hEq
  have hsum:=ae_restrict_of_ae (s:=Tᶜ) (finite_lp_sum_ae Finset.univ (fun i:Fin d=>riesz i (A i)))
  have hAE:∀ᵐ x ∂volume.restrict Tᶜ,ENNReal.ofReal ‖rieszDivergence A x‖=
    ENNReal.ofReal ‖∑ i:Fin d,convolution (classicalKernel i) (f i) x‖:=by
    filter_upwards [hAll,hsum] with x he hs
    unfold rieszDivergence
    rw [hs]
    congr 2
    exact Finset.sum_congr rfl fun i _=>he i
  rw [lintegral_congr_ae hAE,normalized_affine_exterior_lintegral f (fun i=>atomRep_measurable hS (A i)) c hr]
  have H:=complex_normalized_atom_exterior c hr hA
  refine H.trans ?_
  have hc:=cubeExteriorUniversal_bound (d:=d) (by omega)
  calc
    _≤2*ENNReal.ofReal (cubeExteriorUniversal*Real.sqrt (Real.log ((d:ℝ)+2))):=mul_le_mul_left' hc _
    _=_:=by rw [←ENNReal.ofReal_ofNat 2,←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)];congr 1;ring

theorem cubeAtom_actual_L1 {n:ℕ} (c:Space (n+1)) {r:ℝ} (hr:0<r)
    {A:Fin (n+1)→L2Space (n+1)} (hA:IsBMOAtom (geometricRegion .cube c r) A):
    Integrable (rieszDivergence A:Space (n+1)→ℂ) ∧
      ∫ x,‖rieszDivergence A x‖≤cubeUpperUniversal*Real.sqrt (Real.log (((n+1:ℕ):ℝ)+2)):=by
  let d:=n+1
  let S:=geometricRegion .cube c r
  let T:=geometricRegion .cube c (r*(1+1/(d:ℝ)))
  let v:=rieszDivergence A
  have hR:0<r*(1+1/(d:ℝ)):=by positivity
  have hT:MeasurableSet T:=(geometricRegion_closed .cube c _).measurableSet
  have hp:=region_volume_pos_finite .cube c r hr
  have htp:=region_volume_pos_finite .cube c _ hR
  letI:IsFiniteMeasure (volume.restrict T:Measure (Space d)):=⟨by rw [Measure.restrict_apply_univ];exact htp.2⟩
  have hNear:IntegrableOn (v:Space d→ℂ) T:=((Lp.memLp v).restrict T).integrable (by norm_num)
  have hExt:=cubeAtom_actual_exterior c hr hA
  let B:=2*cubeExteriorUniversal*Real.sqrt (Real.log ((d:ℝ)+2))
  have hB:0≤B:=by unfold B;have:=cubeExteriorUniversal_nonneg;positivity
  change (∫⁻ x in Tᶜ,ENNReal.ofReal ‖v x‖)≤ENNReal.ofReal B at hExt
  have hFar:IntegrableOn (v:Space d→ℂ) Tᶜ:=by
    constructor
    · exact (Lp.aestronglyMeasurable v).restrict
    · unfold HasFiniteIntegral
      simp_rw [←ofReal_norm_eq_enorm]
      exact hExt.trans_lt ENNReal.ofReal_lt_top
  have hI:Integrable (v:Space d→ℂ):=by
    simpa [IntegrableOn,Measure.restrict_univ] using hNear.union hFar
  have hFarB:∫ x in Tᶜ,‖v x‖≤B:=by
    rw [←ofReal_integral_eq_lintegral_ofReal hFar.norm (Eventually.of_forall fun _=>norm_nonneg _)] at hExt
    exact (ENNReal.ofReal_le_ofReal_iff hB).mp hExt
  have hRatio:regionVolume T/regionVolume S=(1+1/(d:ℝ))^d:=by
    unfold T S
    rw [cubeRegion_volume_real c hR,cubeRegion_volume_real c hr]
    rw [show 2*(r*(1+1/(d:ℝ)))=(2*r)*(1+1/(d:ℝ)) by ring,mul_pow]
    change ((2*r)^d*(1+1/(d:ℝ))^d)/(2*r)^d=(1+1/(d:ℝ))^d
    exact mul_div_cancel_left₀ _ (pow_ne_zero _ (by positivity : (2*r:ℝ)≠0))
  have hNearB:∫ x in T,‖v x‖≤Real.sqrt (Real.exp 1):=by
    have H:=atom_near_receiver hp.1 hp.2 htp.1 htp.2 hA
    exact H.trans (Real.sqrt_le_sqrt (hRatio.trans_le (cube_near_ratio_bound (d:=d) (by omega))))
  refine ⟨hI,?_⟩
  rw [←integral_add_compl hT hI.norm]
  exact (add_le_add hNearB hFarB).trans (cube_near_plus_exterior_bound (d:=d) (by omega))

theorem cube_truncated_vector_sharp_upper {d:ℕ} (hd:0<d) (p:OscExponent):
    truncatedRieszVectorNorm d .cube p≤ENNReal.ofReal (cubeUpperUniversal*Real.sqrt (Real.log ((d:ℝ)+2))):=by
  cases d with
  | zero=>omega
  | succ n=>
    apply truncated_vector_of_actual_atoms .cube p
    intro c r hr A hA
    exact cubeAtom_actual_L1 c hr hA

end
end R248.Actual
