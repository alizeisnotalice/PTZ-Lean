import R248.ActualBMOReceiver
import R248.ActualKernelDecay

/-! A genuine finite-dimensional endpoint fallback, needed only to cover
the finite range of dimensions omitted by sharp asymptotics. No uniform
dimension estimate is asserted. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Complex Metric Finset
open scoped ENNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2200000

def atomRep {d:ℕ} (S:Set (Space d)) (a:L2Space d):Space d→ℂ:=S.indicator a

theorem atomRep_measurable {d:ℕ} {S:Set (Space d)} (hS:MeasurableSet S) (a:L2Space d):
    Measurable (atomRep S a):=(Lp.stronglyMeasurable a).measurable.indicator hS

theorem atomRep_ae {d:ℕ} {S:Set (Space d)} {A:Fin d→L2Space d} (hA:IsBMOAtom S A) (i:Fin d):
    atomRep S (A i)=ᵐ[volume] A i:=(atom_coord_indicator_ae hA i).symm

theorem atomRep_memLp {d:ℕ} {S:Set (Space d)} {A:Fin d→L2Space d} (hA:IsBMOAtom S A) (i:Fin d):
    MemLp (atomRep S (A i)) 2 volume:=(memLp_congr_ae (atomRep_ae hA i)).mpr (Lp.memLp _)

theorem atomRep_toLp {d:ℕ} {S:Set (Space d)} {A:Fin d→L2Space d} (hA:IsBMOAtom S A) (i:Fin d):
    (atomRep_memLp hA i).toLp _=A i:=by
  apply Lp.ext
  exact ((atomRep_memLp hA i).coeFn_toLp).trans (atomRep_ae hA i)

theorem atomRep_integral_zero {d:ℕ} {S:Set (Space d)} (hS:MeasurableSet S) {A:Fin d→L2Space d} (hA:IsBMOAtom S A) (i:Fin d):
    ∫ y,atomRep S (A i) y=0:=by
  rw [integral_congr_ae (atomRep_ae hA i)]
  exact atom_integral_zero hS hA i

theorem atomRep_integrable {d:ℕ} {S:Set (Space d)} (hS:MeasurableSet S) (hfin:volume S<∞)
    {A:Fin d→L2Space d} (hA:IsBMOAtom S A) (i:Fin d):
    Integrable (atomRep S (A i)):=(atom_integrable hS hfin hA i).congr (atomRep_ae hA i).symm

theorem atomRep_L1_le_one {d:ℕ} {S:Set (Space d)} (hS:MeasurableSet S) (hpos:0<volume S) (hfin:volume S<∞)
    {A:Fin d→L2Space d} (hA:IsBMOAtom S A) (i:Fin d):
    ∫ y,‖atomRep S (A i) y‖≤1:=by
  have hp:=regionVolume_pos S hpos hfin
  have he:(fun y=>‖atomRep S (A i) y‖)=S.indicator (fun y=>‖A i y‖):=funext fun y=>by
    unfold atomRep
    by_cases hy:y∈S <;> simp [hy]
  rw [he,integral_indicator hS]
  have hL:=finite_restricted_L2_L1 S hpos hfin (A i)
  have hsq:‖A i‖^2≤(regionVolume S)⁻¹:=
    (Finset.single_le_sum (fun j _=>sq_nonneg ‖A j‖) (Finset.mem_univ i)).trans hA.2.2
  have hn:‖A i‖≤Real.sqrt (regionVolume S)⁻¹:=(Real.le_sqrt (norm_nonneg _) (inv_nonneg.mpr hp.le)).mpr hsq
  refine hL.trans ((mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg _)).trans_eq ?_)
  rw [←Real.sqrt_mul hp.le,mul_inv_cancel₀ hp.ne',Real.sqrt_one]

theorem classicalKernel_odd {d:ℕ} (i:Fin d) (x:Space d):
    classicalKernel i (-x)= -classicalKernel i x:=by
  unfold classicalKernel
  simp only [PiLp.neg_apply,norm_neg]
  push_cast
  ring

theorem classicalKernel_centered_difference {d:ℕ} (i:Fin d) (c x y:Space d)
    (hx:x-c≠0) (hfar:2*‖y-c‖≤‖x-c‖):
    ‖classicalKernel i (x-y)-classicalKernel i (x-c)‖≤
      kernelDecayConstant d*‖y-c‖/‖x-c‖^(d+1):=by
  have H:=classicalKernel_difference_decay i (y-c) (x-c) hx hfar
  rw [show y-c-(x-c)= -(x-y) by abel,classicalKernel_odd,classicalKernel_odd] at H
  rw [show -classicalKernel i (x-y)- -classicalKernel i (x-c)= -(classicalKernel i (x-y)-classicalKernel i (x-c)) by ring,norm_neg] at H
  exact H

theorem fixedKernelDecayConstant_nonneg (d:ℕ):0≤kernelDecayConstant d:=by
  unfold kernelDecayConstant
  have :=rieszConstant_pos d
  positivity

def fixedFarMajorant {d:ℕ} (c:Space d) (R:ℝ) (x:Space d):ℝ:=
    (R^d)⁻¹*radialTail d ‖R⁻¹ • (x-c)‖

theorem radialTail_nonneg (d:ℕ) (u:ℝ):0≤radialTail d u:=by
  unfold radialTail
  by_cases hu:u∈Ioi (1:ℝ)
  · rw [indicator_of_mem hu];exact Real.rpow_nonneg (le_trans zero_le_one (le_of_lt hu)) _
  · rw [indicator_of_notMem hu]

theorem fixedFarMajorant_integrable {d:ℕ} (hd:0<d) (c:Space d) {R:ℝ} (hR:0<R):
    Integrable (fixedFarMajorant c R):=by
  let F:Space d→ℝ:=fun x=>radialTail d ‖x‖
  have h0:Integrable F:=radialTail_integrable hd
  have h1:Integrable (fun x:Space d=>F (R⁻¹ • x)):=
    (integrable_comp_smul_iff volume F (inv_ne_zero hR.ne')).mpr h0
  have h2:Integrable (fun x:Space d=>F (R⁻¹ • (x-c))):=by
    simpa only [sub_eq_add_neg] using h1.comp_add_right (-c)
  exact h2.const_mul _

theorem fixedFarMajorant_integral {d:ℕ} (c:Space d) {R:ℝ} (hR:0<R):
    ∫ x,fixedFarMajorant c R x=∫ x:Space d,radialTail d ‖x‖:=by
  unfold fixedFarMajorant
  rw [integral_const_mul]
  have H:∫ x:Space d,radialTail d ‖R⁻¹ • (x-c)‖=∫ x:Space d,radialTail d ‖R⁻¹ • x‖:=by
    simpa only [sub_eq_add_neg] using integral_add_right_eq_self (μ:=volume) (fun x:Space d=>radialTail d ‖R⁻¹ • x‖) (-c)
  rw [H,Measure.integral_comp_inv_smul_of_nonneg volume (fun x:Space d=>radialTail d ‖x‖) hR.le,finrank_euclideanSpace_fin,smul_eq_mul]
  field_simp [hR.ne']

theorem fixedFarMajorant_formula {d:ℕ} (c x:Space d) {R:ℝ} (hR:0<R) (hx:R<‖x-c‖):
    fixedFarMajorant c R x=R/‖x-c‖^(d+1):=by
  have hN:0<‖x-c‖:=hR.trans hx
  unfold fixedFarMajorant radialTail
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR)]
  have hU: R⁻¹*‖x-c‖∈Ioi (1:ℝ):=by
    change 1<R⁻¹*‖x-c‖
    exact (lt_inv_mul_iff₀ hR).mpr (by simpa using hx)
  rw [indicator_of_mem hU,show -(d:ℝ)-1= -((d+1:ℕ):ℝ) by push_cast;ring,Real.rpow_neg (by positivity),Real.rpow_natCast]
  rw [mul_pow,inv_pow,pow_succ R]
  field_simp [hR.ne',hN.ne'] <;> ring

theorem fixedFarMajorant_nonneg {d:ℕ} (c x:Space d) {R:ℝ} (hR:0<R):0≤fixedFarMajorant c R x:=
  mul_nonneg (by positivity) (radialTail_nonneg _ _)


theorem fixedDim_atom_far_convolution {d:ℕ} {S:Set (Space d)} (hS:MeasurableSet S)
    (hpos:0<volume S) (hfin:volume S<∞) {A:Fin d→L2Space d} (hA:IsBMOAtom S A)
    (c x:Space d) {R:ℝ} (hR:0<R) (hcover:S⊆closedBall c R) (hx:2*R<‖x-c‖) (i:Fin d):
    ‖convolution (classicalKernel i) (atomRep S (A i)) x‖≤kernelDecayConstant d*fixedFarMajorant c R x:=by
  let f:=atomRep S (A i)
  let C:=kernelDecayConstant d*R/‖x-c‖^(d+1)
  have hC:0≤C:=by dsimp [C];have :=fixedKernelDecayConstant_nonneg d;positivity
  have hN:0<‖x-c‖:=by linarith
  have hf:=atomRep_integrable hS hfin hA i
  have hfm:=atomRep_measurable hS (A i)
  have hZ:=atomRep_integral_zero hS hA i
  have hsep:∀ y,f y≠0→ R≤‖x-y‖:=by
    intro y hy
    have hs:y∈S:=by
      by_contra h
      exact hy (indicator_of_notMem h _)
    have hdist:‖y-c‖≤R:=by simpa [Metric.mem_closedBall,dist_eq_norm] using hcover hs
    have H:=norm_add_le (x-y) (y-c)
    rw [show x-y+(y-c)=x-c by abel] at H
    linarith
  have hK:Integrable (fun y=>classicalKernel i (x-y)*f y):=by
    have hM:Measurable (fun y=>classicalKernel i (x-y)*f y):=
      ((classicalKernel_measurable i).comp (measurable_const.sub measurable_id)).mul hfm
    apply (hf.norm.const_mul (rieszConstant d/R^d)).mono' hM.aestronglyMeasurable
    exact Eventually.of_forall fun y=>by
      by_cases hy:f y=0
      · change ‖classicalKernel i (x-y)*f y‖≤_ * ‖f y‖
        simp only [hy,mul_zero,norm_zero,le_refl]
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (classicalKernel_far_norm i _ hR (hsep y hy)) (norm_nonneg _)
  have hH:Integrable (fun y=>classicalKernel i (x-c)*f y):=hf.const_mul _
  have hEq:(∫ y,(classicalKernel i (x-y)-classicalKernel i (x-c))*f y)=
      (∫ y,classicalKernel i (x-y)*f y):=by
    simp_rw [sub_mul]
    rw [integral_sub hK hH,integral_const_mul,hZ,mul_zero,sub_zero]
  rw [convolution_commute_source,←hEq]
  have hD:∀ y,‖(classicalKernel i (x-y)-classicalKernel i (x-c))*f y‖≤C*‖f y‖:=by
    intro y
    by_cases hy:f y=0
    · simp only [hy,mul_zero,norm_zero,le_refl]
    · have hs:y∈S:=by
        exact Classical.byContradiction (fun hh=>hy (show f y=0 from indicator_of_notMem hh _))
      have hdist:‖y-c‖≤R:=by simpa [Metric.mem_closedBall,dist_eq_norm] using hcover hs
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      refine (classicalKernel_centered_difference i c x y (norm_pos_iff.mp hN) (by linarith)).trans ?_
      apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdist (fixedKernelDecayConstant_nonneg d)) (by positivity)
  calc
    _≤∫ y,C*‖f y‖:=norm_integral_le_of_norm_le (hf.norm.const_mul C) (Eventually.of_forall hD)
    _≤C:=by
      rw [integral_const_mul]
      exact mul_le_of_le_one_right hC (atomRep_L1_le_one hS hpos hfin hA i)
    _=_:=by rw [fixedFarMajorant_formula c x hR (by linarith)];dsimp [C];ring

theorem fixedDim_atom_far_ae {d:ℕ} {S:Set (Space d)} (hS:MeasurableSet S)
    (hpos:0<volume S) (hfin:volume S<∞) {A:Fin d→L2Space d} (hA:IsBMOAtom S A)
    (c:Space d) {R:ℝ} (hR:0<R) (hcover:S⊆closedBall c R):
    ∀ᵐ x ∂volume,2*R<‖x-c‖→‖rieszDivergence A x‖≤(d:ℝ)*kernelDecayConstant d*fixedFarMajorant c R x:=by
  have hAi (i:Fin d):∀ᵐ x ∂volume,2*R<‖x-c‖→
    ‖riesz i (A i) x‖≤kernelDecayConstant d*fixedFarMajorant c R x:=by
    have H:=riesz_ae_classical_off_support i (atomRep_integrable hS hfin hA i)
      (atomRep_measurable hS (A i)) (atomRep_memLp hA i)
    rw [atomRep_toLp hA i] at H
    filter_upwards [H] with x h hx
    have hsep:∀ y,atomRep S (A i) y≠0→R≤‖x-y‖:=by
      intro y hy
      have hs:y∈S:=by by_contra h';exact hy (indicator_of_notMem h' _)
      have hdist:‖y-c‖≤R:=by simpa [Metric.mem_closedBall,dist_eq_norm] using hcover hs
      have hh:=norm_add_le (x-y) (y-c)
      rw [show x-y+(y-c)=x-c by abel] at hh
      linarith
    rw [h ⟨R,hR,hsep⟩]
    exact fixedDim_atom_far_convolution hS hpos hfin hA c x hR hcover hx i
  have hAll:∀ᵐ x ∂volume,∀ i:Fin d,2*R<‖x-c‖→
    ‖riesz i (A i) x‖≤kernelDecayConstant d*fixedFarMajorant c R x:=ae_all_iff.2 hAi
  have hEq:=finite_lp_sum_ae Finset.univ (fun i:Fin d=>riesz i (A i))
  filter_upwards [hAll,hEq] with x h he hx
  unfold rieszDivergence
  rw [he]
  calc
    _≤∑ i:Fin d,‖riesz i (A i) x‖:=norm_sum_le _ _
    _≤∑ i:Fin d,kernelDecayConstant d*fixedFarMajorant c R x:=Finset.sum_le_sum fun i _=>h i hx
    _=_:=by simp [mul_assoc]

theorem fixedDim_atom_L1_of_cover {d:ℕ} (hd:0<d) {S:Set (Space d)} (hS:MeasurableSet S)
    (hpos:0<volume S) (hfin:volume S<∞) {A:Fin d→L2Space d} (hA:IsBMOAtom S A)
    (c:Space d) {R:ℝ} (hR:0<R) (hcover:S⊆closedBall c R):
    Integrable (rieszDivergence A:Space d→ℂ) ∧
      ∫ x,‖rieszDivergence A x‖≤Real.sqrt (regionVolume (closedBall c (2*R))/regionVolume S)+
        ((d:ℝ)*kernelDecayConstant d)*(∫ x:Space d,radialTail d ‖x‖):=by
  let T:=closedBall c (2*R)
  let v:=rieszDivergence A
  have hT:MeasurableSet T:=isClosed_closedBall.measurableSet
  have hTpos:0<volume T:=(measure_ball_pos volume c (by positivity : 0<2*R)).trans_le (measure_mono ball_subset_closedBall)
  have hTfin:volume T<∞:=(isCompact_closedBall c (2*R)).measure_lt_top
  letI:IsFiniteMeasure (volume.restrict T:Measure (Space d)):=⟨by simp [hTfin]⟩
  have hNear:IntegrableOn (v:Space d→ℂ) T:=((Lp.memLp v).restrict T).integrable (by norm_num)
  have hG:=fixedFarMajorant_integrable hd c hR
  have hFar:IntegrableOn (v:Space d→ℂ) Tᶜ:=by
    apply ((hG.const_mul ((d:ℝ)*kernelDecayConstant d)).restrict (s:=Tᶜ)).mono' (Lp.aestronglyMeasurable v).restrict
    have hAE:∀ᵐ x ∂volume.restrict Tᶜ,2*R<‖x-c‖→‖v x‖≤(d:ℝ)*kernelDecayConstant d*fixedFarMajorant c R x:=
      ae_restrict_of_ae (fixedDim_atom_far_ae hS hpos hfin hA c hR hcover)
    filter_upwards [hAE,ae_restrict_mem hT.compl] with x h hx
    exact h (by simpa [T,Metric.mem_closedBall,dist_eq_norm,not_le] using hx)
  have hI:Integrable (v:Space d→ℂ):=by
    simpa [IntegrableOn,Measure.restrict_univ] using hNear.union hFar
  refine ⟨hI,?_⟩
  rw [←integral_add_compl hT hI.norm]
  apply add_le_add (atom_near_receiver hpos hfin hTpos hTfin hA)
  have hB:0≤(d:ℝ)*kernelDecayConstant d:=mul_nonneg (Nat.cast_nonneg _) (fixedKernelDecayConstant_nonneg d)
  calc
    _≤∫ x in Tᶜ,((d:ℝ)*kernelDecayConstant d)*fixedFarMajorant c R x:=by
      apply integral_mono_ae hFar.norm ((hG.const_mul _).restrict)
      have hAE:∀ᵐ x ∂volume.restrict Tᶜ,2*R<‖x-c‖→‖v x‖≤(d:ℝ)*kernelDecayConstant d*fixedFarMajorant c R x:=
        ae_restrict_of_ae (fixedDim_atom_far_ae hS hpos hfin hA c hR hcover)
      filter_upwards [hAE,ae_restrict_mem hT.compl] with x h hx
      exact h (by simpa [T,Metric.mem_closedBall,dist_eq_norm,not_le] using hx)
    _≤∫ x,((d:ℝ)*kernelDecayConstant d)*fixedFarMajorant c R x:=
      integral_mono_measure Measure.restrict_le_self (Eventually.of_forall fun x=>mul_nonneg hB (fixedFarMajorant_nonneg c x hR))
        (hG.const_mul _)
    _=_:=by rw [integral_const_mul,fixedFarMajorant_integral c hR]


def fixedDimRieszBound (d:ℕ):ℝ:=
    Real.sqrt ((2*Real.sqrt d)^d)+((d:ℝ)*kernelDecayConstant d)*(∫ x:Space d,radialTail d ‖x‖)

theorem fixedDim_near_volume_ratio {d:ℕ} (hd:0<d) (b:GeometricBasis) (c:Space d) {r:ℝ} (hr:0<r):
    regionVolume (closedBall c (2*(r*Real.sqrt d)))/regionVolume (geometricRegion b c r)≤(2*Real.sqrt d)^d:=by
  letI:Nontrivial (Space d):=by
    haveI:Nonempty (Fin d):=Fin.pos_iff_nonempty.mp hd
    infer_instance
  let μ:Measure (Space d):=volume
  have hp:=region_volume_pos_finite b c r hr
  have hS:=regionVolume_pos _ hp.1 hp.2
  have hB:regionVolume (ball c r)≤regionVolume (geometricRegion b c r):=
    ENNReal.toReal_mono hp.2.ne (measure_mono (geometricRegion_contains_ball b c r))
  have hV:regionVolume (ball c r)=r^d*regionVolume (ball (0:Space d) 1):=by
    unfold regionVolume
    rw [Measure.addHaar_ball volume c hr.le,finrank_euclideanSpace_fin,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  have hR:0≤2*(r*Real.sqrt d):=by positivity
  have hT:regionVolume (closedBall c (2*(r*Real.sqrt d)))=(2*(r*Real.sqrt d))^d*regionVolume (ball (0:Space d) 1):=by
    unfold regionVolume
    rw [Measure.addHaar_closedBall volume c hR,finrank_euclideanSpace_fin,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hR _)]
  apply (div_le_iff₀ hS).mpr
  rw [hT]
  have H:=mul_le_mul_of_nonneg_left hB (by positivity : 0≤(2*Real.sqrt d)^d)
  rw [hV] at H
  exact (show (2*(r*Real.sqrt d))^d*regionVolume (ball (0:Space d) 1)=
      (2*Real.sqrt d)^d*(r^d*regionVolume (ball (0:Space d) 1)) by rw [show 2*(r*Real.sqrt d)=(2*Real.sqrt d)*r by ring,mul_pow];ring).trans_le H

theorem fixedDim_truncated_vector_bound {d:ℕ} (hd:0<d) (b:GeometricBasis) (p:OscExponent):
    truncatedRieszVectorNorm d b p≤ENNReal.ofReal (fixedDimRieszBound d):=by
  apply truncated_vector_of_actual_atoms b p
  intro c r hr A hA
  have hS:MeasurableSet (geometricRegion b c r):=(geometricRegion_closed b c r).measurableSet
  have hp:=region_volume_pos_finite b c r hr
  have hR:0<r*Real.sqrt d:=by positivity
  have h:=fixedDim_atom_L1_of_cover hd hS hp.1 hp.2 hA c hR (geometricRegion_bounded b c hr.le)
  exact ⟨h.1,h.2.trans (add_le_add_right (Real.sqrt_le_sqrt (fixedDim_near_volume_ratio hd b c hr)) _)⟩

end
end R248.Actual
