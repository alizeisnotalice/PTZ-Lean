import R248.ActualBallAffineExterior
import R248.ActualBallAtomNormalize
import R248.ActualSphereSpectralIntegral
import R248.ActualFullNorm
namespace R248.Actual
open MeasureTheory Set Filter Real Finset Complex Metric
open scoped ENNReal Topology Classical RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

/-- Exact receiver interface, instantiated by the independently proved
real exterior kernel theorem in the final assembly. -/
def BallActualRealBound (d:ℕ):Prop:=
  ∀ Q:Space d→Space d,Measurable Q→Integrable Q→Integrable (fun x=>‖Q x‖^2) →
    (∫ x,‖Q x‖^2)≤ballVolume d→(∀ x,1<‖x‖→Q x=0) →
    (∀ w:Space d,∫ y,⟪Q y,w⟫_ℝ=0) →
    (∫⁻ x in physicalBallExterior d,ENNReal.ofReal |ballPhysical Q x|)≤
      ENNReal.ofReal (ballVolume d*(3*100*Real.sqrt (Real.log ((d:ℝ)+2))))

theorem complex_ball_normalized_atom_exterior_receiver {d:ℕ} (hd:3≤d) (hReal:BallActualRealBound d) (c:Space d) {r:ℝ} (hr:0<r)
    {A:Fin d→L2Space d} (hA:IsBMOAtom (geometricRegion .ball c r) A):
    ∫⁻ x in physicalBallExterior d,ENNReal.ofReal
       ‖∑ i,convolution (classicalKernel i) (affineScaled (atomRep (geometricRegion .ball c r) (A i)) c r) x‖≤
      ENNReal.ofReal (600*Real.sqrt (Real.log ((d:ℝ)+2))):=by
  have hd0:0<d:=by omega
  letI:Fact (0<d):=⟨hd0⟩
  let S:=geometricRegion .ball c r
  let Qr:=ballAtomQ c r A Complex.reCLM
  let Qi:=ballAtomQ c r A Complex.imCLM
  let V:=ballVolume d
  have hV:0<V:=ballVolume_pos hd0
  let f:=fun i:Fin d=>affineScaled (atomRep S (A i)) c r
  obtain ⟨hrM,hrI,hrSq,hrB,hrS,hrZ⟩:=ballAtomQ_actual hd0 c hr hA Complex.reCLM Complex.abs_re_le_norm
  obtain ⟨hiM,hiI,hiSq,hiB,hiS,hiZ⟩:=ballAtomQ_actual hd0 c hr hA Complex.imCLM Complex.abs_im_le_norm
  have Hr:=hReal Qr hrM hrI hrSq hrB hrS hrZ
  have Hi:=hReal Qi hiM hiI hiSq hiB hiS hiZ
  change (∫⁻ x in physicalBallExterior d,ENNReal.ofReal |ballPhysical Qr x|)≤
    ENNReal.ofReal (V*(3*100*Real.sqrt (Real.log ((d:ℝ)+2)))) at Hr
  change (∫⁻ x in physicalBallExterior d,ENNReal.ofReal |ballPhysical Qi x|)≤
    ENNReal.ofReal (V*(3*100*Real.sqrt (Real.log ((d:ℝ)+2)))) at Hi
  have hEq:∀ i x,f i x=(V⁻¹:ℝ) • (ballRealComponent Qr i x+Complex.I*ballRealComponent Qi i x):=by
    intro i x
    unfold f affineScaled ballRealComponent Qr Qi
    rw [ballAtomQ_apply,ballAtomQ_apply]
    unfold ballAtomComponent V
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,Complex.real_smul,Complex.reCLM_apply,Complex.imCLM_apply] <;> field_simp [hV.ne'] <;> ring
  have H:=ball_complex_sum_split hd0 hrM hiM hrI hiI hrS hiS hV hEq
  let gr:=fun x:Space d=>ENNReal.ofReal |ballPhysical Qr x|
  let gi:=fun x:Space d=>ENNReal.ofReal |ballPhysical Qi x|
  have hgr:Measurable gr:=(ballPhysical_measurable hrM).abs.ennreal_ofReal
  have hgi:Measurable gi:=(ballPhysical_measurable hiM).abs.ennreal_ofReal
  have hN:∀ x∈physicalBallExterior d,ENNReal.ofReal ‖∑ i:Fin d,convolution (classicalKernel i) (f i) x‖≤
      ENNReal.ofReal V⁻¹*(gr x+gi x):=by
    intro x hx
    have h:=ENNReal.ofReal_le_ofReal (H x hx)
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hV.le),ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)] at h
    exact h
  calc
    _≤∫⁻ x in physicalBallExterior d,ENNReal.ofReal V⁻¹*(gr x+gi x):=by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (physicalBallExterior_measurable d)] with x hx
      exact hN x hx
    _=ENNReal.ofReal V⁻¹*((∫⁻ x in physicalBallExterior d,gr x)+(∫⁻ x in physicalBallExterior d,gi x)):=by
      rw [lintegral_const_mul _ (hgr.add hgi),lintegral_add_right _ hgi]
    _≤ENNReal.ofReal V⁻¹*(ENNReal.ofReal (V*(3*100*Real.sqrt (Real.log ((d:ℝ)+2))))+
      ENNReal.ofReal (V*(3*100*Real.sqrt (Real.log ((d:ℝ)+2))))):=mul_le_mul_left' (add_le_add Hr Hi) _
    _=_:=by
      rw [←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_mul (inv_nonneg.mpr hV.le)]
      congr 1
      field_simp [hV.ne']
      ring

theorem ballAtom_actual_exterior_receiver {d:ℕ} (hd:3≤d) (hReal:BallActualRealBound d) (c:Space d) {r:ℝ} (hr:0<r)
    {A:Fin d→L2Space d} (hA:IsBMOAtom (geometricRegion .ball c r) A):
    ∫⁻ x in (geometricRegion .ball c (r*(1+1/(d:ℝ))))ᶜ,
      ENNReal.ofReal ‖rieszDivergence A x‖≤ENNReal.ofReal (600*Real.sqrt (Real.log ((d:ℝ)+2))):=by
  let S:=geometricRegion .ball c r
  let T:=geometricRegion .ball c (r*(1+1/(d:ℝ)))
  let f:=fun i:Fin d=>atomRep S (A i)
  have hS:MeasurableSet S:=(geometricRegion_closed .ball c r).measurableSet
  have hT:MeasurableSet T:=(geometricRegion_closed .ball c _).measurableSet
  have hp:=region_volume_pos_finite .ball c r hr
  have hsep:∀ x∈Tᶜ,∀ i:Fin d,∀ y,f i y≠0 → r/(d:ℝ) ≤ ‖x-y‖:=by
    intro x hx i y hy
    have hyS:y∈S:=Classical.byContradiction (fun h=>hy (indicator_of_notMem h _))
    have hY:‖y-c‖≤r:=by simpa [S,geometricRegion,mem_closedBall,dist_eq_norm] using hyS
    have hX:r*(1+1/(d:ℝ))<‖x-c‖:=lt_of_not_ge (fun h=>hx (by simpa [T,geometricRegion,mem_closedBall,dist_eq_norm] using h))
    have hN:=norm_sub_norm_le (x-c) (y-c)
    rw [show (x-c)-(y-c)=x-y by abel] at hN
    linarith [show r*(1+1/(d:ℝ))=r+r/(d:ℝ) by ring]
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
  rw [lintegral_congr_ae hAE,normalized_ball_affine_exterior_lintegral f (fun i=>atomRep_measurable hS (A i)) c hr]
  exact complex_ball_normalized_atom_exterior_receiver hd hReal c hr hA

theorem ballAtom_actual_L1_receiver {d:ℕ} (hd:3≤d) (hReal:BallActualRealBound d) (c:Space d) {r:ℝ} (hr:0<r)
    {A:Fin d→L2Space d} (hA:IsBMOAtom (geometricRegion .ball c r) A):
    Integrable (rieszDivergence A:Space d→ℂ) ∧
      ∫ x,‖rieszDivergence A x‖≤602*Real.sqrt (Real.log ((d:ℝ)+2)):=by
  let S:=geometricRegion .ball c r
  let T:=geometricRegion .ball c (r*(1+1/(d:ℝ)))
  let v:=rieszDivergence A
  have hd0:0<d:=by omega
  have hR:0<r*(1+1/(d:ℝ)):=by positivity
  have hT:MeasurableSet T:=(geometricRegion_closed .ball c _).measurableSet
  have hp:=region_volume_pos_finite .ball c r hr
  have htp:=region_volume_pos_finite .ball c _ hR
  letI:IsFiniteMeasure (volume.restrict T:Measure (Space d)):=⟨by rw [Measure.restrict_apply_univ];exact htp.2⟩
  have hNear:IntegrableOn (v:Space d→ℂ) T:=((Lp.memLp v).restrict T).integrable (by norm_num)
  have hExt:=ballAtom_actual_exterior_receiver hd hReal c hr hA
  let B:=600*Real.sqrt (Real.log ((d:ℝ)+2))
  have hB:0≤B:=by unfold B;positivity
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
    rw [ballRegion_volume_real hd0 c hR,ballRegion_volume_real hd0 c hr,mul_pow]
    field_simp [pow_ne_zero _ hr.ne',(ballVolume_pos hd0).ne'] <;> ring
  have hNearB:∫ x in T,‖v x‖≤Real.sqrt (Real.exp 1):=by
    have H:=atom_near_receiver hp.1 hp.2 htp.1 htp.2 hA
    exact H.trans (Real.sqrt_le_sqrt (hRatio.trans_le (cube_near_ratio_bound (d:=d) hd0)))
  refine ⟨hI,?_⟩
  rw [←integral_add_compl hT hI.norm]
  have hL:=sphereLog_sqrt_ge_one hd
  have hE:Real.sqrt (Real.exp 1)≤2:=by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by norm_num,Real.exp_one_lt_d9.le.trans (by norm_num)⟩
  exact (add_le_add hNearB hFarB).trans (by unfold B;linarith)

theorem ball_truncated_vector_sharp_upper_receiver {d:ℕ} (hd:3≤d) (hReal:BallActualRealBound d) (p:OscExponent):
    truncatedRieszVectorNorm d .ball p≤ENNReal.ofReal (602*Real.sqrt (Real.log ((d:ℝ)+2))):=by
  apply truncated_vector_of_actual_atoms .ball p
  intro c r hr A hA
  exact ballAtom_actual_L1_receiver hd hReal c hr hA

theorem ball_full_vector_sharp_upper_receiver {d:ℕ} (hd:3≤d) (hReal:BallActualRealBound d) (p:OscExponent):
    fullRieszVectorNorm (by omega:0<d) .ball p≤ENNReal.ofReal (602*Real.sqrt (Real.log ((d:ℝ)+2))):=
  full_vector_of_truncated_two_bound (by omega) .ball p (by positivity) (ball_truncated_vector_sharp_upper_receiver hd hReal .two)

#print axioms ballAtom_actual_L1_receiver
#print axioms ball_full_vector_sharp_upper_receiver
end
end R248.Actual
