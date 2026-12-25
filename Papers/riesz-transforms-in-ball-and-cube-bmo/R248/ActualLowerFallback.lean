import R248.ActualFullNorm
import R248.ActualCubeAffine

/-! Positive actual scalar lower bound in each fixed dimension. This is
only used on a finite initial segment; no asymptotic estimate is hidden. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Metric
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

theorem geometricOriginRegion_mono {d:ℕ} (b:GeometricBasis) {s t:ℝ} (h:s≤t):
    geometricRegion (d:=d) b 0 s⊆geometricRegion b 0 t:=by
  cases b with
  | ball=>exact closedBall_subset_closedBall h
  | cube=>exact fun x hx j=>(hx j).trans h

theorem localScalar_osc_one_zero {d:ℕ} {S:Set (Space d)} (hS:MeasurableSet S)
    (hpos:0<volume S) (hfin:volume S<∞) (g:L2Space d)
    (h:localOscillation .one S (fun _:Fin 1=>g)=0):
    ∀ᵐ x ∂volume.restrict S,g x=localMean S g:=by
  have hv:0<regionVolume S:=regionVolume_pos S hpos hfin
  have H:(fun x=>Real.sqrt (oscillationSq S (fun _:Fin 1=>g) x))=fun x=>‖centeredCoord S g x‖:=by
    funext x
    unfold oscillationSq
    rw [Fin.sum_univ_one,Real.sqrt_sq (norm_nonneg _)]
  change (regionVolume S)⁻¹ * (∫ x in S,Real.sqrt (oscillationSq S (fun _:Fin 1=>g) x))=0 at h
  rw [H] at h
  have hI:Integrable (fun x=>‖centeredCoord S g x‖) (volume.restrict S):=(centeredCoord_integrable_restrict S hfin g).norm
  have hZ:∫ x in S,‖centeredCoord S g x‖=0:=(mul_eq_zero.mp h).resolve_left (inv_ne_zero hv.ne')
  have hAE:∀ᵐ x∂volume.restrict S,‖centeredCoord S g x‖=0:=(integral_eq_zero_iff_of_nonneg (fun x=>norm_nonneg _) hI).mp hZ
  filter_upwards [hAE] with x hx
  exact sub_eq_zero.mp (norm_eq_zero.mp hx)

theorem global_constant_of_zero_local {d:ℕ} (b:GeometricBasis) (g:L2Space d)
    (h:∀ n:ℕ,localOscillation .one (geometricRegion b 0 ((n:ℝ)+1)) (fun _:Fin 1=>g)=0):
    ∃ z:ℂ,∀ᵐ x ∂volume,g x=z:=by
  let S:=fun n:ℕ=>geometricRegion b (0:Space d) ((n:ℝ)+1)
  have hm:∀ n,MeasurableSet (S n):=fun n=>(geometricRegion_closed b 0 _).measurableSet
  have hp:∀ n,0<volume (S n) ∧ volume (S n)<∞:=fun n=>region_volume_pos_finite b 0 _ (by positivity)
  have hAE:∀ n:ℕ,∀ᵐ x∂volume.restrict (S n),g x=localMean (S n) g:=fun n=>localScalar_osc_one_zero (hm n) (hp n).1 (hp n).2 g (h n)
  have hSame:∀ n,localMean (S n) g=localMean (S 0) g:=by
    intro n
    have hsub:S 0⊆S n:=geometricOriginRegion_mono (d:=d) b (by push_cast;linarith [show (0:ℝ)≤n from Nat.cast_nonneg n])
    have hmi:((volume:Measure (Space d)).restrict (S 0))≤volume.restrict (S n):=Measure.restrict_mono hsub le_rfl
    have H:∀ᵐ x∂volume.restrict (S 0),g x=localMean (S n) g:=ae_mono hmi (hAE n)
    have H2:∀ᵐ x∂volume.restrict (S 0),localMean (S n) g=localMean (S 0) g:=
      (H.and (hAE 0)).mono fun _ hx=>hx.1.symm.trans hx.2
    letI:NeZero (volume.restrict (S 0):Measure (Space d)):=⟨by intro hh;have Hh:=congrArg (fun μ:Measure (Space d)=>μ univ) hh;change (volume:Measure (Space d)).restrict (S 0) univ=(0:Measure (Space d)) univ at Hh;rw [Measure.restrict_apply_univ] at Hh;simp only [Pi.zero_apply,Measure.coe_zero] at Hh;exact (hp 0).1.ne' Hh⟩
    exact H2.exists.choose_spec
  refine ⟨localMean (S 0) g,?_⟩
  have H:∀ n:ℕ,∀ᵐ x∂volume,x∈S n→ g x=localMean (S 0) g:=by
    intro n
    rw [←ae_restrict_iff' (hm n)]
    exact (hAE n).mono fun x hx=>hx.trans (hSame n)
  filter_upwards [ae_all_iff.mpr H] with x hx
  obtain ⟨n,hn⟩:=exists_nat_gt ‖x‖
  have hB:x∈ball (0:Space d) ((n:ℝ)+1):=by
    rw [mem_ball,dist_zero_right]
    linarith
  exact hx n (geometricRegion_contains_ball b 0 _ hB)

theorem L2_constant_eq_zero {d:ℕ} (hd:0<d) (g:L2Space d) {z:ℂ} (h:∀ᵐ x∂volume,g x=z):
    g=0:=by
  have hz:z=0:=by
    by_contra hz
    have hz2:0<‖z‖^2:=sq_pos_of_pos (norm_pos_iff.mpr hz)
    obtain ⟨N,hN⟩:=exists_nat_gt (‖g‖^2/‖z‖^2)
    let S:=geometricRegion .cube (0:Space d) ((N:ℝ)+1)
    have hp:=region_volume_pos_finite .cube (0:Space d) ((N:ℝ)+1) (by positivity)
    have hI:∫ x in S,‖g x‖^2≤‖g‖^2:=by
      rw [l2_norm_sq_integral]
      exact integral_mono_measure Measure.restrict_le_self (Eventually.of_forall fun x=>sq_nonneg _) (l2_norm_sq_integrable g)
    have hE:∫ x in S,‖g x‖^2=regionVolume S*‖z‖^2:=by
      rw [integral_congr_ae ((ae_restrict_of_ae (s:=S) h).mono (fun x hx=>congrArg (fun z:ℂ=>‖z‖^2) hx)),integral_const,Measure.real,Measure.restrict_apply_univ,smul_eq_mul]
      rfl
    rw [hE,cubeRegion_volume_real (0:Space d) (by positivity)] at hI
    have hP:(N:ℝ)≤(2*((N:ℝ)+1))^d:=by
      have H:1≤2*((N:ℝ)+1):=by linarith [show (0:ℝ)≤N from Nat.cast_nonneg N]
      have H2:=pow_le_pow_right₀ H (Nat.succ_le_of_lt hd)
      simp only [pow_one] at H2
      linarith
    have H:=mul_le_mul_of_nonneg_right hP hz2.le
    have H2:‖g‖^2<(N:ℝ)*‖z‖^2:=(div_lt_iff₀ hz2).mp hN
    linarith
  apply Lp.ext
  filter_upwards [h,Lp.coeFn_zero ℂ (2:ℝ≥0∞) (volume:Measure (Space d))] with x hx h0
  rw [hx,h0,hz]
  rfl

theorem riesz_multiplier_ae_nonzero {d:ℕ} (j:Fin d):∀ᵐ x∂volume,multiplier j x≠0:=by
  let E:=heatCoordEquiv d
  have hNull:volume {x:Space d|x j=0}=0:=by
    have hS:MeasurableSet {y:R245.HeatSpace d|y j=0}:=measurableSet_eq_fun (measurable_pi_apply j) measurable_const
    have he:{x:Space d|x j=0}=E⁻¹' {y:R245.HeatSpace d|y j=0}:=rfl
    rw [he,(heatCoord_preserving d).measure_preimage hS.nullMeasurableSet,volume_pi]
    exact Measure.pi_hyperplane (fun _ : Fin d=>(volume:Measure ℝ)) j 0
  have hAE:∀ᵐ x:Space d ∂volume,x j≠0:=by
    rw [ae_iff]
    simpa only [not_ne_iff] using hNull
  filter_upwards [hAE] with x hx
  have hX:x≠0:=by intro he;subst x;exact hx (by simp)
  intro h
  have H:=congrArg norm h
  rw [multiplier_norm,norm_zero] at H
  have H2:=div_eq_zero_iff.mp H
  rcases H2 with h1|h2
  · exact hx (norm_eq_zero.mp h1)
  · exact hX (norm_eq_zero.mp h2)

theorem riesz_injective_at_zero {d:ℕ} (j:Fin d) (g:L2Space d) (h:riesz j g=0):g=0:=by
  have H:=riesz_fourier j g
  rw [h,map_zero] at H
  have Hf:frequencyMultiply (multiplier j) (multiplier_measurable j) (multiplier_norm_le_one j) (R493.actualFourierL2 d g)=0:=H.symm
  have Hae:=frequencyMultiply_ae (multiplier j) (multiplier_measurable j) (multiplier_norm_le_one j) (R493.actualFourierL2 d g)
  rw [Hf] at Hae
  have H0:R493.actualFourierL2 d g=0:=by
    apply Lp.ext
    filter_upwards [Hae,riesz_multiplier_ae_nonzero j,Lp.coeFn_zero ℂ (2:ℝ≥0∞) (volume:Measure (Space d))] with x hx hn hx0
    have H':multiplier j x*(R493.actualFourierL2 d g) x=0:=hx.symm.trans hx0
    rw [hx0]
    exact (mul_eq_zero.mp H').resolve_left hn
  exact (R493.actualFourierL2 d).injective (H0.trans (map_zero _).symm)

theorem fixedDim_full_scalar_pos {d:ℕ} (hd:0<d) (b:GeometricBasis) (p:OscExponent) (j:Fin d):
    0<fullRieszNorm hd b p j:=by
  let f:=cutoffL2 (d:=d) 1 (f:=fun _=>1) measurable_const (fun x=>by norm_num)
  have hfb:f∈boundedL2Inputs d:=cutoffL2_bounded 1 measurable_const (fun _=>by norm_num)
  have hfSupp:∀ᵐ x∂volume,1<‖x‖→ f x=0:=by
    filter_upwards [cutoffL2_ae (d:=d) 1 (f:=fun _=>1) measurable_const (fun _=>by norm_num)] with x hx H
    rw [hx]
    unfold cutoff
    exact indicator_of_notMem (show x∉cutoffRegion (d:=d) 1 from not_le_of_gt H) _
  have hf0:f≠0:=by
    intro h
    have H:=cutoffL2_ae (d:=d) 1 (f:=fun _=>1) measurable_const (fun _=>by norm_num)
    change f=ᵐ[volume] cutoff 1 (fun _=>1) at H
    rw [h] at H
    let S:=cutoffRegion (d:=d) 1
    have hpos:0<volume S:=by unfold S;rw [cutoffRegion_eq_ball];exact (measure_ball_pos volume (0:Space d) zero_lt_one).trans_le (measure_mono ball_subset_closedBall)
    letI:NeZero (volume.restrict S:Measure (Space d)):=⟨by intro he;have HH:=congrArg (fun μ:Measure (Space d)=>μ univ) he;change (volume:Measure (Space d)).restrict S univ=(0:Measure (Space d)) univ at HH;rw [Measure.restrict_apply_univ] at HH;simp only [Pi.zero_apply,Measure.coe_zero] at HH;exact hpos.ne' HH⟩
    have Hf:∀ᵐ x∂volume.restrict S,(0:ℂ)=1:=by
      filter_upwards [ae_restrict_of_ae (s:=S) H,ae_restrict_of_ae (s:=S) (Lp.coeFn_zero ℂ (2:ℝ≥0∞) (volume:Measure (Space d))),
        ae_restrict_mem (cutoffRegion_measurable (d:=d) 1)] with x hx hz hs
      rw [hz,cutoff,indicator_of_mem hs] at hx
      exact hx
    exact zero_ne_one Hf.exists.choose_spec
  classical
  by_cases hn:0<fullRieszNorm hd b p j
  · exact hn
  exfalso
  have h:fullRieszNorm hd b p j≤0:=le_of_not_gt hn
  have hOsc:∀ n:ℕ,localOscillation .one (geometricRegion b 0 ((n:ℝ)+1)) (fun _:Fin 1=>riesz j f)=0:=by
    intro n
    let r:{r:ℝ // 0<r}:=⟨(n:ℝ)+1,by positivity⟩
    have H:=supported_L2_actual_extension hd b p j 0 r f hfb hfSupp
    have H0:ENNReal.ofReal (localOscillation p (geometricRegion b 0 r.val) (fun _:Fin 1=>riesz j f))≤0:=H.trans h
    have Hle:=ENNReal.ofReal_eq_zero.mp (le_antisymm H0 bot_le)
    have H1:localOscillation .one (geometricRegion b 0 r.val) (fun _:Fin 1=>riesz j f)≤
        localOscillation p (geometricRegion b 0 r.val) (fun _:Fin 1=>riesz j f):=by
      cases p
      · exact le_rfl
      · exact finite_local_osc_one_le_two _ (region_volume_pos_finite b 0 _ r.property).1 (region_volume_pos_finite b 0 _ r.property).2 _
    exact le_antisymm (H1.trans Hle) (localOscillation_nonneg .one _ _)
  obtain ⟨z,hz⟩:=global_constant_of_zero_local b (riesz j f) hOsc
  exact hf0 (riesz_injective_at_zero j f (L2_constant_eq_zero hd _ hz))

end
end R248.Actual
