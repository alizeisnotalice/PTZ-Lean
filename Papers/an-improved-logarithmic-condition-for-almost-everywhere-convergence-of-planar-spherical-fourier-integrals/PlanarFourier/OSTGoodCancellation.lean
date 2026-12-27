import PlanarFourier.OSTGoodWeightSchur
import PlanarFourier.OSTTreeDerivative
import Mathlib.Analysis.Calculus.MeanValue
namespace PlanarFourier.OST
open Set Finset MeasureTheory Real Complex
open scoped Classical ENNReal BigOperators
noncomputable section

lemma good_cell_weight_reverse {ρ:TreeClass}{A:Finset (MultiTile ρ)}
    {P:MultiTile ρ}{J:Dyadic}(hP:P∈A)(hJ:noTileFive A J)(N:ℕ){x:ℝ}(hx:x∈J.cell):
    packetWeight N P.time.len P.time.center x≤
      (2:ℝ)^N*packetWeight N P.time.len P.time.center J.center:=by
  have hL:=P.time.len_pos
  have hbase:1+|J.center-P.time.center|/P.time.len≤2*(1+|x-P.time.center|/P.time.len):=by
    have hdist:|J.center-P.time.center|≤|x-J.center|+|x-P.time.center|:=by
      rw [show J.center-P.time.center=(J.center-x)+(x-P.time.center) by ring]
      simpa [abs_sub_comm J.center x] using abs_add (J.center-x) (x-P.time.center)
    have hcell:=cell_center_dist J hx
    have hd:= (div_le_div_iff_of_pos_right hL).mpr hdist
    rw [add_div] at hd
    by_cases h:J.len≤P.time.len
    · have hh : |x-J.center|/P.time.len≤1/2:= (div_le_iff₀ hL).2 (by linarith)
      linarith [div_nonneg (abs_nonneg (x-P.time.center)) hL.le]
    · have hd0:=noTileFive_far hP hJ (le_of_lt (lt_of_not_ge h)) hx
      have hh:|x-J.center|/P.time.len≤|x-P.time.center|/P.time.len:=
        (div_le_div_iff_of_pos_right hL).2 (by linarith [J.len_pos])
      linarith
  have hbpos:0<1+|J.center-P.time.center|/P.time.len:=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (abs_nonneg _) hL.le)
  have hcpos:0<1+|x-P.time.center|/P.time.len:=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (abs_nonneg _) hL.le)
  have hh:=pow_le_pow_left₀ hbpos.le hbase N
  unfold packetWeight
  rw [mul_pow] at hh
  have hp:0<(1+|J.center-P.time.center|/P.time.len)^N:=pow_pos hbpos N
  have hq:0<(1+|x-P.time.center|/P.time.len)^N:=pow_pos hcpos N
  rw [←one_div,←div_eq_mul_inv]
  exact (div_le_div_iff₀ hq hp).2 (by simpa only [one_mul] using hh)

def stoppedMean (J:Dyadic)(g:ℝ→ℂ):ℂ:=(J.len⁻¹:ℝ)•(∫ x in J.cell,g x)
def stoppedRemainder (J:Dyadic)(g:ℝ→ℂ)(x:ℝ):ℂ:=g x-stoppedMean J g

lemma stoppedMean_norm (J:Dyadic)(g:ℝ→ℂ)(B:ℝ)
    (h:∫ x in J.cell,‖g x‖≤B*J.len):
    ‖stoppedMean J g‖≤B:=by
  unfold stoppedMean
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr J.len_pos)]
  refine (mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm g).trans h) (inv_nonneg.mpr J.len_pos.le)).trans_eq ?_
  field_simp [J.len_ne_zero]

lemma stoppedRemainder_integrable (J:Dyadic)(g:ℝ→ℂ)(hg:IntegrableOn g J.cell):
    IntegrableOn (stoppedRemainder J g) J.cell:=by
  unfold stoppedRemainder
  letI : IsFiniteMeasure (volume.restrict J.cell):=⟨by rw [Measure.restrict_apply_univ,Dyadic.cell_volume];simp⟩
  exact hg.sub (integrable_const _)

lemma stoppedRemainder_integral_zero (J:Dyadic)(g:ℝ→ℂ)(hg:IntegrableOn g J.cell):
    ∫ x in J.cell,stoppedRemainder J g x=0:=by
  unfold stoppedRemainder stoppedMean
  letI : IsFiniteMeasure (volume.restrict J.cell):=⟨by rw [Measure.restrict_apply_univ,Dyadic.cell_volume];simp⟩
  rw [integral_sub hg (integrable_const _),integral_const,Measure.real,Measure.restrict_apply_univ,Dyadic.cell_volume,
      ENNReal.toReal_ofReal J.len_pos.le,smul_smul,mul_inv_cancel₀ J.len_ne_zero,one_smul,sub_self]

lemma stoppedRemainder_L1 (J:Dyadic)(g:ℝ→ℂ)(B:ℝ)
    (hg:IntegrableOn g J.cell)(h:∫ x in J.cell,‖g x‖≤B*J.len):
    ∫ x in J.cell,‖stoppedRemainder J g x‖≤2*B*J.len:=by
  letI : IsFiniteMeasure (volume.restrict J.cell):=⟨by rw [Measure.restrict_apply_univ,Dyadic.cell_volume];simp⟩
  have hmean:=stoppedMean_norm J g B h
  calc
    _≤∫ x in J.cell,‖g x‖+‖stoppedMean J g‖:=
      integral_mono_ae (stoppedRemainder_integrable J g hg).norm (hg.norm.add (integrable_const _))
        (ae_of_all _ (fun x=>norm_sub_le _ _))
    _≤_:=by
      rw [integral_add hg.norm (integrable_const _),integral_const,Measure.real,Measure.restrict_apply_univ,
          Dyadic.cell_volume,ENNReal.toReal_ofReal J.len_pos.le,smul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left hmean J.len_pos.le]

/-- Common-frequency demodulated packet is differentiable on the
whole real line because both actual modulation and Schwartz
profile are differentiable. -/
lemma differentiable_demodPacket {ρ:TreeClass}(P:MultiTile ρ)(θ:ℝ):
    Differentiable ℝ (demodPacket P θ):=by
  intro x
  unfold demodPacket tilePhysical
  have h:=((cis_linear_deriv (-θ) 0 x).differentiableAt)
  simp only [add_zero] at h
  exact h.mul (tileSchwartz P).differentiable.differentiableAt

/-- Mean-zero cancellation on an actual finite stopping cell.
No independent oscillation hypothesis: the bound is proved from
the genuine packet derivative and the real no-5J geometry. -/
theorem good_cell_cancellation :
    ∃ C:ℝ,0<C∧∀ρ:TreeClass,∀A:Finset (MultiTile ρ),∀P∈A,∀T:TreeTop,
      lOverlaps P T→∀J:Dyadic,noTileFive A J→∀g:ℝ→ℂ,IntegrableOn g J.cell→
      ∀B:ℝ,0≤B→(∫ x in J.cell,‖g x‖)≤B*J.len→
      ‖∫ x in J.cell,star (demodPacket P T.freq x)*stoppedRemainder J g x‖≤
        C*B*J.len^2/(Real.sqrt P.time.len*P.time.len)*
          packetWeight 12 P.time.len P.time.center J.center:=by
  obtain ⟨K,hK,HK⟩:=uniform_modelPacket_demod_derivative 12
  refine ⟨4096*K,by positivity,fun ρ A P hP T hO J hJ g hg B hB hMass=>?_⟩
  let L:=P.time.len
  let ψ:=demodPacket P T.freq
  let b:=stoppedRemainder J g
  let D:=4096*K/(Real.sqrt L*L)*packetWeight 12 L P.time.center J.center
  have hL:P.time.len>0:=P.time.len_pos
  have hD:0≤D:=by
    unfold D
    exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hK.le)
      (mul_nonneg (Real.sqrt_nonneg _) hL.le)) (packetWeight_nonneg _ hL _ _)
  have hdiff (x:ℝ)(hx:x∈J.cell):‖deriv ψ x‖≤D:=by
    have hp:=HK ρ P T hO x
    have he : K/(Real.sqrt L*L*(1+|x-P.time.center|/L)^12)=
        K/(Real.sqrt L*L)*packetWeight 12 L P.time.center x:=by
      unfold packetWeight
      simp only [div_eq_mul_inv,mul_inv_rev,mul_comm,mul_left_comm,mul_assoc]
    change ‖deriv ψ x‖≤K/(Real.sqrt L*L*(1+|x-P.time.center|/L)^12) at hp
    rw [he] at hp
    refine hp.trans ((mul_le_mul_of_nonneg_left (good_cell_weight_reverse hP hJ 12 hx) (div_nonneg hK.le (mul_nonneg (Real.sqrt_nonneg _) hL.le))).trans_eq ?_)
    unfold D
    norm_num
    ring
  have hosc (x:ℝ)(hx:x∈J.cell):‖ψ x-ψ J.center‖≤D*(J.len/2):=by
    have hs:Convex ℝ J.cell:=convex_Ico _ _
    refine (Convex.norm_image_sub_le_of_norm_deriv_le
      (fun y hy=>differentiable_demodPacket P T.freq y) hdiff hs (center_mem_cell J) hx).trans ?_
    rw [Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (cell_center_dist J hx) hD
  have hb:IntegrableOn b J.cell:=stoppedRemainder_integrable J g hg
  have hzero:∫ x in J.cell,b x=0:=stoppedRemainder_integral_zero J g hg
  have hψ:AEStronglyMeasurable (fun x=>star (ψ x)) (volume.restrict J.cell):=
    (continuous_star.comp (differentiable_demodPacket P T.freq).continuous).aestronglyMeasurable
  have hstar:IntegrableOn (fun x=>star (ψ x)*b x) J.cell:=by
    obtain ⟨C,hC,HC⟩:=uniform_modelPacket_decay 0
    refine hb.bdd_mul' (c:=C/Real.sqrt L) hψ ?_
    filter_upwards [ae_restrict_mem J.cell_measurable] with x hx
    rw [norm_star]
    have he:‖ψ x‖=‖tilePhysical P x‖:=by unfold ψ demodPacket;rw [norm_mul,PlanarFourier.cis2pi_norm,one_mul]
    rw [he]
    -- Uniform boundedness also follows from the actual power-zero
    -- Schwartz envelope, independent of the integration region.
    exact (HC ρ P x).trans_eq (by simp [L])
  have hconst:IntegrableOn (fun x=>star (ψ J.center)*b x) J.cell:=hb.const_mul _
  have hdiffEq(x:ℝ):star (ψ x-ψ J.center)*b x=star (ψ x)*b x-star (ψ J.center)*b x:=by
    rw [star_sub,sub_mul]
  have hcancel:
      (∫ x in J.cell,star (ψ x)*b x)=
        (∫ x in J.cell,star (ψ x-ψ J.center)*b x):=by
    simp_rw [hdiffEq]
    rw [integral_sub hstar hconst,integral_const_mul,hzero,mul_zero,sub_zero]
  rw [hcancel]
  have hdiffint:IntegrableOn (fun x=>star (ψ x-ψ J.center)*b x) J.cell:=by
    simpa only [hdiffEq,Pi.sub_apply] using hstar.sub hconst
  have hpoint:∀ᵐ x∂volume.restrict J.cell,‖star (ψ x-ψ J.center)*b x‖≤D*(J.len/2)*‖b x‖:=by
    filter_upwards [ae_restrict_mem J.cell_measurable] with x hx
    rw [norm_mul,norm_star]
    exact mul_le_mul_of_nonneg_right (hosc x hx) (norm_nonneg _)
  calc
    _≤∫ x in J.cell,‖star (ψ x-ψ J.center)*b x‖:=norm_integral_le_integral_norm _
    _≤∫ x in J.cell,D*(J.len/2)*‖b x‖:=integral_mono_ae hdiffint.norm (hb.norm.const_mul _) hpoint
    _≤D*(J.len/2)*(2*B*J.len):=by rw [integral_const_mul];exact mul_le_mul_of_nonneg_left (stoppedRemainder_L1 J g B hg hMass) (mul_nonneg hD (div_nonneg J.len_pos.le (by norm_num)))
    _=_:=by unfold D L;ring

end
end PlanarFourier.OST
