import PlanarFourier.OSTGoodFar
import PlanarFourier.OSTGoodThreePartition
namespace PlanarFourier.OST
open Set Finset MeasureTheory Real Complex
open scoped Classical ENNReal BigOperators
noncomputable section

def demodInput (θ:ℝ)(f:TimeL2)(x:ℝ):ℂ:=PlanarFourier.cis2pi (-θ*x)*f x

lemma demodInput_norm (θ:ℝ)(f:TimeL2)(x:ℝ):‖demodInput θ f x‖=‖f x‖:=by
  rw [demodInput,norm_mul,PlanarFourier.cis2pi_norm,one_mul]

lemma demodInput_aestronglyMeasurable (θ:ℝ)(f:TimeL2):AEStronglyMeasurable (demodInput θ f) volume:=by
  unfold demodInput
  exact (show Continuous (fun x:ℝ=>PlanarFourier.cis2pi (-θ*x)) by unfold PlanarFourier.cis2pi;fun_prop).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)

lemma demodInput_integrable_cell (θ:ℝ)(f:TimeL2)(F:Set ℝ)(hf:restrictedInput f F)(J:Dyadic):
    IntegrableOn (demodInput θ f) J.cell:=by
  have hV:volume J.cell≠∞:=by rw [Dyadic.cell_volume];simp
  exact (integrableOn_const (C:=(1:ℝ)) hV).mono'
    (demodInput_aestronglyMeasurable θ f).restrict (ae_restrict_of_ae (by
      filter_upwards [restrictedInput_global hf] with x hx
      rw [demodInput_norm];exact hx))

lemma demodInput_cell_mass (θ:ℝ)(f:TimeL2)(F:Set ℝ)(hF:MeasurableSet F)(hf:restrictedInput f F)
    (J:Dyadic)(B:ℝ)(hB:0≤B)(hMass:volume (F∩J.cell)≤ENNReal.ofReal (B*J.len)):
    (∫ x in J.cell,‖demodInput θ f x‖)≤B*J.len:=by
  have hg:=demodInput_integrable_cell θ f F hf J
  have hpoint:∀ᵐ x∂volume.restrict J.cell,
      ENNReal.ofReal ‖demodInput θ f x‖≤F.indicator (fun _=>1:ℝ→ℝ≥0∞) x:=by
    filter_upwards [ae_restrict_of_ae hf] with x hx
    rw [demodInput_norm]
    by_cases h:x∈F
    · rw [indicator_of_mem h] at hx ⊢
      simpa using ENNReal.ofReal_le_ofReal hx
    · rw [indicator_of_not_mem h] at hx ⊢
      simp [le_antisymm hx (norm_nonneg _)]
  have hh: (∫⁻ x in J.cell,ENNReal.ofReal ‖demodInput θ f x‖)≤ENNReal.ofReal (B*J.len):=by
    refine (lintegral_mono_ae hpoint).trans ?_
    rw [lintegral_indicator hF,setLIntegral_one,Measure.restrict_apply hF]
    exact hMass
  rw [←ofReal_integral_eq_lintegral_ofReal hg.norm (ae_of_all _ (fun _=>norm_nonneg _))] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB J.len_pos.le)).mp hh

def stoppedMeanFn (R:Finset Dyadic)(g:ℝ→ℂ)(x:ℝ):ℂ:=
  ∑ J∈R,J.cell.indicator (fun _=>stoppedMean J g) x

lemma stoppedMeanFn_eq_on_cell (R:Finset Dyadic)(g:ℝ→ℂ)
    (hR:(R:Set Dyadic).PairwiseDisjoint Dyadic.cell){J:Dyadic}(hJ:J∈R){x:ℝ}(hx:x∈J.cell):
    stoppedMeanFn R g x=stoppedMean J g:=by
  classical
  unfold stoppedMeanFn
  rw [sum_eq_single J]
  · exact indicator_of_mem hx _
  · intro K hK hne
    exact indicator_of_not_mem (fun hxK=>Set.disjoint_left.mp (hR hK hJ hne) hxK hx) _
  · intro hn;exact (hn hJ).elim

lemma stoppedMeanFn_zero_outside (R:Finset Dyadic)(g:ℝ→ℂ){x:ℝ}
    (hx:x∉⋃ J∈R,J.cell):stoppedMeanFn R g x=0:=by
  unfold stoppedMeanFn
  exact sum_eq_zero (fun J hJ=>indicator_of_not_mem (fun h=>hx (mem_iUnion₂.mpr ⟨J,hJ,h⟩)) _)

lemma stoppedMeanFn_measurable (R:Finset Dyadic)(g:ℝ→ℂ):Measurable (stoppedMeanFn R g):=
  Finset.measurable_sum _ (fun J _=>measurable_const.indicator J.cell_measurable)

def remodMean (θ:ℝ)(R:Finset Dyadic)(g:ℝ→ℂ)(x:ℝ):ℂ:=
  PlanarFourier.cis2pi (θ*x)*stoppedMeanFn R g x

lemma remodMean_measurable (θ:ℝ)(R:Finset Dyadic)(g:ℝ→ℂ):Measurable (remodMean θ R g):=
  (show Continuous (fun x:ℝ=>PlanarFourier.cis2pi (θ*x)) by unfold PlanarFourier.cis2pi;fun_prop).measurable.mul
    (stoppedMeanFn_measurable R g)

lemma remodMean_bound (θ:ℝ)(R:Finset Dyadic)(g:ℝ→ℂ)
    (U:Set ℝ)(hR:(R:Set Dyadic).PairwiseDisjoint Dyadic.cell)(hCover:(⋃ J∈R,J.cell)=U)
    (B:ℝ)(hB:0≤B)(hMass:∀J∈R,(∫ x in J.cell,‖g x‖)≤B*J.len)(x:ℝ):
    ‖remodMean θ R g x‖≤U.indicator (fun _=>B) x:=by
  rw [remodMean,norm_mul,PlanarFourier.cis2pi_norm,one_mul]
  by_cases hx:x∈U
  · rw [indicator_of_mem hx]
    have hx' : x∈⋃ J∈R,J.cell := by rwa [hCover]
    obtain ⟨J,hJ,hxJ⟩:=mem_iUnion₂.mp hx'
    rw [stoppedMeanFn_eq_on_cell R g hR hJ hxJ]
    exact stoppedMean_norm J g B (hMass J hJ)
  · rw [indicator_of_not_mem hx,stoppedMeanFn_zero_outside R g (by rwa [hCover])]
    simp

lemma remodMean_memLp (θ:ℝ)(R:Finset Dyadic)(g:ℝ→ℂ)
    (U:Set ℝ)(hU:MeasurableSet U)(hUfin:volume U≠∞)
    (hR:(R:Set Dyadic).PairwiseDisjoint Dyadic.cell)(hCover:(⋃ J∈R,J.cell)=U)
    (B:ℝ)(hB:0≤B)(hMass:∀J∈R,(∫ x in J.cell,‖g x‖)≤B*J.len):
    MemLp (remodMean θ R g) 2 volume:=
  (memLp_indicator_const 2 hU B (Or.inr hUfin)).mono'
    (remodMean_measurable θ R g).aestronglyMeasurable
    (ae_of_all _ (remodMean_bound θ R g U hR hCover B hB hMass))

lemma remodMean_energy (θ:ℝ)(R:Finset Dyadic)(g:ℝ→ℂ)
    (U:Set ℝ)(hU:MeasurableSet U)(hUfin:volume U≠∞)
    (hR:(R:Set Dyadic).PairwiseDisjoint Dyadic.cell)(hCover:(⋃ J∈R,J.cell)=U)
    (B:ℝ)(hB:0≤B)(hMass:∀J∈R,(∫ x in J.cell,‖g x‖)≤B*J.len):
    ‖(remodMean_memLp θ R g U hU hUfin hR hCover B hB hMass).toLp (remodMean θ R g)‖^2≤B^2*(volume U).toReal:=by
  let hg:=remodMean_memLp θ R g U hU hUfin hR hCover B hB hMass
  let G:TimeL2:=hg.toLp (remodMean θ R g)
  have hp:∀ᵐ x∂volume,ENNReal.ofReal (‖G x‖^2)≤U.indicator (fun _=>ENNReal.ofReal (B^2)) x:=by
    filter_upwards [MemLp.coeFn_toLp hg] with x hx
    rw [hx]
    have hb:=remodMean_bound θ R g U hR hCover B hB hMass x
    by_cases h:x∈U
    · rw [indicator_of_mem h] at hb ⊢
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hb 2)
    · rw [indicator_of_not_mem h] at hb ⊢
      simp [le_antisymm hb (norm_nonneg _)]
  have hlin: ENNReal.ofReal (‖G‖^2)≤ENNReal.ofReal (B^2*(volume U).toReal):=by
    rw [←timeL2_energy]
    unfold timeEnergy
    refine (lintegral_mono_ae hp).trans_eq ?_
    rw [lintegral_indicator hU,setLIntegral_const,←ENNReal.ofReal_toReal hUfin,
      ←ENNReal.ofReal_mul (sq_nonneg _),ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg)).mp hlin

lemma phase_mul_star (u:ℝ):star (PlanarFourier.cis2pi u)*PlanarFourier.cis2pi u=1:=by
  have hh (z:ℂ):star z*z=((‖z‖^2:ℝ):ℂ):=by
    rw [mul_comm]
    simpa only [←Complex.sq_norm] using Complex.mul_conj z
  rw [hh,PlanarFourier.cis2pi_norm]
  norm_num

lemma phase_inverse (u:ℝ):PlanarFourier.cis2pi (-u)*PlanarFourier.cis2pi u=1:=by
  rw [←PlanarFourier.cis2pi_add,neg_add_cancel,PlanarFourier.cis2pi]
  simp

lemma demod_pair {ρ:TreeClass}(P:MultiTile ρ)(θ:ℝ)(f:TimeL2)(x:ℝ):
    star (tilePhysical P x)*f x=star (demodPacket P θ x)*demodInput θ f x:=by
  unfold demodPacket demodInput
  rw [star_mul]
  calc
    _=star (tilePhysical P x)*1*f x:=by ring
    _=_:=by rw [←phase_mul_star (-θ*x)];ring

lemma remod_pair {ρ:TreeClass}(P:MultiTile ρ)(θ:ℝ)(R:Finset Dyadic)(g:ℝ→ℂ)(x:ℝ):
    star (tilePhysical P x)*remodMean θ R g x=star (demodPacket P θ x)*stoppedMeanFn R g x:=by
  have hphase:star (PlanarFourier.cis2pi (-θ*x))=PlanarFourier.cis2pi (θ*x):=by
    have h1:=phase_mul_star (-θ*x)
    have h2:PlanarFourier.cis2pi (θ*x)*PlanarFourier.cis2pi (-θ*x)=1:=by
      rw [mul_comm,neg_mul]
      exact phase_inverse (θ*x)
    apply mul_right_cancel₀ (b:=PlanarFourier.cis2pi (-θ*x))
    · intro hz
      have hn:=PlanarFourier.cis2pi_norm (-θ*x)
      rw [hz,norm_zero] at hn
      norm_num at hn
    · exact h1.trans h2.symm
  unfold remodMean demodPacket
  rw [star_mul,hphase]
  ring

/-- Actual near + far decomposition against the true packet;
the stopped averages and mean-zero correction are defined by
ordinary Bochner integrals of the genuine demodulated input. -/
lemma actual_good_coefficient_split {ρ:TreeClass}(P:MultiTile ρ)(T:TreeTop)
    (R:Finset Dyadic)(hR:(R:Set Dyadic).PairwiseDisjoint Dyadic.cell)
    (hCover:(⋃ J∈R,J.cell)=T.time.dilate 3)(f:TimeL2)
    (B:ℝ)(hB:0≤B)(hMass:∀J∈R,(∫ x in J.cell,‖demodInput T.freq f x‖)≤B*J.len):
    let U:=T.time.dilate 3
    let hg:=remodMean_memLp T.freq R (demodInput T.freq f) U measurableSet_Ico
      (by rw [dilate_volume];simp) hR hCover B hB hMass
    let G:TimeL2:=hg.toLp (remodMean T.freq R (demodInput T.freq f))
    packetCoefficient f P=packetCoefficient G P+
      cancellationCoefficient P T R (demodInput T.freq f)+farCoefficient P T.time f:=by
  classical
  intro U hg G
  have hC:∀ J∈R,IntegrableOn (fun x=>star (tilePhysical P x)*f x) J.cell:=
    fun J _=>(coeff_integrable P f).integrableOn
  have hG:∀ J∈R,IntegrableOn (fun x=>star (tilePhysical P x)*G x) J.cell:=
    fun J _=>(coeff_integrable P G).integrableOn
  have hF0:∫ x,star (tilePhysical P x)*f x=
      (∫ x in U,star (tilePhysical P x)*f x)+farCoefficient P T.time f:=by
    unfold farCoefficient
    exact (integral_add_compl measurableSet_Ico (coeff_integrable P f)).symm
  have hG0:∫ x,star (tilePhysical P x)*G x=(∫ x in U,star (tilePhysical P x)*G x):=by
    have h:=integral_add_compl (show MeasurableSet U from measurableSet_Ico) (coeff_integrable P G)
    have hz:∫ x in Uᶜ,star (tilePhysical P x)*G x=0:=by
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem (show MeasurableSet Uᶜ from measurableSet_Ico.compl),
        ae_restrict_of_ae (MemLp.coeFn_toLp hg)] with x hx hGx
      rw [hGx,remodMean,stoppedMeanFn_zero_outside R _ (by rw [hCover];exact hx),mul_zero,mul_zero] <;> rfl
    rw [hz,add_zero] at h
    exact h.symm
  have hc(J:Dyadic)(hJ:J∈R):
      (∫ x in J.cell,star (tilePhysical P x)*f x)=
      (∫ x in J.cell,star (tilePhysical P x)*G x)+
        (∫ x in J.cell,star (demodPacket P T.freq x)*stoppedRemainder J (demodInput T.freq f) x):=by
    have hfun:∀ᵐ x∂volume.restrict J.cell,
        star (tilePhysical P x)*f x-star (tilePhysical P x)*G x=
          star (demodPacket P T.freq x)*stoppedRemainder J (demodInput T.freq f) x:=by
      filter_upwards [ae_restrict_mem J.cell_measurable,ae_restrict_of_ae (MemLp.coeFn_toLp hg)] with x hx hGx
      rw [demod_pair P T.freq f x,hGx,remod_pair,
        stoppedMeanFn_eq_on_cell R _ hR hJ hx,stoppedRemainder,mul_sub]
    have hEq:=integral_congr_ae hfun
    rw [integral_sub (hC J hJ) (hG J hJ)] at hEq
    exact (sub_eq_iff_eq_add.mp hEq).trans (add_comm _ _)
  have hCoverU:(⋃ J∈R,J.cell)=U:=hCover
  rw [packetCoeff_integral,packetCoeff_integral,hF0,hG0,←hCoverU,
    integral_finset_biUnion R (fun J _=>J.cell_measurable) hR hC,
    integral_finset_biUnion R (fun J _=>J.cell_measurable) hR hG,cancellationCoefficient]
  have hsum: (∑ J∈R,∫ x in J.cell,star (tilePhysical P x)*f x)=
      ∑ J∈R,((∫ x in J.cell,star (tilePhysical P x)*G x)+
        (∫ x in J.cell,star (demodPacket P T.freq x)*stoppedRemainder J (demodInput T.freq f) x)) :=
    sum_congr rfl hc
  rw [hsum,sum_add_distrib]

end
end PlanarFourier.OST
