import R17.ActualTailBandContact
import R17.TailAnnuliGeometry
import R17.GeneralActualSingular
namespace R17
open MeasureTheory Set Metric Real Filter R136
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2300000
variable {d:ℕ}[Nonempty (Fin d)]

/-- Pointwise gradient selection from the actual optimal samples implies
the full source tail estimate. The local small-band variation is fully
proved, and dyadic outer annuli have true uniformly bounded overlap.
Only the separately proved maximizing-sample derivative theorem supplies
the selection premise. -/
theorem actual_tail_gradient_estimate (hd:2≤d)(a A:ℝ)(ha:0<a)(hA:a≤A):
    ∃ C:ℝ,0<C ∧∀α:ℝ,a≤α→α≤A→∀g:X d→ℝ,Integrable g volume→(∀x,0≤g x)→
      ∀G:PolarGradient univ g,∀H:X d→X d,Measurable H→
      ∀U:PolarGradient univ (actualMaxReal α g),
      LocallyIntegrable (actualMaxReal α g) volume→
      (∀E:Set (X d),MeasurableSet E→U.mass E=∫⁻x in E,ENNReal.ofReal ‖H x‖)→
      ActualTailMaximizerData α g H→∀R:ℝ,0<R→
      U.mass {x|R<‖x‖}≤
        ENNReal.ofReal C*(ENNReal.ofReal ((∫x,g x)/R)+G.mass {x|R/2<‖x‖}):=by
  obtain ⟨C0,hC0,HL⟩:=actual_signed_halfBands_BV d hd a A ha hA
  obtain ⟨C1,hC1,HC⟩:=actual_smallBand_cube_local_BV hd a A ha hA
  have hd0:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hAp:0<A:=ha.trans_le hA
  have hOneA:0<1+A:=by linarith
  let ξ:=16*(d:ℝ)*(1+A)
  have hξ:0<ξ:=by unfold ξ;positivity
  let B0:ℝ:=(d:ℝ)/a*(2:ℝ)^d*ξ^(d+1)
  let B1:ℝ:=C1*(9:ℝ)^d
  have hB0:0<B0:=by unfold B0;positivity
  have hB1:0<B1:=by unfold B1;positivity
  let C:=2*B0+3*B1
  have hC:0<C:=by unfold C;positivity
  refine ⟨C,hC,?_⟩
  intro α hα hαA g hg hN G H hHm U hUloc hUden hSel R hR
  have hα0:0≤α:=ha.le.trans hα
  have hαp:0<α:=ha.trans_le hα
  have hUac:U.mass≪volume:=by
    intro E he
    let E':=toMeasurable volume E
    have hE':MeasurableSet E':=measurableSet_toMeasurable _ _
    have he':volume E'=0:=by rw [measure_toMeasurable,he]
    apply measure_mono_null (subset_toMeasurable _ _)
    rw [hUden E' hE',Measure.restrict_eq_zero.mpr he',lintegral_zero_measure]
  have hFin:∀ᵐx ∂volume,R136.posMax α (fun y=>ENNReal.ofReal (g y)) x≠⊤:=
    apertureMax_ae_finite (by omega) hα0 _ (by
      rw [←ofReal_integral_eq_lintegral_ofReal hg (Eventually.of_forall hN)]
      exact ENNReal.ofReal_ne_top)
  let I:ℝ:=∫x,g x
  have hI:0≤I:=integral_nonneg hN
  let ω:ℝ:=(volume (ball (0:X d) 1)).toReal
  have hω:0<ω:=unitVolume_real_pos d
  have hAnn(m:ℕ):U.mass (tailAnnulus R m)≤
      ENNReal.ofReal (B0*I/dyadicTailRadius R m)+ENNReal.ofReal B1*G.mass (tailOuterAnnulus R m):=by
    let r:=dyadicTailRadius R m
    have hr:0<r:=dyadicTailRadius_pos hR m
    let s:=r/(16*(d:ℝ))
    have hs:0<s:=by unfold s;positivity
    let t:=s/(1+A)
    have ht:0<t:=by unfold t;positivity
    have ht':t=r/ξ:=by unfold t s ξ;field_simp <;> ring
    let Q:=tailAnnulus (d:=d) R m
    let O:=tailOuterAnnulus (d:=d) R m
    have hQ:IsCompact Q:=tailAnnulus_compact R m
    have hO:IsOpen O:=tailOuterAnnulus_open R m
    have hthick:cthickening (4*(d:ℝ)*s) Q⊆O:=by
      have he:4*(d:ℝ)*s=r/4:=by unfold s;field_simp <;> ring
      rw [he]
      exact tailAnnulus_buffer hR m
    obtain ⟨hSloc,S,hS⟩:=HL α hα hαA t ht g hg G _ (Or.inl rfl)
    have hSbound:S.mass Q≤ENNReal.ofReal B1*G.mass O:=
      measure_small_cover_estimate S.mass G.mass hC1.le hs hQ hO hthick
        (fun c=>HC α hα hαA t ht g hg G S c s hs (by unfold t;rw [mul_div_cancel₀ _ hOneA.ne']))
    let M:=((d:ℝ)/(a*ω))*I/t^(d+1)
    have hM:0≤M:=by unfold M;positivity
    let E:Set (X d):=Q∩{x|‖H x‖≤M}
    let T:Set (X d):=Q\E
    have hE:MeasurableSet E:=hQ.measurableSet.inter (measurableSet_le hHm.norm measurable_const)
    have hT:MeasurableSet T:=hQ.measurableSet.diff hE
    have hEl:U.mass E≤ENNReal.ofReal M*volume Q:=by
      rw [hUden E hE]
      calc
        _≤∫⁻ x in E,ENNReal.ofReal M ∂volume:=by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem (μ:=volume) hE] with x hx
          exact ENNReal.ofReal_le_ofReal hx.2
        _=ENNReal.ofReal M*volume E:=setLIntegral_const _ _
        _≤_:=mul_le_mul_left' (measure_mono inter_subset_left) _
    have hContact:∀ᵐx ∂(volume:Measure (X d)).restrict T,
        actualMaxReal α g x=signedBand (Ioc 0 t) α g x:=by
      filter_upwards [ae_restrict_of_ae hSel,ae_restrict_of_ae hFin,ae_restrict_mem (μ:=volume) hT] with x hx hF hTx
      have hBad:M<‖H x‖:=by
        have hh:¬‖H x‖≤M:=fun hh=>hTx.2 ⟨hTx.1,hh⟩
        exact lt_of_not_ge hh
      obtain hz|⟨rr,hrr,z,hz,hMax,hOpt,q,hDiff⟩:=hx
      · rw [hz,norm_zero] at hBad
        linarith
      have hGrad:=actual_optimal_radius_gradient_bound hg hN x z (H x) hαp hrr hz hOpt hDiff
      have hSmall:rr≤t:=by
        apply le_of_not_gt
        intro hn
        have hB:=actual_tail_large_pair_bound hg hN ha hα ht hn.le x z (H x) hGrad
        change ‖H x‖≤M at hB
        exact (not_le_of_gt hBad) hB
      exact (actual_max_smallBand_contact hg hN hα0 ht hrr hSmall x z hz hF hMax).symm
    have hTL:U.mass T≤S.mass T:=actualBV_ac_contact_mass_le hUloc hSloc U S hUac hT hContact
    have hMass:U.mass Q≤ENNReal.ofReal M*volume Q+ENNReal.ofReal B1*G.mass O:=by
      have hEq:Q=E∪T:=by
        ext x
        constructor
        · intro hx
          by_cases hxE:x∈E
          · exact Or.inl hxE
          · exact Or.inr ⟨hx,hxE⟩
        · intro hx
          exact hx.elim And.left And.left
      calc
        _=U.mass (E∪T):=congrArg U.mass hEq
        _≤U.mass E+U.mass T:=measure_union_le _ _
        _≤_:=add_le_add hEl (hTL.trans ((measure_mono diff_subset).trans hSbound))
    have hVol:volume Q≤ENNReal.ofReal ((2*r)^d)*ENNReal.ofReal ω:=by
      have hSub:Q⊆closedBall (0:X d) (2*r):=fun x hx=>by simpa [mem_closedBall,dist_zero_right] using hx.2
      refine (measure_mono hSub).trans_eq ?_
      rw [Measure.addHaar_closedBall_eq_addHaar_ball,volume_ball_scale (0:X d) (by positivity:0<2*r),unitVolume]
      unfold ω
      rw [ENNReal.ofReal_toReal measure_ball_lt_top.ne]
    have hMbound:ENNReal.ofReal M*volume Q≤ENNReal.ofReal (B0*I/r):=by
      refine (mul_le_mul_left' hVol _).trans_eq ?_
      rw [←mul_assoc,←ENNReal.ofReal_mul hM,←ENNReal.ofReal_mul (by positivity)]
      congr 1
      unfold M B0
      rw [ht',div_pow,mul_pow]
      simp only [pow_succ]
      field_simp [hω.ne',hξ.ne',ha.ne',hr.ne']
      <;> ring <;> simp
    exact hMass.trans (add_le_add hMbound le_rfl)
  have hGeo:∑'m:ℕ,ENNReal.ofReal (B0*I/dyadicTailRadius R m)=ENNReal.ofReal (2*B0*I/R):=by
    have he(m:ℕ):B0*I/dyadicTailRadius R m=(B0*I/R)*(1/2:ℝ)^m:=by
      unfold dyadicTailRadius
      rw [div_pow,one_pow]
      field_simp [hR.ne']
      <;> ring <;> simp
    simp_rw [he,ENNReal.ofReal_mul (by positivity:0≤B0*I/R),ENNReal.ofReal_pow (by norm_num:0≤(1/2:ℝ))]
    rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric]
    rw [show (1-ENNReal.ofReal (1/2))⁻¹=(2:ℝ≥0∞) by rw [ENNReal.ofReal_div_of_pos (by norm_num:0<(2:ℝ))];norm_num]
    rw [←ENNReal.ofReal_ofNat (n:=2),←ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  calc
    _≤U.mass (⋃m:ℕ,tailAnnulus R m):=measure_mono (tailAnnulus_covers hR)
    _≤∑'m:ℕ,U.mass (tailAnnulus R m):=measure_iUnion_le _
    _≤∑'m:ℕ,(ENNReal.ofReal (B0*I/dyadicTailRadius R m)+ENNReal.ofReal B1*G.mass (tailOuterAnnulus R m)):=
      ENNReal.tsum_le_tsum hAnn
    _=ENNReal.ofReal (2*B0*I/R)+ENNReal.ofReal B1*(∑'m:ℕ,G.mass (tailOuterAnnulus R m)):=by
      rw [ENNReal.tsum_add,hGeo,ENNReal.tsum_mul_left]
    _≤ENNReal.ofReal (2*B0*I/R)+ENNReal.ofReal B1*((3:ℝ≥0∞)*G.mass {x|R/2<‖x‖}):=
      add_le_add_left (mul_le_mul_left' (tailOuterAnnuli_measure_sum G.mass hR) _) _
    _≤ENNReal.ofReal C*(ENNReal.ofReal (I/R)+G.mass {x|R/2<‖x‖}):=by
      rw [mul_add,←ENNReal.ofReal_mul hC.le]
      refine add_le_add (ENNReal.ofReal_le_ofReal ?_) ?_
      · unfold C
        have h:=mul_le_mul_of_nonneg_right (show 2*B0≤2*B0+3*B1 by linarith) (div_nonneg hI hR.le)
        simpa only [mul_div_assoc] using h
      · rw [←mul_assoc,←ENNReal.ofReal_ofNat (n:=3),←ENNReal.ofReal_mul hB1.le]
        exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal (by unfold C;linarith)) _

end
end R17
