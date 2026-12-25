import R17.JointConcentrationData
namespace R17
open MeasureTheory Set Metric Real Filter R136
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {d:ℕ}[Nonempty (Fin d)] {a A:ℝ}(P:JointConcentrationData (d:=d) a A)

theorem JointConcentrationData.small_branch_mass (ha:0<a)(j k:ℕ)
    (S:PolarGradient univ (signedBand (Ioc 0 (R136.dyadicRadius k)) (P.αj j) (P.gj j)))
    (hS:LocallyIntegrable (signedBand (Ioc 0 (R136.dyadicRadius k)) (P.αj j) (P.gj j)) volume)
    {E:Set (X d)}(hE:MeasurableSet E):
    P.outputMassj j (E∩P.smallerSet j k)≤S.mass E:=by
  let T:=E∩P.smallerSet j k
  let V:=T∩{x|P.Hj j x≠0}
  have hT:MeasurableSet T:=hE.inter (P.smallerSet_measurable ha j k)
  have hV:MeasurableSet V:=hT.inter ((measurableSet_eq_fun (P.hmHj j) measurable_const).compl)
  have hEq:P.outputMassj j T=P.outputMassj j V:=by
    have hZero:P.outputMassj j (T\V)=0:=by
      rw [P.outputMassj_apply _ (hT.diff hV)]
      have hZ:∀ᵐx∂(volume:Measure (X d)).restrict (T\V),ENNReal.ofReal ‖P.Hj j x‖=0:=by
        filter_upwards [ae_restrict_mem (μ:=volume) (hT.diff hV)] with x hx
        have he:P.Hj j x=0:=by
          by_contra h
          exact hx.2 ⟨hx.1,h⟩
        simp [he]
      rw [lintegral_congr_ae hZ,lintegral_zero]
    apply measure_congr
    have hh:∀ᵐx∂P.outputMassj j,x∉T\V:=by rw [ae_iff];simpa using hZero
    filter_upwards [hh] with x hx
    exact propext ⟨fun h=>by_contra (fun hn=>hx ⟨h,hn⟩),fun h=>h.1⟩
  have hα:0≤P.αj j:=ha.le.trans (P.haj j)
  have hFin:=posMax_nonnegative_ae_finite hα (P.hgj j) (P.hNj j)
  have hContact:∀ᵐx∂(volume:Measure (X d)).restrict V,
      actualMaxReal (P.αj j) (P.gj j) x=
      signedBand (Ioc 0 (R136.dyadicRadius k)) (P.αj j) (P.gj j) x:=by
    filter_upwards [ae_restrict_of_ae (P.actual_selection ha j),ae_restrict_of_ae hFin,
      ae_restrict_mem (μ:=volume) hV] with x hs hf hx
    obtain hz|⟨rr,hrr,z,hz,hMax,hOpt,q,hDiff⟩:=hs
    · exact (hx.2 hz).elim
    have hSmall:rr≤R136.dyadicRadius k:=by
      apply le_of_not_gt
      intro h
      have HH:=largeMax_ge_avg (R136.dyadicRadius_pos k) (P.hgj j) x ((P.αj j*rr) • z) h.le
        (offset_admissible hα hrr hz)
      rw [hMax] at HH
      exact (not_lt_of_ge HH) hx.1.2
    exact (actual_max_smallBand_contact (P.hgj j) (P.hNj j) hα (R136.dyadicRadius_pos k)
      hrr hSmall x z hz hf hMax).symm
  have HH:=actualBV_ac_contact_mass_le (P.hUlocj j) hS (P.outputPolarj j) S
    (P.outputMassj_ac j) hV hContact
  change P.outputMassj j T≤S.mass E
  rw [hEq]
  exact HH.trans (measure_mono (fun _ hx=>hx.1.1))

theorem JointConcentrationData.compact_budget (hd:2≤d)(ha:0<a)(hA:a≤A):
    ∃D:ℝ,0<D∧∀K:Set (X d),IsCompact K→∀η:ℝ,0<η→
      ∀ᶠj:ℕ in atTop,P.errorMass j K≤ENNReal.ofReal D*P.inputMass K+ENNReal.ofReal η:=by
  obtain ⟨C,hC,HC⟩:=actual_smallBand_cube_local_BV hd a A ha hA
  obtain ⟨C0,hC0,HL⟩:=actual_signed_halfBands_BV d hd a A ha hA
  letI:=P.inputMass_finite
  refine ⟨C*(9:ℝ)^d,by positivity,?_⟩
  apply compact_concentration_budget P.inputMass P.inputMassj P.errorMass hC P.inputMass_stable
  intro s hs
  have hA0:0<A:=ha.trans_le hA
  obtain ⟨k,hk⟩:=(R136.dyadicRadius_tends.eventually (Iio_mem_nhds (show 0<s/(1+A) by positivity))).exists
  let t:=R136.dyadicRadius k
  have ht:0<t:=R136.dyadicRadius_pos k
  have hts:(1+A)*t≤s:=by
    rw [mul_comm]
    exact ((lt_div_iff₀ (by positivity:0<1+A)).mp hk).le
  have hAll:∀j:ℕ,LocallyIntegrable (signedBand (Ioc 0 t) (P.αj j) (P.gj j)) volume ∧
      ∃S:PolarGradient univ (signedBand (Ioc 0 t) (P.αj j) (P.gj j)),
        S.mass univ≤ENNReal.ofReal C0*P.inputMassj j univ:=
    fun j=>HL (P.αj j) (P.haj j) (P.hAj j) t ht (P.gj j) (P.hgj j) (P.inputPolarj j) _ (Or.inl rfl)
  choose S hS using fun j=>(hAll j).2
  refine ⟨fun j=>(S j).mass,?_,?_⟩
  · intro j c
    exact HC (P.αj j) (P.haj j) (P.hAj j) t ht (P.gj j) (P.hgj j)
      (P.inputPolarj j) (S j) c s hs hts
  · intro K hK η hη
    filter_upwards [P.error_split_eventually ha k K hK hη] with j hj
    exact (hj K hK.measurableSet subset_rfl).trans
      (add_le_add_right (P.small_branch_mass ha j k (S j) (hAll j).1 hK.measurableSet) _)
end
end R17
