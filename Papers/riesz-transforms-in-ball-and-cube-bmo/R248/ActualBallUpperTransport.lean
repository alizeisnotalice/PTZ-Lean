import R248.ActualBallUpperTransportTools

namespace R248.Actual
open Real MeasureTheory Filter Set Metric
open scoped ENNReal Topology Classical RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

theorem ballPolar_positive_transport {d:ℕ} (hd:2≤d) {Q:Space d→Space d} (hQ:Measurable Q)
    (hI:Integrable Q) (hSupp:∀ x,1<‖x‖→ Q x=0) (hMean:∀ w:Space d,∫ y,⟪Q y,w⟫_ℝ=0):
    (∫⁻ x in (closedBall (0:Space d) (1+1/(d:ℝ)))ᶜ,ENNReal.ofReal |ballPhysical Q x|)≤
      (ENNReal.ofReal (sphereArea d)*ENNReal.ofReal (sphereRieszConstant d))*
        ∫⁻ s in Ioc (0:ℝ) 1,ENNReal.ofReal (s^(d-1))*
          (∫⁻ r in Ioi (1+1/(d:ℝ)),ENNReal.ofReal (1/r)*ballAngularAbs Q s (s/r)):=by
  have hd0:0<d:=by omega
  let A:=ENNReal.ofReal (sphereArea d)
  let C:=ENNReal.ofReal (sphereRieszConstant d)
  let R:ℝ:=1+1/(d:ℝ)
  let W:=fun s:ℝ=>ENNReal.ofReal (s^(d-1))
  let U:=fun r:ℝ=>ENNReal.ofReal (1/r)
  let I:=Ioc (0:ℝ) 1
  let J:=Ioi R
  let F0:=fun p:ℝ×ℝ=>ballAngularAbs Q p.1 p.2
  let φ:=fun p:ℝ×ℝ=>(p.2,p.2/p.1)
  let F:=F0 ∘ φ
  have hW:Measurable W:=(continuous_id.pow _).measurable.ennreal_ofReal
  have hU:Measurable U:=(measurable_const.div measurable_id).ennreal_ofReal
  have hArg:Measurable φ:=
    (show Measurable (Prod.snd:ℝ×ℝ→ℝ) from measurable_snd).prodMk ((show Measurable (Prod.snd:ℝ×ℝ→ℝ) from measurable_snd).div (show Measurable (Prod.fst:ℝ×ℝ→ℝ) from measurable_fst))
  have hF0:Measurable F0:=ballAngularAbs_measurable (d:=d) hd0 hQ
  have hF:Measurable F:=hF0.comp hArg
  have hR:0≤R:=by unfold R;positivity
  let P:=fun r:ℝ=>W r*(∫⁻ u:UnitSphere d,ENNReal.ofReal |ballPhysical Q (r • u.1)| ∂sphereProb d)
  have hAE:∀ᵐ r∂volume.restrict J,P r≤C*(U r*(∫⁻ s in I,W s*F (r,s))):=by
    apply (ae_restrict_mem (show MeasurableSet J from measurableSet_Ioi)).mono
    intro r hr
    exact ballPhysical_polar_integrated_bound hd hQ hI hSupp hMean hr
  have hRec:(∫⁻ r in J,P r)≤C*(∫⁻ s in I,W s*(∫⁻ r in J,U r*F (r,s))):=
    positive_outer_receiver (volume.restrict J) (volume.restrict I) P U W F C hU hW hF
      (fun _=>ENNReal.ofReal_ne_top) (fun _=>ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top hAE
  have hEq:(∫⁻ x in (closedBall (0:Space d) R)ᶜ,ENNReal.ofReal |ballPhysical Q x|)=A*(∫⁻ r in J,P r):=
    polar_lintegral_exterior_prob hd0 ((ballPhysical_measurable hQ).abs.ennreal_ofReal) hR
  calc
    _=A*(∫⁻ r in J,P r):=hEq
    _≤A*(C*(∫⁻ s in I,W s*(∫⁻ r in J,U r*F (r,s)))):=mul_le_mul_left' hRec A
    _=_:=(mul_assoc _ _ _).symm

end
end R248.Actual
