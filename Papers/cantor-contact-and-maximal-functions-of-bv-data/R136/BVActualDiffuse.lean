import R136.BVFiniteApproxReconstruct
import R136.ActualAbsoluteContact
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

/-- Every measure annihilating finite codimension-one Hausdorff measure sets
sees genuine strong approximate continuity of an integrable BV input almost
everywhere. This proves the diffuse concentration bridge by actual
finite-perimeter layers, Vitali covers, vanishing high-level budgets and
mean-oscillation estimates, without postulating the BV structure theorem. -/
theorem actualBV_diffuse_strongApprox_measurable_ae {n:ℕ} {u:BVSpace (n+1)→ℝ}
    (hm:Measurable u) (hu:Integrable u volume) (G:PolarGradient univ u)
    (ν:Measure (BVSpace (n+1))) (hν:∀ A:Set (BVSpace (n+1)),μH[(n:ℝ)] A<⊤→ν A=0):
    ∀ᵐ x ∂ν,∃ L:ℝ,strongApproxValue u x L:=by
  obtain ⟨t,hDense,hLevel⟩:=actualBV_dense_good_levels_ae hm hu.locallyIntegrable G ν hν
  have hOsc:=actualBV_mean_oscillation_diffuse_ae hu.locallyIntegrable G ν hν
  have hp:ν (approxPlusInfinity u)=0:=hν _ ((actualBV_plusInfinity_hausdorff_null hm hu G).trans_lt (by simp))
  have hn:ν (approxPlusInfinity (fun y=> -u y))=0:=hν _
    ((actualBV_plusInfinity_hausdorff_null hm.neg hu.neg (negativePolar G)).trans_lt (by simp))
  have hpAE:∀ᵐ x ∂ν,x∉approxPlusInfinity u:=by rw [ae_iff];simpa using hp
  have hnAE:∀ᵐ x ∂ν,x∉approxPlusInfinity (fun y=> -u y):=by rw [ae_iff];simpa using hn
  filter_upwards [hLevel,hOsc,hpAE,hnAE] with x hx hox hpx hnx
  exact strong_approx_of_dense_finite_levels hu.locallyIntegrable x hpx hnx hox t hDense hx

def polarGradient_ae_congr {d:ℕ} {u w:BVSpace d→ℝ} (G:PolarGradient univ u)
    (h:u=ᵐ[(volume:Measure (BVSpace d))]w):PolarGradient univ w where
  mass:=G.mass
  finite:=G.finite
  supported:=G.supported
  polar:=G.polar
  polar_measurable:=G.polar_measurable
  polar_unit:=G.polar_unit
  ibp:=by
    intro φ hφ hK hD v
    rw [←G.ibp φ hφ hK hD v]
    congr 1
    apply integral_congr_ae
    filter_upwards [h] with x hx
    change w x*fderiv ℝ φ x v=u x*fderiv ℝ φ x v
    rw [hx]

lemma strongApproxValue_ae_congr {d:ℕ} {u w:BVSpace d→ℝ}
    (h:u=ᵐ[(volume:Measure (BVSpace d))]w) {x:BVSpace d} {L:ℝ}
    (hL:strongApproxValue u x L):strongApproxValue w x L:=by
  unfold strongApproxValue at *
  convert hL using 1
  funext r
  unfold posBallAvg
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae h] with y hy
  change ENNReal.ofReal |w y-L|=ENNReal.ofReal |u y-L|
  rw [hy]

theorem actualBV_diffuse_strongApprox_ae {n:ℕ} {u:BVSpace (n+1)→ℝ}
    (hu:Integrable u volume) (G:PolarGradient univ u)
    (ν:Measure (BVSpace (n+1))) (hν:∀ A:Set (BVSpace (n+1)),μH[(n:ℝ)] A<⊤→ν A=0):
    ∀ᵐ x ∂ν,∃ L:ℝ,strongApproxValue u x L:=by
  let U:=hu.1.mk u
  have hU:Measurable U:=hu.1.stronglyMeasurable_mk.measurable
  have he:u=ᵐ[(volume:Measure (BVSpace (n+1)))]U:=hu.1.ae_eq_mk
  have hUi:Integrable U volume:=hu.congr he
  have H:=actualBV_diffuse_strongApprox_measurable_ae hU hUi (polarGradient_ae_congr G he) ν hν
  filter_upwards [H] with x hx
  obtain ⟨L,hL⟩:=hx
  exact ⟨L,strongApproxValue_ae_congr he.symm hL⟩

/-- True strong approximate continuity also holds for every Lebesgue-a.e.
locally integrable function, from Mathlib's actual Vitali differentiation. -/
theorem actualStrongApprox_lebesgue_ae {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume):∀ᵐ x ∂volume,strongApproxValue u x (u x):=by
  have H:=(Besicovitch.vitaliFamily (volume:Measure (BVSpace d))).ae_tendsto_lintegral_enorm_sub_div hu
  filter_upwards [H] with x hx
  have ht:=hx.comp (Besicovitch.tendsto_filterAt volume x)
  unfold strongApproxValue
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have he:closedBall x r=ᵐ[(volume:Measure (BVSpace d))] ball x r:=by
    exact (ae_eq_of_subset_of_measure_ge (μ:=(volume:Measure (BVSpace d))) ball_subset_closedBall
      (Measure.addHaar_closedBall_eq_addHaar_ball volume x r).le
      measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne).symm
  change (∫⁻ y in closedBall x r,‖u y-u x‖ₑ)/volume (closedBall x r)=posBallAvg (fun y=>ENNReal.ofReal |u y-u x|) x r
  rw [Measure.restrict_congr_set he,Measure.addHaar_closedBall_eq_addHaar_ball]
  simp only [posBallAvg,←ofReal_norm_eq_enorm,Real.norm_eq_abs]

end
end R136
