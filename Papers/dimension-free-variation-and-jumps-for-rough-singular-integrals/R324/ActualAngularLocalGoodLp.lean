import R324.ActualAngularUnboundedLp
import R324.ActualAngularLocalGood
namespace R324
open MeasureTheory Set Filter Finset Complex Real Metric
open scoped ENNReal NNReal Topology Classical BigOperators Interval
noncomputable section
variable {n:ℕ}
theorem actual_angularLocalGood_ae_Lp {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hΩ:Integrable Ω (sphereLaw n))(hmf:Measurable f)
    {p:ℝ}(hp:1<p)(hF:(∫⁻x,ENNReal.ofReal (‖f x‖^p))<⊤):
    ∀ᵐx:Vec (n+2)∂volume,angularLocalGood Ω f x:=by
  have hAE:∀ᵐx:Vec (n+2)∂volume,∀m:ℕ,Integrable
      (fun p=>angularAnnulusWeight Ω p*f (x-angularAnnulusShift p)) (angularAnnulusMeasure n (1/((m:ℝ)+1)) (m+1)):=by
    rw [ae_all_iff]
    exact fun m=>actual_angularJoint_integrable_ae_Lp hmΩ hΩ hmf hp hF (by positivity)
  filter_upwards [hAE] with x hx
  intro u v hu
  obtain ⟨m,hm⟩:=exists_nat_ge (max u⁻¹ v)
  have hInv:1/((m:ℝ)+1)≤u:=by
    have h1:u⁻¹≤(m:ℝ)+1:=(le_max_left _ _).trans (hm.trans (by linarith))
    rw [one_div,(inv_le_comm₀ (by positivity:0<(m:ℝ)+1) hu)]
    exact h1
  have hV:v≤(m:ℝ)+1:=(le_max_right _ _).trans (hm.trans (by linarith))
  apply (hx m).mono_measure
  rw [angularAnnulusMeasure_eq_restrict,angularAnnulusMeasure_eq_restrict]
  apply Measure.restrict_mono
  · exact Set.prod_mono (fun _ h=>h) (Set.Ioc_subset_Ioc hInv hV)
  · exact le_rfl

end
end R324
