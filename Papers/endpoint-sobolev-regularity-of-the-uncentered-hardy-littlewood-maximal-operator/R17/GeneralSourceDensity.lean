import R17.GeneralEndpoint
namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {d:ℕ} [Nonempty (Fin d)] {B:ℝ}

/-- Source averaging densities are only specified up to Lebesgue null
sets. A bounded, supported measurable representative is constructed;
every literal average is unchanged, including signed inputs. -/
theorem general_density_of_ae {κ:X d→ℝ} (hκ:Integrable κ volume)
    (hn:∀ᵐz∂volume,0≤κ z) (hb:∀ᵐz∂volume,κ z≤B)
    (hS:∀ᵐz∂volume,z∉closedBall (0:X d) 1→κ z=0)
    (hm:(∫z,κ z ∂volume)=1) (hB:0≤B):
    ∃k:GeneralDensity d B,k.density=ᵐ[(volume:Measure (X d))]κ:=by
  let f:=hκ.1.mk κ
  have hmf:Measurable f:=hκ.1.stronglyMeasurable_mk.measurable
  let D:= (closedBall (0:X d) 1).indicator (fun z=>min B (max 0 (f z)))
  have hD:Measurable D:=(measurable_const.min (measurable_const.max hmf)).indicator measurableSet_closedBall
  have hDn:∀z,0≤D z:=fun z=>indicator_nonneg (fun y _=>le_min hB (le_max_left _ _)) z
  have hDb(z:X d):D z≤B:=by
    by_cases hz:z∈closedBall (0:X d) 1
    · unfold D;rw [indicator_of_mem hz];exact min_le_left _ _
    · unfold D;rw [indicator_of_notMem hz];exact hB
  have he:D=ᵐ[(volume:Measure (X d))]κ:=by
    filter_upwards [hκ.1.ae_eq_mk,hn,hb,hS] with z hz hzn hzb hs
    change κ z=f z at hz
    by_cases h:z∈closedBall (0:X d) 1
    · unfold D;rw [indicator_of_mem h,←hz,max_eq_right hzn,min_eq_right hzb]
    · unfold D;rw [indicator_of_notMem h,hs h]
  have hi:Integrable D volume:=hκ.congr he.symm
  have hd:(∫z,D z ∂volume)=1:=(integral_congr_ae he).trans hm
  have hs:Function.support D⊆closedBall (0:X d) 1:=fun z hz=>not_not.mp (fun hn=>hz (indicator_of_notMem hn _))
  exact ⟨⟨D,hD,hDn,hDb,hi,hd,hs⟩,he⟩

lemma source_density_actual_average (k:GeneralDensity d B) {κ:X d→ℝ}
    (he:k.density=ᵐ[(volume:Measure (X d))]κ)
    (g:X d→ℝ) (c:X d) (r:ℝ):
    kernelAvg k g c r=∫u,g (c+r • u)*κ u ∂volume:=by
  unfold kernelAvg
  rw [densityLaw_integral]
  apply integral_congr_ae
  filter_upwards [he] with u hu
  rw [hu,mul_comm]

end
end R17
