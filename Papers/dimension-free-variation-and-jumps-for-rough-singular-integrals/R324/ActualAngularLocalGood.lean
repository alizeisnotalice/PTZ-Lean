import R324.ActualAngularClip
namespace R324
open MeasureTheory Set Filter Finset Complex Real Metric
open scoped ENNReal NNReal Topology Classical BigOperators Interval
noncomputable section
set_option maxHeartbeats 2600000
variable {n:ℕ}

def angularLocalGood (Ω f:Vec (n+2)→ℂ)(x:Vec (n+2)):Prop:=
  ∀u v:ℝ,0<u→Integrable (fun p=>angularAnnulusWeight Ω p*f (x-angularAnnulusShift p)) (angularAnnulusMeasure n u v)

lemma angularAnnulusMeasure_eq_restrict (u v:ℝ):
    angularAnnulusMeasure n u v=((sphereLaw n).prod volume).restrict (Set.univ×ˢSet.Ioc u v):=by
  unfold angularAnnulusMeasure
  simpa only [Measure.restrict_univ] using (Measure.prod_restrict (μ:=sphereLaw n) (ν:=volume) Set.univ (Set.Ioc u v))

theorem actual_angularLocalGood_ae {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hΩ:Integrable Ω (sphereLaw n))(hmf:Measurable f)
    (hF:(∫⁻x,ENNReal.ofReal (‖f x‖^2))<⊤):
    ∀ᵐx:Vec (n+2)∂volume,angularLocalGood Ω f x:=by
  have hAE:∀ᵐx:Vec (n+2)∂volume,∀m:ℕ,Integrable
      (fun p=>angularAnnulusWeight Ω p*f (x-angularAnnulusShift p)) (angularAnnulusMeasure n (1/((m:ℝ)+1)) (m+1)):=by
    rw [ae_all_iff]
    exact fun m=>actual_angularJoint_integrable_ae hmΩ hΩ hmf hF (by positivity)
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

def angularRadialDensity (Ω f:Vec (n+2)→ℂ)(x:Vec (n+2))(r:ℝ):ℂ:=
  ∫θ,angularAnnulusWeight Ω (θ,r)*f (x-angularAnnulusShift (θ,r)) ∂sphereLaw n

lemma angularRadialDensity_integrableOn {Ω f:Vec (n+2)→ℂ}{x:Vec (n+2)}(h:angularLocalGood Ω f x)
    {u v:ℝ}(hu:0<u):IntegrableOn (angularRadialDensity Ω f x) (Set.Ioc u v) volume:=
  (h u v hu).integral_prod_right

lemma angularTruncation_eq_radialDensity {Ω f:Vec (n+2)→ℂ}{x:Vec (n+2)}(h:angularLocalGood Ω f x)
    {u v:ℝ}(hu:0<u):angularTruncation Ω f u v x=∫r in Set.Ioc u v,angularRadialDensity Ω f x r:=by
  rw [angularTruncation_eq_joint x (h u v hu)]
  unfold angularJointConvolution angularAnnulusMeasure
  exact integral_prod_symm _ (h u v hu)

lemma angularRadialDensity_intervalIntegrable {Ω f:Vec (n+2)→ℂ}{x:Vec (n+2)}(h:angularLocalGood Ω f x)
    {u v:ℝ}(hu:0<u)(hv:0<v):IntervalIntegrable (angularRadialDensity Ω f x) volume u v:=by
  rcases le_total u v with hUV|hVU
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hUV]
    exact angularRadialDensity_integrableOn h hu
  · apply IntervalIntegrable.symm
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hVU]
    exact angularRadialDensity_integrableOn h hv

lemma angularSignedTail_eq_primitive {Ω f:Vec (n+2)→ℂ}{x:Vec (n+2)}(h:angularLocalGood Ω f x)
    {r:ℝ}(hr:0<r):angularSignedTail Ω f r x=-(∫t in (1:ℝ)..r,angularRadialDensity Ω f x t):=by
  unfold angularSignedTail
  split_ifs with h1
  · rw [angularTruncation_eq_radialDensity h hr,←intervalIntegral.integral_of_le h1,intervalIntegral.integral_symm]
  · rw [angularTruncation_eq_radialDensity h (by norm_num:0<(1:ℝ)),intervalIntegral.integral_of_le (le_of_not_ge h1)]

lemma angularSignedTail_sub_good {Ω f:Vec (n+2)→ℂ}{x:Vec (n+2)}(h:angularLocalGood Ω f x)
    {u v:ℝ}(hu:0<u)(huv:u≤v):angularSignedTail Ω f u x-angularSignedTail Ω f v x=angularTruncation Ω f u v x:=by
  have hv:=hu.trans_le huv
  rw [angularSignedTail_eq_primitive h hu,angularSignedTail_eq_primitive h hv,angularTruncation_eq_radialDensity h hu,
    ←intervalIntegral.integral_of_le huv,←intervalIntegral.integral_add_adjacent_intervals
      (angularRadialDensity_intervalIntegrable h (by norm_num:0<(1:ℝ)) hu) (angularRadialDensity_intervalIntegrable h hu hv)]
  ring

theorem actual_angularSignedTail_good_continuousOn {Ω f:Vec (n+2)→ℂ}{x:Vec (n+2)}(h:angularLocalGood Ω f x):
    ContinuousOn (fun r:ℝ=>angularSignedTail Ω f r x) (Set.Ioi 0):=by
  intro r hr
  have hr0:0<r:=hr
  let a:=min (1:ℝ) (r/2)
  let b:=max (1:ℝ) (2*r)
  have ha:0<a:=lt_min (by norm_num) (by positivity)
  have hb:0<b:=lt_of_lt_of_le (by norm_num:0<(1:ℝ)) (le_max_left _ _)
  have har:a<r:=(min_le_right _ _).trans_lt (by linarith)
  have hrb:r<b:=(show r<2*r by linarith).trans_le (le_max_right _ _)
  have hab:a≤b:=har.le.trans hrb.le
  have hI:IntervalIntegrable (angularRadialDensity Ω f x) volume a b:=angularRadialDensity_intervalIntegrable h ha hb
  have hOne:(1:ℝ)∈ Set.uIcc a b:=by rw [Set.uIcc_of_le hab];exact ⟨min_le_left _ _,le_max_left _ _⟩
  have hCont:ContinuousOn (fun t=>-(∫s in (1:ℝ)..t,angularRadialDensity Ω f x s)) (Set.Icc a b):=by
    simpa only [Set.uIcc_of_le hab] using (intervalIntegral.continuousOn_primitive_interval' hI hOne).neg
  have hC:ContinuousOn (fun t=>angularSignedTail Ω f t x) (Set.Icc a b):=
    hCont.congr (fun t ht=>angularSignedTail_eq_primitive h (ha.trans_le ht.1))
  exact ((hC r ⟨har.le,hrb.le⟩).continuousAt (Icc_mem_nhds har hrb)).continuousWithinAt

lemma angularSignedTail_measurable {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)(r:ℝ):
    Measurable (fun x=>angularSignedTail Ω f r x):=by
  unfold angularSignedTail
  split_ifs
  · exact angularTruncation_any_measurable hmΩ hmf r 1
  · exact (angularTruncation_any_measurable hmΩ hmf 1 r).neg
end
end R324
