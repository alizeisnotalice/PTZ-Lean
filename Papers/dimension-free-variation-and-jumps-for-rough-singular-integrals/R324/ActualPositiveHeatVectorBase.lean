import R324.ActualGaussianDensityReceiver
import R324.ActualHeatMaxLp
namespace R324
open MeasureTheory Set Filter Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3200000
lemma positiveHeat_bound (t:ℝ≥0){F:Plane→ℝ≥0∞}{B:ℝ≥0∞}(hB:∀x,F x≤B)(x:Plane):positiveHeat t F x≤B:=by
  unfold positiveHeat
  exact (lintegral_mono (fun z=>hB _)).trans_eq (by simp)
lemma positiveHeat_square (t:ℝ≥0){F:Plane→ℝ≥0∞}(hmF:Measurable F)(x:Plane):
    (positiveHeat t F x)^2≤positiveHeat t (fun y=>F y^2) x:=by
  unfold positiveHeat
  have h:=lintegral_prob_power_le (planeGaussian t) (fun z=>F (x-z)) (hmF.comp (measurable_const.sub measurable_id)) (m:=2) (by norm_num)
  simpa only [show (2:ℝ)=((2:ℕ):ℝ) by norm_num,ENNReal.rpow_natCast] using h
lemma positiveHeat_pair (t:ℝ≥0){F h:Plane→ℝ≥0∞}(hmF:Measurable F)(hmh:Measurable h):
    (∫⁻x,positiveHeat t F x*h x)=∫⁻x,F x*positiveHeat t h x:=by
  let ν:=planeGaussian t
  let A:Plane×Plane→ℝ≥0∞:=fun p=>F (p.1-p.2)*h p.1
  let B:Plane×Plane→ℝ≥0∞:=fun p=>F p.1*h (p.1+p.2)
  have hmA:Measurable A:=(hmF.comp (measurable_fst.sub measurable_snd)).mul (hmh.comp measurable_fst)
  have hmB:Measurable B:=(hmF.comp measurable_fst).mul (hmh.comp (measurable_fst.add measurable_snd))
  calc
    _=∫⁻p,A p ∂volume.prod ν:=by
      rw [lintegral_prod _ hmA.aemeasurable]
      apply lintegral_congr
      intro x
      unfold positiveHeat A
      have hMe:Measurable (fun p:Plane=>F (x-p)):=hmF.comp (measurable_const.sub measurable_id)
      exact (lintegral_mul_const _ hMe).symm
    _=∫⁻p,B p ∂volume.prod ν:=by
      rw [lintegral_prod_symm _ hmA.aemeasurable,lintegral_prod_symm _ hmB.aemeasurable]
      apply lintegral_congr
      intro p
      have hM:=measurePreserving_add_right (volume:Measure Plane) p
      have hMe:Measurable (fun x:Plane=>A (x,p)):=hmA.comp (measurable_id.prodMk measurable_const)
      have hEq:=hM.lintegral_comp hMe
      simp only [A,B,add_sub_cancel_right] at hEq
      exact hEq.symm
    _=_:=by
      rw [lintegral_prod _ hmB.aemeasurable]
      apply lintegral_congr
      intro x
      unfold B
      have hMe:Measurable (fun p:Plane=>h (x+p)):=hmh.comp (measurable_const.add measurable_id)
      change (∫⁻p,F x*h (x+p) ∂ν)=F x*positiveHeat t h x
      rw [lintegral_const_mul _ hMe]
      congr 1
      unfold positiveHeat
      conv_lhs=>rw [show ν=Measure.map (fun y:Plane=>-y) ν from (planeGaussian_symmetric t).symm]
      rw [lintegral_map hMe continuous_neg.measurable]
      simp_rw [←sub_eq_add_neg]
      rfl
lemma positiveHeat_mass (t:ℝ≥0){F:Plane→ℝ≥0∞}(hm:Measurable F):
    (∫⁻x,positiveHeat t F x)=∫⁻x,F x:=by
  have h:=positiveHeat_pair t hm (h:=fun _=>1) measurable_const
  simpa [positiveHeat] using h
lemma positiveHeat_real_eq (t:ℝ≥0){h:Plane→ℝ}(hm:Measurable h)(h0:∀x,0≤h x){M:ℝ}(hM:∀x,h x≤M)(x:Plane):
    positiveHeat t (fun y=>ENNReal.ofReal (h y)) x=ENNReal.ofReal (heatReal t h x):=by
  have hI:Integrable (fun z:Plane=>h (x-z)) (planeGaussian t):=by
    apply (integrable_const M).mono' (hm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    exact Eventually.of_forall fun z=>by change ‖h (x-z)‖≤M;rw [Real.norm_of_nonneg (h0 _)];exact hM _
  exact (ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _=>h0 _)).symm

def positiveHeatMax {N:ℕ}(t:Time N→ℝ≥0)(h:Plane→ℝ)(x:Plane):ℝ≥0∞:=
  Finset.univ.sup (fun i=>positiveHeat (t i) (fun y=>ENNReal.ofReal (h y)) x)
lemma positiveHeatMax_measurable {N:ℕ}(t:Time N→ℝ≥0){h:Plane→ℝ}(hm:Measurable h):Measurable (positiveHeatMax t h):=by
  unfold positiveHeatMax
  have hS:∀S:Finset (Time N),Measurable (fun x=>S.sup (fun i=>positiveHeat (t i) (fun y=>ENNReal.ofReal (h y)) x)):=by
    intro S
    induction S using Finset.induction_on with
    | empty=>simpa using (measurable_const:Measurable (fun _:Plane=>(0:ℝ≥0∞)))
    | @insert i S hi ih=>
      simp_rw [Finset.sup_insert]
      exact (positiveHeat_measurable (t i) hm.ennreal_ofReal).max ih
  exact hS _
lemma actual_positiveHeatMax_Lp {N:ℕ}(t:Time N→ℝ≥0)(ht:Monotone t)
    {h:Plane→ℝ}(hm:Measurable h)(hi:Integrable h)(h0:∀x,0≤h x){M p:ℝ}(hM:∀x,h x≤M)(hp:1<p):
    (∫⁻x,(positiveHeatMax t h x)^p)≤heatMaxLpC p*(∫⁻x,ENNReal.ofReal ((h x)^p)):=by
  have hh:=actual_heatReal_monotone_max_Lp t ht hm hi (fun x=>by rw [abs_of_nonneg (h0 x)];exact hM x) hp
  have he:∀x,(positiveHeatMax t h x)^p≤finiteMaxPower (fun i=>heatReal (t i) h x) p:=by
    intro x
    unfold positiveHeatMax finiteMaxPower
    have hne:(Finset.univ:Finset (Time N)).Nonempty:=Finset.univ_nonempty
    obtain ⟨i,hi,hI⟩:=Finset.exists_mem_eq_sup' hne (fun i=>positiveHeat (t i) (fun y=>ENNReal.ofReal (h y)) x)
    rw [←Finset.sup'_eq_sup hne,hI,positiveHeat_real_eq _ hm h0 hM]
    have hN:0≤heatReal (t i) h x:=integral_nonneg (fun y=>h0 _)
    rw [ENNReal.ofReal_rpow_of_nonneg hN (by linarith)]
    rw [←Real.norm_of_nonneg hN]
    exact Finset.le_sup (f:=fun i=>ENNReal.ofReal (‖heatReal (t i) h x‖^p)) hi
  refine (lintegral_mono he).trans (hh.trans_eq ?_)
  congr 1
  apply lintegral_congr
  intro x
  rw [abs_of_nonneg (h0 x)]
end
end R324
