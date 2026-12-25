import R136.ActualApertureContinuity
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 2000000

lemma measurable_ball_mass {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (s:ℝ):
    Measurable (fun x:BVSpace d=>μ (ball x s)):=by
  have H:Measurable (fun z:BVSpace d×BVSpace d=>({z:BVSpace d×BVSpace d|dist z.2 z.1< s}).indicator (fun _=>(1:ℝ≥0∞)) z):=
    measurable_const.indicator (measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const)
  have HH:=H.lintegral_prod_right' (ν:=μ)
  convert HH using 1
  funext x
  change μ (ball x s)=∫⁻ y,({z:BVSpace d×BVSpace d|dist z.2 z.1< s}).indicator (fun _=>(1:ℝ≥0∞)) (x,y) ∂μ
  have HI:(fun y=>({z:BVSpace d×BVSpace d|dist z.2 z.1< s}).indicator (fun _=>(1:ℝ≥0∞)) (x,y))=(ball x s).indicator (fun _=>1):=by
    funext y
    by_cases hy:y∈ball x s
    · rw [indicator_of_mem hy,indicator_of_mem (show (x,y)∈{z:BVSpace d×BVSpace d|dist z.2 z.1< s} from hy)]
    · rw [indicator_of_notMem hy,indicator_of_notMem (show (x,y)∉{z:BVSpace d×BVSpace d|dist z.2 z.1< s} from hy)]
  rw [HI,lintegral_indicator measurableSet_ball]
  simp

lemma ae_all_ball_mass_pos {d:ℕ} [Nonempty (Fin d)] (μ:Measure (BVSpace d)) [IsFiniteMeasure μ]:
    ∀ᵐ x ∂μ,∀ s:ℝ,0< s→0<μ (ball x s):=by
  filter_upwards [measure_ratio_eventual_finite μ] with x hx
  intro s hs
  obtain ⟨C,hC,hRatio⟩:=hx
  obtain ⟨n,hn,hsn⟩:=(hRatio.and (fourRadius_tends.eventually (Iio_mem_nhds hs))).exists
  have H:0<μ (closedBall x (fourRadius n)):=by
    by_contra! h
    rw [le_antisymm h (zero_le _),mul_zero] at hn
    exact (measure_closedBall_pos volume x (fourRadius_pos n)).not_le hn
  exact H.trans_le (measure_mono (closedBall_subset_ball hsn))

/-- For every fixed d and aperture, the actual normalized improvement is
positive at almost every strong approximate continuity point in any
measurable set with its measurable exact approximate value. -/
theorem strongApprox_detachment_frequently {d:ℕ} [Nonempty (Fin d)] (α:ℝ) (hα:0<α):
    ∃ η:ℝ,0<η ∧ ∀ (u:BVSpace d→ℝ),Integrable u volume→∀ (G:PolarGradient univ u)
      (S:Set (BVSpace d)),MeasurableSet S→∀ (L:BVSpace d→ℝ),Measurable L→
      (∀ x∈S,strongApproxValue u x (L x))→
      ∀ᵐ x ∂G.mass.restrict S,∃ᶠ k:ℕ in atTop,
        L x+η*(dyadicRadius k/(dyadicRadius k)^d)*(G.mass (ball x (4*dyadicRadius k))).toReal < apertureAvg α u (dyadicRadius k) x :=by
  obtain ⟨η,hη,hNo⟩:=actual_uniform_strongApprox_detachment (d:=d) α hα
  refine ⟨η,hη,?_⟩
  intro u hu G S hS L hL hApprox
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  let P:=fun k (x:BVSpace d)=>apertureAvg α u (dyadicRadius k) x  ≤  L x+η*(dyadicRadius k/(dyadicRadius k)^d)*(G.mass (ball x (4*dyadicRadius k))).toReal
  have hP(k:ℕ):MeasurableSet {x|P k x}:=by
    exact measurableSet_le (apertureAvg_continuous hu α (dyadicRadius_pos k)).measurable
      (hL.add (measurable_const.mul (measurable_ball_mass G.mass (4*dyadicRadius k)).ennreal_toReal))
  let E:=fun m:ℕ=>S∩⋂ k∈Ici m,{x|P k x}
  have hE(m:ℕ):MeasurableSet (E m):=hS.inter (MeasurableSet.biInter (to_countable (Ici m)) fun k _=>hP k)
  have hNull(m:ℕ):G.mass (E m)=0:=by
    by_contra! h
    let C:BadCarrier d α η:=
      {u:=u
       localIntegrable:=hu.locallyIntegrable
       gradient:=G
       E:=E m
       Emeas:=hE m
       Emass:=zero_lt_iff.mpr h
       L:=L
       approx:=fun x hx=>hApprox x hx.1
       k₀:=m
       failure:=by
         intro y hy k hk z hz
         have H:=mem_iInter₂.mp hy.2 k hk
         exact (ballAvg_le_apertureAvg hu α (dyadicRadius_pos k) y z hz).trans H }
    exact hNo.false C
  have hAE(m:ℕ):∀ᵐ x ∂G.mass,x∉E m:=by rw [ae_iff];simpa using hNull m
  filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr hAE),ae_restrict_mem (μ:=G.mass) hS] with x hx hxS
  by_contra h
  have H:∀ᶠ k:ℕ in atTop,P k x:=by
    exact (not_frequently.mp h).mono fun k h=>le_of_not_gt h
  obtain ⟨m,hm⟩:=eventually_atTop.mp H
  apply hx m
  refine ⟨hxS,mem_iInter₂.mpr fun k hk=>hm k hk⟩

/-- Correct EReal limsup, allowing an infinite positive normalized excess. -/
theorem strongApprox_detachment_limsup {d:ℕ} [Nonempty (Fin d)] (α:ℝ) (hα:0<α):
    ∃ η:ℝ,0<η ∧ ∀ (u:BVSpace d→ℝ),Integrable u volume→∀ (G:PolarGradient univ u)
      (S:Set (BVSpace d)),MeasurableSet S→∀ (L:BVSpace d→ℝ),Measurable L→
      (∀ x∈S,strongApproxValue u x (L x))→
      ∀ᵐ x ∂G.mass.restrict S,(η:EReal) ≤ limsup (fun k:ℕ=>
        (((apertureAvg α u (dyadicRadius k) x-L x)/((dyadicRadius k/(dyadicRadius k)^d)*(G.mass (ball x (4*dyadicRadius k))).toReal):ℝ):EReal)) atTop:=by
  obtain ⟨η,hη,H⟩:=strongApprox_detachment_frequently (d:=d) α hα
  refine ⟨η,hη,?_⟩
  intro u hu G S hS L hL hApprox
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  filter_upwards [H u hu G S hS L hL hApprox,ae_restrict_of_ae (ae_all_ball_mass_pos G.mass)] with x hx hPos
  apply le_limsup_of_frequently_le'
  apply hx.mono
  intro k hk
  have hM:0<(G.mass (ball x (4*dyadicRadius k))).toReal:=ENNReal.toReal_pos (hPos _ (mul_pos (by norm_num:0<(4:ℝ)) (dyadicRadius_pos k))).ne' (measure_ne_top _ _)
  have hD:0<(dyadicRadius k/(dyadicRadius k)^d)*(G.mass (ball x (4*dyadicRadius k))).toReal:=mul_pos (div_pos (dyadicRadius_pos _) (pow_pos (dyadicRadius_pos _) _)) hM
  exact_mod_cast (le_div_iff₀ hD).mpr (by linarith)

end
end R136
