import Caloric.ActualJWInfinityEquilibrium
import Caloric.ActualJWCapacityScaling
import Caloric.ActualJWCapacityWitness
import Caloric.ActualJWInfinityAnchorLaw
import Caloric.ActualJWHarmonicScale
/-! Actual finite energy for the infinity law on any compact carrier
with a true interior disk, without a diameter restriction. Prove
positive capacity by a contracted genuine line segment, use the
verified equilibrium identity on a normalized compact, and transfer
the independently constructed Brownian law via actual far-pole
limits and genuine similarities. Source-only. -/
noncomputable section
open scoped Classical ENNReal NNReal Topology BoundedContinuousFunction
namespace Caloric.Actual
open Set Filter Metric MeasureTheory Complex

theorem jwLogCapacity_mono_actual
    {X:Type*}[MetricSpace X][MeasurableSpace X][BorelSpace X]
    {K L:Set X}(h:K⊆L):jwLogCapacity K≤jwLogCapacity L:=by
  have hE:jwLogMinEnergy L≤jwLogMinEnergy K:=by
    apply le_sInf
    rintro e ⟨μ,hP,hS,rfl⟩
    have hT:μ Lᶜ=0:=le_antisymm ((measure_mono (compl_subset_compl.mpr h)).trans_eq hS) bot_le
    exact sInf_le ⟨μ,hP,hT,rfl⟩
  by_cases hK:jwLogMinEnergy K=∞
  · rw [jwLogCapacity,if_pos hK]
    unfold jwLogCapacity
    split <;> positivity
  · have hL:jwLogMinEnergy L≠∞:=ne_top_of_le_ne_top hK hE
    rw [jwLogCapacity,if_neg hK,jwLogCapacity,if_neg hL]
    exact Real.exp_le_exp.mpr (neg_le_neg (ENNReal.toReal_mono hK hE))

theorem jw_compact_contains_ball_positive_capacity {K:Set ℂ}{s:ℝ}
    (hs:0<s)(hSub:ball (0:ℂ) s⊆K):0<jwLogCapacity K:=by
  let d:=min (s/2) (1/2:ℝ)
  have hd:0<d:=lt_min (by positivity) (by norm_num)
  have hd1:d≤1:=(min_le_right _ _).trans (by norm_num)
  have hdS:d<s:=(min_le_left _ _).trans_lt (by linarith)
  let A:=jwAffineHomeomorph d (0:ℂ) hd.ne'
  have hSeg:(jwSegment 0).Nonempty:=⟨0,⟨0,by norm_num,by simp⟩⟩
  have hCap:jwLogCapacity (A '' jwSegment 0)=d*jwLogCapacity (jwSegment 0):=
    jwLogCapacity_affine_contraction _ (jwSegment_compact 0) hSeg
      (jwSegment_diameter_one 0) d 0 hd hd1
  have hPos:0<jwLogCapacity (A '' jwSegment 0):=by
    rw [hCap];exact mul_pos hd (jwSegment_positive_capacity 0)
  apply hPos.trans_le (jwLogCapacity_mono_actual ?_)
  rintro w ⟨z,⟨t,ht,rfl⟩,rfl⟩
  apply hSub
  rw [mem_ball,dist_zero_right]
  change ‖d•((0+t:ℝ):ℂ)+0‖<s
  rw [add_zero,zero_add,norm_smul,Real.norm_eq_abs,abs_of_pos hd,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact (mul_le_mul_of_nonneg_left ht.2 hd.le).trans_lt (by simpa using hdS)

theorem jwLogEnergy_affine_expansion_finite
    {V:Type*}[NormedAddCommGroup V][NormedSpace ℝ V]
    [MeasurableSpace V][BorelSpace V][SecondCountableTopology V]
    (a:ℝ)(b:V)(ha:1≤a)(μ:Measure V)[IsFiniteMeasure μ]
    (hFin:jwLogEnergy μ≠∞):
    jwLogEnergy (Measure.map (jwAffineHomeomorph a b (by linarith)) μ)≠∞:=by
  have hp:0<a:=by linarith
  let A:=jwAffineHomeomorph a b hp.ne'
  have hF:Measurable A:=A.continuous.measurable
  have hK:∀x y:V,jwLogKernel (A x) (A y)≤jwLogKernel x y:=by
    intro x y
    by_cases h:x=y
    · subst y;simp [jwLogKernel]
    · have hNe:A x≠A y:=fun he=>h (A.injective he)
      unfold jwLogKernel
      rw [if_neg hNe,if_neg h,jwAffineHomeomorph_dist a b hp]
      apply ENNReal.ofReal_le_ofReal
      apply max_le_max_left
      apply neg_le_neg
      exact Real.log_le_log (dist_pos.mpr h)
        (by nlinarith [mul_nonneg (sub_nonneg.mpr ha) (dist_nonneg : 0≤dist x y)])
  have hEnergy:jwLogEnergy (Measure.map A μ)≤jwLogEnergy μ:=by
    rw [jwLogEnergy_prod,jwLogEnergy_prod,Measure.map_prod_map _ _ hF hF,
      lintegral_map jwLogKernel_joint_measurable (hF.prodMap hF)]
    exact lintegral_mono (fun p=>hK p.1 p.2)
  exact ne_top_of_le_ne_top hFin hEnergy

theorem jw_complexExit_affine_positive {D:Set ℂ}
    (hD:IsOpen D)(a z:ℂ){r:ℝ}(hr:0<r):
    Measure.map (fun w:ℂ=>a+r•w)
      (jwComplexExit ((fun w:ℂ=>a+r•w) ⁻¹' D) z)=
        jwComplexExit D (a+r•z):=by
  let F:ℂ→ℂ:=fun w=>a+r•w
  let G:Spatial 2→Spatial 2:=fun x=>diskCoordinate.symm a+r•x
  let U:=diskCoordinate ⁻¹' D
  have hU:IsOpen U:=hD.preimage diskCoordinate.continuous
  have hF:Continuous F:=by dsimp [F];fun_prop
  have hG:Continuous G:=by dsimp [G];fun_prop
  have hComp:F∘diskCoordinate=diskCoordinate∘G:=by
    funext x;simp [F,G]
  have hPre:diskCoordinate ⁻¹' (F ⁻¹' D)=G ⁻¹' U:=by
    rw [←preimage_comp,hComp,preimage_comp]
  have hP:=jw_harmonicMeasure_affine_positive hU (diskCoordinate.symm a)
    (diskCoordinate.symm z) hr
  have hPoint:diskCoordinate.symm a+r•diskCoordinate.symm z=
      diskCoordinate.symm (F z):=by
    change _=diskCoordinate.symm (a+r•z)
    rw [map_add,map_smul]
  change Measure.map F (Measure.map diskCoordinate
    (harmonicMeasure (diskCoordinate ⁻¹' (F ⁻¹' D)) (diskCoordinate.symm z)))=
      Measure.map diskCoordinate (harmonicMeasure U (diskCoordinate.symm (F z)))
  rw [hPre,Measure.map_map hF.measurable diskCoordinate.continuous.measurable,
    hComp,←Measure.map_map diskCoordinate.continuous.measurable hG.measurable,
    hP,hPoint]

theorem jwInfinityLawAt_affine_positive {K:Set ℂ}(hK:IsCompact K)
    {a:ℂ}{s r:ℝ}(hs:0<s)(hr:0<r)(hInner:ball a s⊆K):
    let F:=fun w:ℂ=>a+r•w
    let L:=F ⁻¹' K
    jwInfinityLawAt K a=Measure.map F (jwInfinityChartLaw L):=by
  let F:ℂ→ℂ:=fun w=>a+r•w
  let L:=F ⁻¹' K
  let A:=jwAffineHomeomorph r a hr.ne'
  have hF:Continuous F:=by dsimp [F];fun_prop
  have hL:IsCompact L:=by
    have he:L=A.symm '' K:=by
      ext x
      constructor
      · intro hx
        have he:F x=A x:=by simp [F,A,add_comm]
        change F x∈K at hx
        exact ⟨A x,he ▸ hx,A.symm_apply_apply x⟩
      · rintro ⟨w,hw,rfl⟩
        change F (A.symm w)∈K
        have he:F (A.symm w)=A (A.symm w):=by
          change a+r•A.symm w=r•A.symm w+a
          exact add_comm _ _
        rwa [he,A.apply_symm_apply]
    rw [he];exact hK.image A.symm.continuous
  have hLS:ball (0:ℂ) (s/r)⊆L:=by
    intro x hx
    apply hInner
    rw [mem_ball,dist_eq_norm]
    change ‖a+r•x-a‖<s
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    rw [mem_ball,dist_zero_right] at hx
    have h:‖x‖*r<s:=(lt_div_iff₀ hr).mp hx
    simpa [mul_comm] using h
  let z:ℕ→ℂ:=fun j=>(j:ℂ)
  have hz:Tendsto (fun j=>‖z j‖) atTop atTop:=by
    simpa [z] using (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hFz:Tendsto (fun j=>‖F (z j)‖) atTop atTop:=by
    have H₀:Tendsto (fun j=>r*‖z j‖) atTop atTop:=Tendsto.const_mul_atTop hr hz
    have H:Tendsto (fun j=>r*‖z j‖-‖a‖) atTop atTop:=by
      apply Filter.tendsto_atTop.2
      intro b
      filter_upwards [(Filter.tendsto_atTop.1 H₀) (b+‖a‖)] with j hj
      linarith
    apply tendsto_atTop_mono (fun j=>?_) H
    have hN:‖r•z j‖≤‖F (z j)‖+‖a‖:=by
      have h:=norm_add_le (F (z j)) (-a)
      have he:F (z j)+(-a)=r•z j:=by unfold F; abel
      rw [he,norm_neg] at h
      exact h
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr] at hN
    linarith
  haveI:IsFiniteMeasure (jwInfinityLawAt K a):=by
    letI:=jwInfinityLawAt_probability hK hs hInner
    infer_instance
  haveI:IsProbabilityMeasure (jwInfinityChartLaw L):=
    jwInfinityChartLaw_probability (jwInfinityChart_open_compact hL)
      (jwInfinityChart_bounded_of_inner_ball (div_pos hs hr) hLS)
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let g:ℂ→ᵇℝ:=f.compContinuous ⟨F,hF⟩
  have h1:=jwInfinityLawAt_far_test_tendsto hK hs hInner (F∘z) hFz f
  have h2:=jwInfinityLaw_far_test_tendsto hL (div_pos hs hr) hLS z hz g
  have hEq(j:ℕ):(∫w,f w∂jwComplexExit Kᶜ (F (z j)))=
      ∫w,g w∂jwComplexExit Lᶜ (z j):=by
    have h:=jw_complexExit_affine_positive hK.isClosed.isOpen_compl a (z j) hr
    change Measure.map F (jwComplexExit (F ⁻¹' Kᶜ) (z j))=_
      at h
    rw [preimage_compl] at h
    rw [←h,MeasureTheory.integral_map hF.measurable.aemeasurable
      f.continuous.measurable.aestronglyMeasurable]
    rfl
  have hTarget:(∫w,f w∂Measure.map F (jwInfinityChartLaw L))=
      ∫w,g w∂jwInfinityChartLaw L:=by
    rw [MeasureTheory.integral_map hF.measurable.aemeasurable
      f.continuous.measurable.aestronglyMeasurable]
    rfl
  rw [hTarget]
  exact tendsto_nhds_unique h1 (by simpa only [Function.comp_apply,←hEq] using h2)

theorem jwInfinityLawAt_finite_energy {K:Set ℂ}(hK:IsCompact K)
    {a:ℂ}{s:ℝ}(hs:0<s)(hInner:ball a s⊆K):
    jwLogEnergy (jwInfinityLawAt K a)≠∞:=by
  obtain ⟨R,hR⟩:=(Metric.isBounded_iff_subset_ball a).mp hK.isBounded
  let r:=max 1 (4*R+1)
  have hr1:1≤r:=le_max_left _ _
  have hr:0<r:=by linarith
  let F:=fun w:ℂ=>a+r•w
  let L:=F ⁻¹' K
  let A:=jwAffineHomeomorph r a hr.ne'
  have hL:IsCompact L:=by
    have he:L=A.symm '' K:=by
      ext x
      constructor
      · intro hx
        have he:F x=A x:=by simp [F,A,add_comm]
        change F x∈K at hx
        exact ⟨A x,he ▸ hx,A.symm_apply_apply x⟩
      · rintro ⟨w,hw,rfl⟩
        change F (A.symm w)∈K
        have he:F (A.symm w)=A (A.symm w):=by
          change a+r•A.symm w=r•A.symm w+a
          exact add_comm _ _
        rwa [he,A.apply_symm_apply]
    rw [he];exact hK.image A.symm.continuous
  have hLS:ball (0:ℂ) (s/r)⊆L:=by
    intro x hx
    apply hInner
    rw [mem_ball,dist_eq_norm]
    change ‖a+r•x-a‖<s
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    rw [mem_ball,dist_zero_right] at hx
    simpa [mul_comm] using (lt_div_iff₀ hr).mp hx
  have hRr:4*R<r:=(lt_add_one _).trans_le (le_max_right _ _)
  have hNorm:∀x∈L,‖x‖≤1/4:=by
    intro x hx
    have h:=hR hx
    rw [mem_ball,dist_eq_norm] at h
    change ‖a+r•x-a‖<R at h
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr] at h
    by_contra! hh
    have hi:=mul_lt_mul_of_pos_left hh hr
    nlinarith
  have hDiam:∀x∈L,∀y∈L,dist x y≤1:=by
    intro x hx y hy
    rw [dist_eq_norm]
    linarith [norm_sub_le x y,hNorm x hx,hNorm y hy]
  have hCap:=jw_compact_contains_ball_positive_capacity (div_pos hs hr) hLS
  have hNe:L.Nonempty:=⟨0,hLS (mem_ball_self (div_pos hs hr))⟩
  have hB:=jwInfinityChart_bounded_of_inner_ball (div_pos hs hr) hLS
  obtain ⟨hP,hSupp,hE,hFin⟩:=jw_actual_infinity_harmonic_equilibrium hL hNe hCap hB hDiam
  letI:=hP
  have hMap:=jwInfinityLawAt_affine_positive hK hs hr hInner
  change jwInfinityLawAt K a=Measure.map F (jwInfinityChartLaw L) at hMap
  rw [hMap]
  have he:F=(A:ℂ→ℂ):=by funext x;simp [F,A,add_comm]
  rw [he]
  exact jwLogEnergy_affine_expansion_finite r a hr1 _ hFin

#print axioms jw_compact_contains_ball_positive_capacity
#print axioms jwLogEnergy_affine_expansion_finite
#print axioms jw_complexExit_affine_positive
#print axioms jwInfinityLawAt_affine_positive
#print axioms jwInfinityLawAt_finite_energy
end Caloric.Actual
