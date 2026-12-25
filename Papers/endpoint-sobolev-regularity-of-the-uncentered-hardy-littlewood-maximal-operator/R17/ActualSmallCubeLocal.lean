import R17.ActualSmallCubeCutoff
namespace R17
open MeasureTheory Set Metric Real Filter R136
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {d:ℕ}[Nonempty (Fin d)]

/-- If the radius does not exceed r/(1+α), every ball sampled
from an interior point of Q(c,r) stays inside 2Q. -/
lemma smallBand_cube_sample_subset {c x:X d}{r t α:ℝ}(hα:0≤α)
    (ht:(1+α)*t≤r)(hx:x∈openCube c r)
    {z:ℝ×X d}(hz:z∈bandParam (Ioc 0 t) α):
    ball (x-z.1 • z.2) z.1⊆closedCube c (2*r):=by
  intro y hy
  have hs:0<z.1:=hz.1.1
  have hs':z.1≤t:=hz.1.2
  have hb:‖z.2‖≤α:=by simpa [mem_closedBall,dist_zero_right] using hz.2
  have hc:dist (x-z.1 • z.2) x≤α*z.1:=by
    rw [dist_eq_norm,show x-z.1 • z.2-x=-(z.1 • z.2) by abel,norm_neg,norm_smul,Real.norm_of_nonneg hs.le,mul_comm]
    exact mul_le_mul_of_nonneg_right hb hs.le
  intro i
  have h1:‖y-(x-z.1 • z.2)‖<z.1:=by simpa only [dist_eq_norm] using hy
  have h2:‖(x-z.1 • z.2)-x‖≤α*z.1:=by simpa only [dist_eq_norm] using hc
  have h3:|y i-(x-z.1 • z.2) i|≤‖y-(x-z.1 • z.2)‖:=by
    simpa [PiLp.sub_apply,Real.norm_eq_abs] using PiLp.norm_apply_le (y-(x-z.1 • z.2)) i
  have h4:|(x-z.1 • z.2) i-x i|≤‖(x-z.1 • z.2)-x‖:=by
    simpa [PiLp.sub_apply,Real.norm_eq_abs,abs_mul] using PiLp.norm_apply_le ((x-z.1 • z.2)-x) i
  have h5:=hx i
  have H:=abs_add_le (y i-(x-z.1 • z.2) i) ((x-z.1 • z.2) i-x i+(x i-c i))
  have HH:=abs_add_le ((x-z.1 • z.2) i-x i) (x i-c i)
  rw [show y i-(x-z.1 • z.2) i+((x-z.1 • z.2) i-x i+(x i-c i))=y i-c i by ring] at H
  have h6:(1+α)*z.1≤(1+α)*t:=mul_le_mul_of_nonneg_left hs' (by linarith)
  linarith

/-- Local signed suprema agree up to the subtracted mean, whenever their
true absolute maximal functions are finite. All allowed balls are kept. -/
theorem actual_smallBand_cube_cutoff_eq {g:X d→ℝ}(hg:Integrable g volume)
    (c:X d){r t α:ℝ}(hr:0<r)(ht:0<t)(hα:0≤α)(htr:(1+α)*t≤r)
    (m:ℝ):
    let w:=fun x=>cubeCutoff c r x*(g x-m)
    ∀ᵐ x ∂(volume:Measure (X d)).restrict (openCube c r),
      signedBand (Ioc 0 t) α g x-signedBand (Ioc 0 t) α w x=m:=by
  let v:=fun x=>g x-m
  let φ:=cubeCutoff c r
  let w:=fun x=>φ x*v x
  let I:=Ioc (0:ℝ) t
  have hv:LocallyIntegrable v volume:=datum_sub_const_locallyIntegrable hg.locallyIntegrable m
  have hw:Integrable w volume:=compact_cutoff_integrable hv (cubeCutoff_smooth c r).continuous
    (cubeCutoff_compact c hr)
  have hFinite(q:X d→ℝ)(hq:Integrable q volume):
      ∀ᵐ x ∂volume,R136.posMax α (fun y=>ENNReal.ofReal |q y|) x≠⊤:=
    R136.apertureMax_ae_finite (by
      have H:0<d:=Fintype.card_pos_iff.mpr (inferInstance:Nonempty (Fin d)) |>.trans_eq (Fintype.card_fin d)
      omega) hα _ (by
        rw [←ofReal_integral_eq_lintegral_ofReal hq.abs (Eventually.of_forall fun _=>abs_nonneg _)]
        exact ENNReal.ofReal_ne_top)
  filter_upwards [ae_restrict_mem (μ:=volume) (openCube_measurable c r),
    ae_restrict_of_ae (hFinite g hg),ae_restrict_of_ae (hFinite w hw)] with x hx hMg hMw
  have hV(z:ℝ×X d)(hz:z∈bandParam I α):bandValue g x z=bandValue w x z+m:=by
    have hs:0<z.1:=hz.1.1
    unfold bandValue
    rw [unitAvg_eq_ballAvg _ _ hs,unitAvg_eq_ballAvg _ _ hs]
    have he:R136.ballAvg w (x-z.1 • z.2) z.1=R136.ballAvg v (x-z.1 • z.2) z.1:=by
      unfold R136.ballAvg
      congr 1
      apply setIntegral_congr_fun measurableSet_ball
      intro y hy
      unfold w φ
      rw [cubeCutoff_one c hr (smallBand_cube_sample_subset hα htr hx hz hy),one_mul]
    rw [he,ballAvg_sub_const hg.locallyIntegrable _ hs m]
    ring
  have hB(q:X d→ℝ)(hq:Integrable q volume)(hMq:R136.posMax α (fun y=>ENNReal.ofReal |q y|) x≠⊤):
      BddAbove (bandValue q x '' bandParam I α):=by
    refine ⟨maxReal α (fun y=>|q y|) x,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact (abs_le.mp (signed_bandValue_abs_le_posMax hq (fun r hr=>hr.1) x hz hMq)).2
  have hIn:I.Nonempty:=⟨t,ht,le_rfl⟩
  have hSup: signedBand I α g x=signedBand I α w x+m:=by
    unfold signedBand
    apply le_antisymm
    · apply csSup_le ((bandParam_nonempty (d:=d) hIn hα).image _)
      rintro _ ⟨z,hz,rfl⟩
      rw [hV z hz]
      exact add_le_add_right (le_csSup (hB w hw hMw) ⟨z,hz,rfl⟩) m
    · apply (le_sub_iff_add_le).mp
      apply csSup_le ((bandParam_nonempty (d:=d) hIn hα).image _)
      rintro _ ⟨z,hz,rfl⟩
      apply (le_sub_iff_add_le).mpr
      rw [←hV z hz]
      exact le_csSup (hB g hg hMg) ⟨z,hz,rfl⟩
  linarith

/-- True localized ball estimate for every sufficiently small cutoff t.
The coefficient is uniform in t, the ball and the datum. The outer
cube is exactly 3Q, so this is not a global mass estimate. -/
theorem actual_smallBand_cube_local_BV (hd:2≤d)(a A:ℝ)(ha:0<a)(hA:a≤A):
    ∃C:ℝ,0<C ∧∀α:ℝ,a≤α→α≤A→∀t:ℝ,0<t→∀g:X d→ℝ,Integrable g volume→
    ∀G:PolarGradient univ g,∀K:PolarGradient univ (signedBand (Ioc 0 t) α g),
    ∀c:X d,∀r:ℝ,0<r→(1+A)*t≤r→
      K.mass (openCube c r)≤ENNReal.ofReal C*G.mass (openCube c (3*r)):=by
  obtain ⟨C,hC,HC⟩:=actual_signed_halfBands_BV d hd a A ha hA
  let D:=3*(d:ℝ)*(1+annularCutoffC*11*(d:ℝ)^2*2^d)
  have hCut:=annularCutoffC_pos
  have hD:0<D:=by unfold D;positivity
  refine ⟨C*D,mul_pos hC hD,?_⟩
  intro α haα hαA t ht g hg G K c r hr htr
  have hα:0≤α:=ha.le.trans haα
  obtain ⟨hUloc,U,hU⟩:=HC α haα hαA t ht g hg G _ (Or.inl rfl)
  have hUeq:K.mass=U.mass:=polarGradient_mass_unique K U
  let m:=realCubeMean g c ((11/4)*r)
  let w:=fun x=>cubeCutoff c r x*(g x-m)
  obtain ⟨hw,W,hW⟩:=actual_mean_cube_cutoff_budget hg.locallyIntegrable G c hr
  obtain ⟨hVloc,V,hV⟩:=HC α haα hαA t ht w hw W _ (Or.inl rfl)
  have htr':(1+α)*t≤r:= (mul_le_mul_of_nonneg_right (by linarith:1+α≤1+A) ht.le).trans htr
  have he:=actual_smallBand_cube_cutoff_eq hg c hr ht hα htr' m
  have hMass:=actualBV_mass_eq_on_open_const_difference hUloc hVloc K V (openCube_isOpen c r) he
  have hM:K.mass (openCube c r)=V.mass (openCube c r):=by
    simpa only [Measure.restrict_apply_univ] using congrArg (fun μ:Measure (X d)=>μ univ) hMass
  calc
    _=V.mass (openCube c r):=hM
    _≤V.mass univ:=measure_mono (subset_univ _)
    _≤ENNReal.ofReal C*W.mass univ:=hV
    _≤ENNReal.ofReal C*(ENNReal.ofReal D*G.mass (openCube c (3*r))):=mul_le_mul_left' hW _
    _=_:=by rw [←mul_assoc,←ENNReal.ofReal_mul hC.le]

/-- Exact source small-radius threshold and triple-cube variation.
Here openCube c r has side length 2r, so the upper-radius hypothesis is
t≤c₀ℓ(Q), c₀=(4 max(1,A))⁻¹, with no dimension-dependent shrinkage. -/
theorem actual_smallBand_source_local_BV (hd:2≤d)(a A:ℝ)(ha:0<a)(hA:a≤A):
    ∃C:ℝ,0<C ∧∀α:ℝ,a≤α→α≤A→∀t:ℝ,0<t→∀g:X d→ℝ,Integrable g volume→
    ∀G:PolarGradient univ g,∀K:PolarGradient univ (signedBand (Ioc 0 t) α g),
    ∀c:X d,∀r:ℝ,0<r→t≤(4*max 1 A)⁻¹*(2*r)→
      K.mass (openCube c r)≤ENNReal.ofReal C*G.mass (openCube c (3*r)):=by
  obtain ⟨C,hC,H⟩:=actual_smallBand_cube_local_BV hd a A ha hA
  refine ⟨C,hC,?_⟩
  intro α hα hαA t ht g hg G K c r hr htr
  apply H α hα hαA t ht g hg G K c r hr
  have hM:0< max 1 A:=lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h1:(1+A)*t≤2*max 1 A*t:=mul_le_mul_of_nonneg_right (by linarith [le_max_left (1:ℝ) A,le_max_right (1:ℝ) A]) ht.le
  have h2:4*max 1 A*t≤2*r:=by
    have HH:=mul_le_mul_of_nonneg_left htr (show 0≤4*max 1 A by positivity)
    convert HH using 1
    field_simp
  linarith
end
end R17
