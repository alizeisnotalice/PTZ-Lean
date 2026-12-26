import R193.ActualLocalizedSmoothing

/-! True log-concave polynomial tail, all degrees and arbitrary real Banach
targets. The geometric needle step uses actual line localization and compact
tent convolution; strict threshold slack preserves the two receiver masses. -/
namespace R193.Actual
open Set MeasureTheory Filter Topology
open scoped ENNReal Pointwise
noncomputable section
set_option maxHeartbeats 6000000

theorem vpLine_continuous {n : ℕ} (m v : RealCoords n) : Continuous (vpLine m v) :=
  continuous_pi (fun i=>by unfold vpLine; fun_prop)

theorem actual_realDilation_sublevel_exclusion {n k : ℕ} (hk : 1≤k)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P : VectorPolynomial n V} (hP : vpDegreeLE P k) (m v : RealCoords n)
    {F : Set ℝ} (hF : IsCompact F) {u d : ℝ} (hu : 0≤u) (hd : 1<d)
    (hsmall : ∀ t∈F,vpSize P (vpLine m v t)≤u) :
    {x | u*(chebT k).eval d<vpSize P (vpLine m v x)}⊆(realDilation F ((1+d)/2))ᶜ := by
  intro x hx
  rintro ⟨l,r,hlr,hxl,hfrac⟩
  let S := {z | vpSize P (vpLine m v z)≤u}
  let T := (1+d)/2
  have hT : 0<T := by dsimp [T]; linarith
  have hS : IsClosed S := isClosed_le ((vpEval_continuous P).norm.comp (vpLine_continuous m v)) continuous_const
  have hvol : volume.real (F∩Icc l r)≤volume.real (Icc l r∩S) :=
    measureReal_mono (fun x hx=>⟨hx.2,hsmall x hx.1⟩)
      (isCompact_Icc.inter_right hS).measure_ne_top
  have hfrac' : (r-l)/T≤volume.real (Icc l r∩S) := by
    apply (div_le_iff₀ hT).2
    have H := mul_le_mul_of_nonneg_left hvol hT.le
    change r-l<T*volume.real (F∩Icc l r) at hfrac
    linarith
  have H := actual_Remez_vector_sublevel_line (by omega : 0<k) hP m v hlr
    (by dsimp [T]; linarith : 1≤T) hu hxl hfrac'
  rw [show 2*T-1=d by dsimp [T]; ring] at H
  exact not_le_of_gt hx H

namespace CompactProbability
variable {n : ℕ} {K : Set (RealCoords n)} [CompactSpace K]

theorem polynomial_line_supported_closed_mass {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Λ : State K) (hΛ : LogConcaveMeasure (ambientLaw Λ)) (hK : IsCompact K)
    {P : VectorPolynomial n V} {k : ℕ} (hk : 1≤k) (hP : vpDegreeLE P k)
    {u d : ℝ} (hu : 0≤u) (hd : 1<d)
    {F E : Set (RealCoords n)} (hF : IsClosed F) (hE : IsClosed E)
    (hsmall : ∀ x∈F, vpSize P x≤u) (hlarge : ∀ x∈E, u*(chebT k).eval d<vpSize P x)
    (m v : RealCoords n) (hline : ∀ᵐ x : K ∂law Λ, ∃ t : ℝ, x.val=m+t•v) :
    (ambientLaw Λ).real E≤(1-(ambientLaw Λ).real F)^((1+d)/2) := by
  let μ := ambientLaw Λ
  let C := (chebT k).eval d
  let T := (1+d)/2
  have hT : 1<T := by dsimp [T]; linarith
  have hC : 1<C := by
    have H := chebT_strictMonoOn hk (show (1:ℝ)∈Ici 1 from mem_Ici.mpr le_rfl)
      (show d∈Ici 1 from mem_Ici.mpr hd.le) hd
    change (chebT k).eval 1<(chebT k).eval d at H
    rw [chebT_eval_one] at H
    exact H
  have hCpos : 0<C := by linarith
  have hpow : 0≤(1-μ.real F)^T := Real.rpow_nonneg (sub_nonneg.mpr measureReal_le_one) _
  have htrivF : μ.real F=0→μ.real E≤(1-μ.real F)^T := by
    intro h
    rw [h,sub_zero,Real.one_rpow]
    exact measureReal_le_one
  have htrivE : μ.real E=0→μ.real E≤(1-μ.real F)^T := by
    intro h
    rw [h]
    exact hpow
  by_cases hv : v=0
  · have hpoint : ∀ᵐ x : K ∂law Λ, x.val=m := hline.mono (fun x hx=>by
      obtain ⟨t,ht⟩ := hx
      simpa [hv] using ht)
    by_cases hmF : m∈F
    · apply htrivE
      apply ambient_mass_zero_ae Λ hE.measurableSet
      filter_upwards [hpoint] with x hx
      rw [hx]
      intro hmem
      have h1 := hsmall m hmF
      have h2 := hlarge m hmem
      change u*C<vpSize P m at h2
      nlinarith
    · apply htrivF
      apply ambient_mass_zero_ae Λ hF.measurableSet
      filter_upwards [hpoint] with x hx
      simpa only [hx] using hmF
  · classical
    obtain ⟨i,hi⟩ : ∃ i : Fin n, v i≠0 := by
      by_contra H
      have hh : ∀ i : Fin n, v i=0 := fun i=>by
        by_cases hh : v i=0
        · exact hh
        · exact False.elim (H ⟨i,hh⟩)
      exact hv (funext hh)
    let c := lineCoordinate m v i
    let L := actualLine m v i
    have hc : Continuous c := lineCoordinate_continuous _ _ _
    have hAc : IsActualAffine c := lineCoordinate_affine _ _ _
    have hL : IsClosed L := actualLine_closed _ _ _
    have hμL : ∀ᵐ x : K ∂law Λ, x.val∈L := hline.mono (fun x hx=>actualLine_mem _ _ _ hi hx)
    let A := (K∩F)∩L
    let B := (K∩E)∩L
    have hA : IsCompact A := (hK.inter_right hF).inter_right hL
    have hB : IsCompact B := (hK.inter_right hE).inter_right hL
    have hAmass : μ.real F≤μ.real A := ambient_mass_mono_ae Λ hF.measurableSet hA.measurableSet
      (hμL.mono (fun x hx hxF=>⟨⟨x.2,hxF⟩,hx⟩))
    have hBmass : μ.real E≤μ.real B := ambient_mass_mono_ae Λ hE.measurableSet hB.measurableSet
      (hμL.mono (fun x hx hxE=>⟨⟨x.2,hxE⟩,hx⟩))
    let S := c '' A
    let H := c '' B
    have hS : IsCompact S := hA.image hc
    have hH : IsCompact H := hB.image hc
    let f : ℝ→ℝ := fun t=>vpSize P (vpLine m v t)
    have hf : Continuous f := (vpEval_continuous P).norm.comp (vpLine_continuous m v)
    have hSf : ∀ t∈S,f t≤u := by
      rintro t ⟨x,hx,rfl⟩
      have he : x=vpLine m v (c x) := hx.2
      change vpSize P (vpLine m v (c x))≤u
      rw [←he]
      exact hsmall x hx.1.2
    have hHf : ∀ t∈H,u*C<f t := by
      rintro t ⟨x,hx,rfl⟩
      have he : x=vpLine m v (c x) := hx.2
      change u*C<vpSize P (vpLine m v (c x))
      rw [←he]
      exact hlarge x hx.1.2
    obtain ⟨W,hW,hWmin⟩ := hH.exists_forall_le' hf.continuousOn hHf
    let u' := (u+W/C)/2
    have huu' : u<u' := by
      have H := (lt_div_iff₀ hCpos).2 hW
      dsimp [u']
      linarith
    have hu' : 0<u' := lt_of_le_of_lt hu huu'
    have hu'W : u'*C<W := by
      have H : u' < W/C := by
        have H := (lt_div_iff₀ hCpos).2 hW
        dsimp [u']
        linarith
      exact (lt_div_iff₀ hCpos).1 H
    let U := {t | f t<u'}
    let V' := {t | u'*C<f t}
    have hU : IsOpen U := isOpen_lt hf continuous_const
    have hV' : IsOpen V' := isOpen_lt continuous_const hf
    have hSU : S⊆U := fun t ht=>(hSf t ht).trans_lt huu'
    have hHV : H⊆V' := fun t ht=>hu'W.trans_le (hWmin t ht)
    obtain ⟨εS,hεS,hSS⟩ := hS.exists_cthickening_subset_open hU hSU
    obtain ⟨εH,hεH,hHH⟩ := hH.exists_cthickening_subset_open hV' hHV
    obtain ⟨ε0,hε0,hS0⟩ := hS.exists_isCompact_cthickening
    let ε:=min εS (min εH ε0)
    have hε : 0<ε := lt_min hεS (lt_min hεH hε0)
    let S' := Metric.cthickening ε S
    let H' := Metric.cthickening ε H
    have hS' : IsCompact S' := hS0.of_isClosed_subset Metric.isClosed_cthickening
      (Metric.cthickening_mono ((min_le_right _ _).trans (min_le_right _ _)) _)
    have hH'm : MeasurableSet H' := Metric.isClosed_cthickening.measurableSet
    have hS'f : ∀ t∈S',f t≤u' := fun t ht=>
      (show f t<u' from hSS (Metric.cthickening_mono (min_le_left _ _) _ ht)).le
    have hH'f : ∀ t∈H',u'*C<f t := fun t ht=>
      hHH (Metric.cthickening_mono ((min_le_right _ _).trans (min_le_left _ _)) _ ht)
    have hsmallTube : ∀ x∈A,Icc (c x-ε) (c x+ε)⊆S' := by
      intro x hx t ht
      apply Metric.mem_cthickening_of_dist_le t (c x) ε S ⟨x,hx,rfl⟩
      rw [Real.dist_eq]
      exact abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have hlargeTube : ∀ x∈B,Icc (c x-ε) (c x+ε)⊆H' := by
      intro x hx t ht
      apply Metric.mem_cthickening_of_dist_le t (c x) ε H ⟨x,hx,rfl⟩
      rw [Real.dist_eq]
      exact abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
    let p := smoothedCoordinateDensity μ c ε
    let ν := realDensityLaw p
    letI : IsProbabilityMeasure ν := smoothedCoordinateDensity_probability hc hε
    have hAp := smoothedCoordinateDensity_preserves_mass (μ:=μ) hc hε hA.measurableSet hS'.measurableSet hsmallTube
    have hBp := smoothedCoordinateDensity_preserves_mass (μ:=μ) hc hε hB.measurableSet hH'm hlargeTube
    have hAp' : μ.real F≤ν.real S' :=
      hAmass.trans (ENNReal.toReal_mono (measure_ne_top ν _) hAp)
    have hBp' : μ.real E≤ν.real H' :=
      hBmass.trans (ENNReal.toReal_mono (measure_ne_top ν _) hBp)
    obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0:ℝ)).mp (hK.image hc).isBounded
    have hcb : ∀ᵐ x ∂μ,|c x|≤R := by
      unfold μ ambientLaw
      rw [ae_map_iff measurable_subtype_coe.aemeasurable
        (measurableSet_le hc.abs.measurable measurable_const)]
      apply ae_of_all
      intro x
      have H := hR (show c x.val∈c '' K from ⟨x.val,x.2,rfl⟩)
      rw [Metric.mem_closedBall,Real.dist_eq,sub_zero] at H
      exact H
    have hp := actual_logConcave_density_dilation_compact
      (smoothedCoordinateDensity_continuous hc hε) (smoothedCoordinateDensity_nonneg μ c hε)
      (smoothedCoordinateDensity_compact_levels hc hε hcb)
      (smoothedCoordinateDensity_logConcave hΛ hc hAc hε) (measure_univ (μ:=ν)) hS' hT
    have hD : H'⊆(realDilation S' T)ᶜ :=
      (show H'⊆{x | u'*(chebT k).eval d<vpSize P (vpLine m v x)} from hH'f).trans
      (actual_realDilation_sublevel_exclusion hk hP m v hS' hu'.le hd hS'f)
    have hcomp := measureReal_add_measureReal_compl (μ:=ν) hS'.measurableSet
    rw [measureReal_univ_eq_one] at hcomp
    have hcomp' : ν.real (S')ᶜ≤1-μ.real F := by linarith
    exact hBp'.trans ((measureReal_mono hD).trans (hp.trans
      (Real.rpow_le_rpow measureReal_nonneg hcomp' (by linarith))))

theorem actual_compact_logConcave_polynomial_closed_mass {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Λ0 : State K) (hΛ0 : LogConcaveMeasure (ambientLaw Λ0)) (hK : IsCompact K) (hKc : Convex ℝ K)
    {P : VectorPolynomial n V} {k : ℕ} (hk : 1≤k) (hP : vpDegreeLE P k)
    {u d : ℝ} (hu : 0≤u) (hd : 1<d)
    {F E : Set (RealCoords n)} (hF : IsClosed F) (hE : IsClosed E)
    (hsmall : ∀ x∈F, vpSize P x≤u) (hlarge : ∀ x∈E, u*(chebT k).eval d<vpSize P x) :
    (ambientLaw Λ0).real E≤(1-(ambientLaw Λ0).real F)^((1+d)/2) := by
  obtain ⟨Λ,m,v,hΛ,hFM,hEM,hline⟩ := actual_compact_logConcave_line_localization hK hKc hF hE Λ0 hΛ0
  exact hEM.trans ((polynomial_line_supported_closed_mass Λ hΛ hK hk hP hu hd hF hE hsmall hlarge m v hline).trans
    (Real.rpow_le_rpow (sub_nonneg.mpr measureReal_le_one) (by linarith) (by linarith)))

end CompactProbability
open CompactProbability

theorem actual_logConcave_polynomial_compact_events {n : ℕ} {μ : Measure (RealCoords n)}
    [IsProbabilityMeasure μ] (hμ : LogConcaveMeasure μ)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P : VectorPolynomial n V} {k : ℕ} (hk : 1≤k) (hP : vpDegreeLE P k) {u d : ℝ} (hu : 0≤u) (hd : 1<d)
    {F E : Set (RealCoords n)} (hF : IsCompact F) (hE : IsCompact E)
    (hsmall : ∀ x∈F, vpSize P x≤u) (hlarge : ∀ x∈E, u*(chebT k).eval d<vpSize P x) :
    μ.real E≤(1-μ.real F)^((1+d)/2) := by
  by_cases h0 : μ.real F=0
  · rw [h0,sub_zero,Real.one_rpow]
    exact measureReal_le_one
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : RealCoords n)).mp
    (hF.union hE).isBounded
  let K := Metric.closedBall (0 : RealCoords n) R
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKc : Convex ℝ K := convex_closedBall _ _
  have hFK : F⊆K := subset_union_left.trans hR
  have hEK : E⊆K := subset_union_right.trans hR
  have hpos : 0<μ K := by
    have hreal : 0<μ.real F := lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
    exact (pos_iff_ne_zero.mpr (show μ F≠0 from fun h=>by simp [measureReal_def,h] at hreal)).trans_le (measure_mono hFK)
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let Λ := restrictionState hK hpos
  have hΛ : LogConcaveMeasure (ambientLaw Λ) := by
    rw [restrictionState_ambientLaw hK hpos]
    exact normalizedRestriction_logConcave hμ hK hKc hpos
  have H := actual_compact_logConcave_polynomial_closed_mass Λ hΛ hK hKc hk hP hu hd
    hF.isClosed hE.isClosed hsmall hlarge
  rw [restrictionState_ambientLaw hK hpos] at H
  let ν := normalizedRestriction μ K
  letI := normalizedRestriction_probability hpos
  have hKpos : 0<μ.real K := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have hK1 : μ.real K≤1 := measureReal_le_one
  have hmono : ∀ A⊆K, MeasurableSet A→μ.real A≤ν.real A := by
    intro A hAK hA
    unfold ν
    rw [normalizedRestriction_real μ hA,inter_eq_left.mpr hAK]
    exact (le_div_iff₀ hKpos).2 (mul_le_of_le_one_right measureReal_nonneg hK1)
  exact (hmono E hEK hE.measurableSet).trans (H.trans
    (Real.rpow_le_rpow (sub_nonneg.mpr measureReal_le_one) (by linarith [hmono F hFK hF.measurableSet]) (by linarith)))


theorem actual_logConcave_polynomial_tail {n : ℕ} {μ : Measure (RealCoords n)}
    [IsProbabilityMeasure μ] (hμ : LogConcaveMeasure μ)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P : VectorPolynomial n V} {k : ℕ} (hk : 1≤k) (hP : vpDegreeLE P k) {u d : ℝ} (hu : 0≤u) (hd : 1<d) :
    μ.real {x | u*(chebT k).eval d<vpSize P x}≤(μ.real {x | u<vpSize P x})^((1+d)/2) := by
  let F := {x | vpSize P x≤u}
  let E := {x | u*(chebT k).eval d<vpSize P x}
  have hF : MeasurableSet F := measurableSet_le (vpSize_measurable P) measurable_const
  have hE : MeasurableSet E := measurableSet_lt measurable_const (vpSize_measurable P)
  obtain ⟨KF,hKF,hKFc,hKFl⟩ := compact_mass_approximation μ hF
  obtain ⟨KE,hKE,hKEc,hKEl⟩ := compact_mass_approximation μ hE
  have HH : ∀ N, μ.real (KE N)≤(1-μ.real (KF N))^((1+d)/2) := fun N=>
    actual_logConcave_polynomial_compact_events hμ hk hP hu hd (hKFc N) (hKEc N)
      (fun x hx=>hKF N hx) (fun x hx=>hKE N hx)
  have hlim := ((Real.continuous_rpow_const (show 0≤(1+d)/2 by linarith)).continuousAt.tendsto.comp
    ((tendsto_const_nhds (x:=(1:ℝ))).sub hKFl))
  have h := le_of_tendsto_of_tendsto hKEl hlim (Eventually.of_forall HH)
  have hcompl := measureReal_add_measureReal_compl (μ:=μ) hF
  rw [measureReal_univ_eq_one,show Fᶜ={x | u<vpSize P x} by ext x; simp [F,not_le]] at hcompl
  have he : 1-μ.real F=μ.real {x | u<vpSize P x} := by linarith
  rwa [he] at h


theorem actual_logConcave_polynomial_bridge {n : ℕ} {μ : Measure (RealCoords n)}
    [IsProbabilityMeasure μ] (hμ : LogConcaveMeasure μ)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (P : VectorPolynomial n V) {k : ℕ} (hk : 1≤k) (hP : vpDegreeLE P k)
    {u : ℝ} (hu : 0<u) :
    ∀ t>0, μ.real {x | vpSize P x≤u}=exponentialLaw.real (Iic t) →
      ∀ d≥1, μ {x | u*(chebT k).eval d<vpSize P x} ≤
        exponentialLaw (Ioi ((1+d)*t/2)) := by
  intro t ht hmass d hd
  have hlow : μ.real {x | u<vpSize P x}=exponentialLaw.real (Ioi t) := by
    have h := measureReal_add_measureReal_compl (μ:=μ) (s:={x | vpSize P x≤u})
      (measurableSet_le (vpSize_measurable P) measurable_const)
    have h' := measureReal_add_measureReal_compl (μ:=exponentialLaw) (s:=Iic t) measurableSet_Iic
    rw [measureReal_univ_eq_one,hmass,show {x | vpSize P x≤u}ᶜ={x | u<vpSize P x} by ext x; simp [not_le]] at h
    rw [measureReal_univ_eq_one,compl_Iic] at h'
    linarith
  apply (ENNReal.toReal_le_toReal (measure_ne_top μ _) (measure_ne_top exponentialLaw _)).1
  change μ.real {x | u*(chebT k).eval d<vpSize P x} ≤ exponentialLaw.real (Ioi ((1+d)*t/2))
  rcases eq_or_lt_of_le hd with rfl|hd
  · rw [chebT_eval_one,mul_one,hlow,show (1+1)*t/2=t by ring]
  · have H := actual_logConcave_polynomial_tail hμ hk hP hu.le hd
    change μ.real {x | u*(chebT k).eval d<vpSize P x}≤_
    refine H.trans_eq ?_
    change (μ.real {x | u<vpSize P x})^((1+d)/2)=_
    rw [hlow,exponentialLaw_survival,exponentialLaw_survival,expSurv_eq ht.le,expSurv_eq (by positivity),
      Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
    congr 1
    ring


universe v

/-- Genuine unrestricted polynomial Fradelizi bridge: exact all n, k, actual
real Banach-valued polynomial, probabilities and original tail clocks. -/
theorem actual_FradeliziExpBridge : FradeliziExpBridge.{v} := by
  intro n V _ _ _ μ hμ hlog P k hk hP u hu
  letI := hμ
  exact actual_logConcave_polynomial_bridge hlog P hk hP hu

theorem actual_logConcave_polynomial_upper_unconditional
    {n : ℕ} {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (μ : Measure (RealCoords n)) [IsProbabilityMeasure μ] (hμ : LogConcaveMeasure μ)
    (P : VectorPolynomial n V) {k : ℕ} (hk : 1≤k) (hP : vpDegreeLE P k)
    {r u : ℝ} (hr : 0<r) (hu : 0<u)
    (hPi : Integrable (fun x => (vpSize P x)^r) μ) (hN : 0<momentNorm μ (vpSize P) r) :
    μ.real {x | vpSize P x≤u} ≤
      C_kr k r (expMoment ((k:ℝ)*r)) * (u/momentNorm μ (vpSize P) r)^(1/(k:ℝ)) :=
  actual_polynomial_logconcave_upper actual_FradeliziExpBridge μ hμ P hk hP hr hu hPi hN

/-- Exact coefficient over the entire actual scalar log-concave class. -/
theorem actual_logConcave_polynomial_isLeast {k : ℕ} (hk : 1≤k) {r : ℝ} (hr : 0<r) :
    IsLeast {C : ℝ | UniformLogConcaveScalarBound k r C} (C_kr k r (expMoment ((k:ℝ)*r))) :=
  actual_logconcave_isLeast actual_FradeliziExpBridge hk hr

end
end R193.Actual
