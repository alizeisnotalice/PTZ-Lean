import R193.ActualMedianBisection

/-! True positive-concavity localization to an affine line by balanced
convex cuts and strictly convex barycenter energy. Unlike affine density
perturbation, normalized restrictions preserve the same positive exponent. -/
namespace R193.Actual
open Set MeasureTheory Filter Topology
open scoped ENNReal Pointwise
noncomputable section
set_option maxHeartbeats 5000000

namespace CompactProbability
variable {n : ℕ} {K : Set (RealCoords n)} [CompactSpace K]

def cutMeasure (Λ : State K) (H : Set (RealCoords n)) : Measure K :=
  ((law Λ) (Subtype.val ⁻¹' H))⁻¹ • (law Λ).restrict (Subtype.val ⁻¹' H)

theorem cutMeasure_probability (Λ : State K) {H : Set (RealCoords n)}
    (hp : 0<(ambientLaw Λ).real H) (hH : MeasurableSet H) :
    IsProbabilityMeasure (cutMeasure Λ H) := by
  have hp' : (law Λ) (Subtype.val ⁻¹' H)≠0 := by
    rw [ambientLaw_real Λ hH] at hp
    exact fun h=>by simp [measureReal_def,h] at hp
  constructor
  rw [cutMeasure,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,
    univ_inter,ENNReal.inv_mul_cancel hp' (measure_ne_top _ _)]

def cutState (Λ : State K) {H : Set (RealCoords n)}
    (hp : 0<(ambientLaw Λ).real H) (hH : MeasurableSet H) : State K :=
  letI := cutMeasure_probability Λ hp hH
  ofProbability (cutMeasure Λ H)

theorem cutState_law (Λ : State K) {H : Set (RealCoords n)}
    (hp : 0<(ambientLaw Λ).real H) (hH : MeasurableSet H) :
    law (cutState Λ hp hH)=cutMeasure Λ H := by
  letI := cutMeasure_probability Λ hp hH
  exact law_ofProbability _

theorem cutState_ambient (Λ : State K) {H : Set (RealCoords n)}
    (hp : 0<(ambientLaw Λ).real H) (hH : MeasurableSet H) :
    ambientLaw (cutState Λ hp hH)=normalizedRestriction (ambientLaw Λ) H := by
  unfold ambientLaw normalizedRestriction
  rw [cutState_law,cutMeasure,Measure.map_smul,
    Measure.map_apply measurable_subtype_coe hH]
  congr 1
  ext A hA
  rw [Measure.map_apply measurable_subtype_coe hA,Measure.restrict_apply (measurable_subtype_coe hA),
    Measure.restrict_apply hA,Measure.map_apply measurable_subtype_coe (hA.inter hH),preimage_inter]

theorem cutState_powerConcave {σ : ℝ} (hσ : 0<σ) (Λ : State K)
    (hΛ : PowerConcaveMeasure σ (ambientLaw Λ)) {H : Set (RealCoords n)}
    (hp : 0<(ambientLaw Λ).real H) (hH : MeasurableSet H) (hConv : Convex ℝ H) :
    PowerConcaveMeasure σ (ambientLaw (cutState Λ hp hH)) := by
  rw [cutState_ambient Λ hp hH]
  apply normalizedRestriction_powerConcave hσ hΛ hH hConv
  exact pos_iff_ne_zero.mpr (fun h=>by simp [measureReal_def,h] at hp)

theorem cutState_ambient_mass (Λ : State K) {H : Set (RealCoords n)}
    (hp : 0<(ambientLaw Λ).real H) (hH : MeasurableSet H)
    {A : Set (RealCoords n)} (hA : MeasurableSet A) :
    (ambientLaw (cutState Λ hp hH)).real A=(ambientLaw Λ).real (A∩H)/(ambientLaw Λ).real H := by
  rw [cutState_ambient Λ hp hH,normalizedRestriction_real _ hA]

theorem cutState_mean (Λ : State K) {H : Set (RealCoords n)}
    (hp : 0<(ambientLaw Λ).real H) (hH : MeasurableSet H) (i : Fin n) :
    stateMean (cutState Λ hp hH) i=
      (1/(ambientLaw Λ).real H)*(∫ x in (Subtype.val ⁻¹' H), (x:K).val i ∂law Λ) := by
  rw [←stateMean_integral,cutState_law,cutMeasure,integral_smul_measure,
    ENNReal.toReal_inv,smul_eq_mul,one_div,ambientLaw_real Λ hH]
  rfl

def twoCoordinateProbe (m : RealCoords n) (i j : Fin n) (s : ℝ) (x : RealCoords n) : ℝ :=
  (1-2*s)*(x i-m i)+s*(1-s)*(x j-m j)

theorem twoCoordinateProbe_continuous (m : RealCoords n) (i j : Fin n) (s : ℝ) :
    Continuous (twoCoordinateProbe m i j s) := by
  unfold twoCoordinateProbe
  fun_prop

theorem twoCoordinateProbe_parameter (m : RealCoords n) (i j : Fin n) (x : RealCoords n) :
    Continuous (fun s : ℝ=>twoCoordinateProbe m i j s x) := by
  unfold twoCoordinateProbe
  fun_prop

theorem twoCoordinateProbe_affine (m : RealCoords n) (i j : Fin n) (s : ℝ) :
    IsActualAffine (twoCoordinateProbe m i j s) := by
  intro x y t
  unfold twoCoordinateProbe
  change (1-2*s)*((1-t)*x i+t*y i-m i)+s*(1-s)*((1-t)*x j+t*y j-m j)=_
  ring

theorem twoCoordinateProbe_integral (Λ : State K) (m : RealCoords n) (i j : Fin n) (s : ℝ) :
    ∫ x : K, twoCoordinateProbe m i j s x.val ∂law Λ =
      (1-2*s)*(stateMean Λ i-m i)+s*(1-s)*(stateMean Λ j-m j) := by
  unfold twoCoordinateProbe
  rw [integral_add (continuous_subtype_integrable Λ
      (continuous_const.mul ((continuous_apply i).sub continuous_const)))
    (continuous_subtype_integrable Λ (continuous_const.mul ((continuous_apply j).sub continuous_const))),
    integral_const_mul,integral_const_mul,
    integral_sub (continuous_subtype_integrable Λ (continuous_apply i)) (integrable_const _),
    integral_sub (continuous_subtype_integrable Λ (continuous_apply j)) (integrable_const _),
    stateMean_integral,stateMean_integral,integral_const,integral_const,
    measureReal_univ_eq_one,smul_eq_mul,smul_eq_mul,one_mul,one_mul]

/-- Independence modulo constants gives no atom for any member of this
antipodal family. Both coordinates are centered at the same true mean. -/
theorem twoCoordinateProbe_nonconstant (Λ : State K) (i j : Fin n)
    (hi : ¬∀ᵐ x : K ∂law Λ,x.val i-stateMean Λ i=0)
    (hj : ¬∃ a : ℝ,∀ᵐ x : K ∂law Λ,x.val j-stateMean Λ j=a*(x.val i-stateMean Λ i)) :
    ∀ s,¬∃ t : ℝ,∀ᵐ x ∂ambientLaw Λ,twoCoordinateProbe (stateMean Λ) i j s x=t := by
  intro s H
  obtain ⟨t,ht⟩ := H
  rw [ambientLaw,ae_map_iff measurable_subtype_coe.aemeasurable
    (isClosed_eq (twoCoordinateProbe_continuous _ _ _ _) continuous_const).measurableSet] at ht
  have hmean := twoCoordinateProbe_integral Λ (stateMean Λ) i j s
  rw [integral_congr_ae ht,integral_const,measureReal_univ_eq_one,smul_eq_mul,one_mul] at hmean
  have ht0 : t=0 := by linarith
  rw [ht0] at ht
  by_cases hs : s*(1-s)=0
  · have hcoeff : 1-2*s≠0 := by
      intro h
      have he : s=1/2 := by linarith
      rw [he] at hs
      norm_num at hs
    apply hi
    filter_upwards [ht] with x hx
    unfold twoCoordinateProbe at hx
    rw [hs,zero_mul,add_zero] at hx
    exact (mul_eq_zero.mp hx).resolve_left hcoeff
  · apply hj
    refine ⟨-(1-2*s)/(s*(1-s)),?_⟩
    filter_upwards [ht] with x hx
    unfold twoCoordinateProbe at hx
    field_simp [hs]
    nlinarith

/-- The two integrals of a genuine continuous function under complementary
half-mass restrictions add to twice the original law's integral. -/
theorem cut_means_average (Λ : State K) {H : Set (RealCoords n)}
    (hH : MeasurableSet H) (hL : (ambientLaw Λ).real H=1/2)
    (hR : (ambientLaw Λ).real Hᶜ=1/2) (i : Fin n) :
    stateMean (cutState Λ (show 0<(ambientLaw Λ).real H by rw [hL]; norm_num) hH) i+
    stateMean (cutState Λ (show 0<(ambientLaw Λ).real Hᶜ by rw [hR]; norm_num) hH.compl) i=2*stateMean Λ i := by
  rw [cutState_mean,cutState_mean,hL,hR,preimage_compl]
  have H := integral_add_compl (measurable_subtype_coe hH)
    (continuous_subtype_integrable Λ (continuous_apply i))
  rw [stateMean_integral] at H
  norm_num
  linarith

theorem cut_probe_integral_left_le (Λ : State K) (m : RealCoords n) (i j : Fin n) (s t : ℝ)
    (H : Set (RealCoords n)) (hH : H={x | twoCoordinateProbe m i j s x≤t})
    (hHm : MeasurableSet H) (hp : 0<(ambientLaw Λ).real H) :
    ∫ x : K,twoCoordinateProbe m i j s x.val ∂law (cutState Λ hp hHm)≤t := by
  let Λ' := cutState Λ hp hHm
  have hA : ∀ᵐ x : K ∂law Λ',x.val∈H := by
    rw [cutState_law,cutMeasure]
    -- The cut law is carried exactly by the cut set.
    exact Measure.ae_smul_measure (ae_restrict_mem (measurable_subtype_coe hHm)) _
  have hcomp : ∀ᵐ x : K ∂law Λ',twoCoordinateProbe m i j s x.val≤t :=
    hA.mono fun x hx=>by rwa [hH] at hx
  have H := integral_mono_ae (continuous_subtype_integrable Λ' (twoCoordinateProbe_continuous _ _ _ _))
    (integrable_const t) hcomp
  simpa [Λ',integral_const,measureReal_univ_eq_one] using H

theorem cut_probe_integral_right_gt (Λ : State K) (m : RealCoords n) (i j : Fin n) (s t : ℝ)
    (H : Set (RealCoords n)) (hH : H={x | twoCoordinateProbe m i j s x≤t})
    (hHm : MeasurableSet H) (hp : 0<(ambientLaw Λ).real Hᶜ) :
    t<∫ x : K,twoCoordinateProbe m i j s x.val ∂law (cutState Λ hp hHm.compl) := by
  let Λ' := cutState Λ hp hHm.compl
  have hA : ∀ᵐ x : K ∂law Λ',x.val∈Hᶜ := by
    rw [cutState_law,cutMeasure]
    exact Measure.ae_smul_measure (ae_restrict_mem (measurable_subtype_coe hHm.compl)) _
  have hgt : ∀ᵐ x : K ∂law Λ',t<twoCoordinateProbe m i j s x.val :=
    hA.mono fun x hx=>by rw [hH] at hx; exact lt_of_not_ge hx
  let f : RealCoords n→ℝ := fun x=>twoCoordinateProbe m i j s x-t
  have hf : Continuous f := (twoCoordinateProbe_continuous _ _ _ _).sub continuous_const
  have hpos : ∀ᵐ x : K ∂law Λ',0<f x.val := hgt.mono (fun x hx=>sub_pos.mpr hx)
  have hfull : (law Λ') (Function.support (fun x : K=>f x.val))=1 := by
    rw [←measure_univ (μ:=law Λ')]
    apply measure_congr
    -- rewrite a.e. support as univ.
    exact hpos.mono (fun x hx=>propext ⟨fun _=>show x∈(univ : Set K) from mem_univ x,fun _=>ne_of_gt hx⟩)
  have H := (integral_pos_iff_support_of_nonneg_ae (hpos.mono fun x hx=>hx.le)
    (continuous_subtype_integrable Λ' hf)).2 (by rw [hfull]; exact zero_lt_one)
  change 0<∫ x : K,twoCoordinateProbe m i j s x.val-t ∂law Λ' at H
  rw [integral_sub (continuous_subtype_integrable Λ' (twoCoordinateProbe_continuous _ _ _ _))
    (integrable_const _),integral_const,measureReal_univ_eq_one,smul_eq_mul,one_mul] at H
  exact sub_pos.mp H


set_option maxHeartbeats 8000000 in
theorem power_extremizer_no_independent_pair {σ : ℝ} (hσ : 0<σ) (Λ : State K)
    (hΛ : PowerConcaveMeasure σ (ambientLaw Λ)) (hK : IsCompact K)
    {F E : Set (RealCoords n)} (hF : MeasurableSet F) (hE : MeasurableSet E)
    {q : ℝ} (hq : q≤(ambientLaw Λ).real E)
    (hMax : ∀ Λ' : State K, PowerConcaveMeasure σ (ambientLaw Λ')→q≤(ambientLaw Λ').real E→
        (ambientLaw Λ').real F≤(ambientLaw Λ).real F)
    (hMaxEnergy : ∀ Λ' : State K, PowerConcaveMeasure σ (ambientLaw Λ')→q≤(ambientLaw Λ').real E→
        (ambientLaw Λ').real F=(ambientLaw Λ).real F→meanEnergy Λ'≤meanEnergy Λ)
    (i j : Fin n)
    (hi : ¬∀ᵐ x : K ∂law Λ,x.val i-stateMean Λ i=0)
    (hj : ¬∃ a : ℝ,∀ᵐ x : K ∂law Λ,x.val j-stateMean Λ j=a*(x.val i-stateMean Λ i)) : False := by
  let μ := ambientLaw Λ
  let m := stateMean Λ
  let c := twoCoordinateProbe m i j
  have hc : ∀ s,Continuous (c s) := twoCoordinateProbe_continuous m i j
  have hAff : ∀ s,IsActualAffine (c s) := twoCoordinateProbe_affine m i j
  have hanti : c 1= -(c 0) := by
    funext x
    change twoCoordinateProbe m i j 1 x= -twoCoordinateProbe m i j 0 x
    unfold twoCoordinateProbe
    ring
  have hbd : ∀ s,∃ R,∀ᵐ x ∂μ,|c s x|≤R := by
    intro s
    obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0:ℝ)).mp (hK.image (hc s)).isBounded
    refine ⟨R,?_⟩
    unfold μ ambientLaw
    rw [ae_map_iff measurable_subtype_coe.aemeasurable
      (measurableSet_le (hc s).abs.measurable measurable_const)]
    apply ae_of_all
    intro x
    have H := hR (show c s x.val∈(c s) '' K from ⟨x.val,x.2,rfl⟩)
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero] at H
    exact H
  obtain ⟨s,hs,t,hhalf,hEhalf⟩ := affine_two_mass_bisection
    (powerConcave_imp_logConcave hσ hΛ) hE c hc hAff
    (twoCoordinateProbe_parameter m i j) hbd (twoCoordinateProbe_nonconstant Λ i j hi hj) hanti
  let H : Set (RealCoords n) := {x | c s x≤t}
  have hH : MeasurableSet H := measurableSet_le (hc s).measurable measurable_const
  have hHL : Convex ℝ H := by
    intro x hx y hy a b ha hb hab
    change c s (a•x+b•y)≤t
    rw [show a=1-b by linarith,hAff]
    have H1 := mul_le_mul_of_nonneg_left hx (by linarith : 0≤1-b)
    have H2 := mul_le_mul_of_nonneg_left hy hb
    linarith
  have hHR : Convex ℝ Hᶜ := by
    intro x hx y hy a b ha hb hab
    change ¬c s (a•x+b•y)≤t
    rw [show a=1-b by linarith,hAff]
    have hx' : t<c s x := lt_of_not_ge hx
    have hy' : t<c s y := lt_of_not_ge hy
    have H1 := mul_le_mul_of_nonneg_left (min_le_left (c s x) (c s y)) (by linarith : 0≤1-b)
    have H2 := mul_le_mul_of_nonneg_left (min_le_right (c s x) (c s y)) hb
    have H3 : t<min (c s x) (c s y) := lt_min hx' hy'
    linarith
  have hL : μ.real H=1/2 := by simpa [halfspaceMass,H] using hhalf
  have hR : μ.real Hᶜ=1/2 := by
    have H := measureReal_add_measureReal_compl (μ:=μ) hH
    rw [measureReal_univ_eq_one] at H
    linarith
  have hpL : 0<μ.real H := by rw [hL]; norm_num
  have hpR : 0<μ.real Hᶜ := by rw [hR]; norm_num
  let ΛL := cutState Λ hpL hH
  let ΛR := cutState Λ hpR hH.compl
  have hΛL : PowerConcaveMeasure σ (ambientLaw ΛL) := cutState_powerConcave hσ Λ hΛ hpL hH hHL
  have hΛR : PowerConcaveMeasure σ (ambientLaw ΛR) := cutState_powerConcave hσ Λ hΛ hpR hH.compl hHR
  have hehalf : μ.real (E∩H)=μ.real E/2 := hEhalf
  have hehalf' : μ.real (E∩Hᶜ)=μ.real E/2 := by
    have h := measureReal_inter_add_diff (μ:=μ) (s:=E) hH (measure_ne_top _ _)
    change μ.real (E∩H)+μ.real (E∩Hᶜ)=μ.real E at h
    linarith
  have heL : (ambientLaw ΛL).real E=μ.real E := by
    rw [cutState_ambient_mass Λ hpL hH hE,hL,hehalf]
    ring
  have heR : (ambientLaw ΛR).real E=μ.real E := by
    rw [cutState_ambient_mass Λ hpR hH.compl hE,hR,hehalf']
    ring
  have hqL : q≤(ambientLaw ΛL).real E := by rwa [heL]
  have hqR : q≤(ambientLaw ΛR).real E := by rwa [heR]
  have hfL := hMax ΛL hΛL hqL
  have hfR := hMax ΛR hΛR hqR
  have hfS : (ambientLaw ΛL).real F+(ambientLaw ΛR).real F=2*μ.real F := by
    rw [cutState_ambient_mass Λ hpL hH hF,cutState_ambient_mass Λ hpR hH.compl hF,hL,hR]
    have h := measureReal_inter_add_diff (μ:=μ) (s:=F) hH (measure_ne_top _ _)
    change μ.real (F∩H)+μ.real (F∩Hᶜ)=μ.real F at h
    linarith
  have hfLeq : (ambientLaw ΛL).real F=μ.real F := by linarith
  have hfReq : (ambientLaw ΛR).real F=μ.real F := by linarith
  have hEnL := hMaxEnergy ΛL hΛL hqL hfLeq
  have hEnR := hMaxEnergy ΛR hΛR hqR hfReq
  have hmean : ∀ i : Fin n,stateMean ΛL i+stateMean ΛR i=2*stateMean Λ i :=
    fun i=>cut_means_average Λ hH hL hR i
  have hEnergy :
      meanEnergy ΛL+meanEnergy ΛR=2*meanEnergy Λ+
        (1/2)*∑ i : Fin n,(stateMean ΛL i-stateMean ΛR i)^2 := by
    unfold meanEnergy
    rw [←Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z hz
    nlinarith [sq_nonneg (stateMean ΛL z+stateMean ΛR z-2*stateMean Λ z),
      congrArg (fun t : ℝ=>t^2) (hmean z)]
  have hsum : ∑ i : Fin n,(stateMean ΛL i-stateMean ΛR i)^2≤0 := by linarith
  have hmeansEq : ∀ i : Fin n,stateMean ΛL i=stateMean ΛR i := by
    intro i
    have H := (Finset.single_le_sum (f:=fun j : Fin n=>(stateMean ΛL j-stateMean ΛR j)^2)
      (fun j hj=>sq_nonneg _) (Finset.mem_univ i)).trans hsum
    nlinarith
  have hprobeEq : (∫ x : K,twoCoordinateProbe m i j s x.val ∂law ΛL)=
      ∫ x : K,twoCoordinateProbe m i j s x.val ∂law ΛR := by
    rw [twoCoordinateProbe_integral,twoCoordinateProbe_integral,hmeansEq i,hmeansEq j]
  have hleft := cut_probe_integral_left_le Λ m i j s t H rfl hH hpL
  have hright := cut_probe_integral_right_gt Λ m i j s t H rfl hH hpR
  change (∫ x : K,twoCoordinateProbe m i j s x.val ∂law ΛL)≤t at hleft
  change t<∫ x : K,twoCoordinateProbe m i j s x.val ∂law ΛR at hright
  linarith

/-- A true positive-concavity extremizer is supported on one affine line
or point. The original positive exponent σ is preserved throughout. -/
theorem power_extremizer_supported_line {σ : ℝ} (hσ : 0<σ) (Λ : State K)
    (hΛ : PowerConcaveMeasure σ (ambientLaw Λ)) (hK : IsCompact K)
    {F E : Set (RealCoords n)} (hF : MeasurableSet F) (hE : MeasurableSet E)
    {q : ℝ} (hq : q≤(ambientLaw Λ).real E)
    (hMax : ∀ Λ' : State K, PowerConcaveMeasure σ (ambientLaw Λ')→q≤(ambientLaw Λ').real E→
        (ambientLaw Λ').real F≤(ambientLaw Λ).real F)
    (hMaxEnergy : ∀ Λ' : State K, PowerConcaveMeasure σ (ambientLaw Λ')→q≤(ambientLaw Λ').real E→
        (ambientLaw Λ').real F=(ambientLaw Λ).real F→meanEnergy Λ'≤meanEnergy Λ) :
    ∃ m v : RealCoords n,∀ᵐ x : K ∂law Λ,∃ t : ℝ,x.val=m+t•v := by
  classical
  let m := stateMean Λ
  by_cases h : ∀ i : Fin n,∀ᵐ x : K ∂law Λ,x.val i-m i=0
  · refine ⟨m,0,?_⟩
    filter_upwards [ae_all_iff.mpr h] with x hx
    refine ⟨0,?_⟩
    funext i
    have H := hx i
    simpa [sub_eq_zero.mp H]
  · push_neg at h
    obtain ⟨i,hi⟩ := h
    by_cases h' : ∀ j : Fin n,∃ a : ℝ,∀ᵐ x : K ∂law Λ,x.val j-m j=a*(x.val i-m i)
    · choose v hv using h'
      refine ⟨m,v,?_⟩
      filter_upwards [ae_all_iff.mpr hv] with x hx
      refine ⟨x.val i-m i,?_⟩
      funext j
      have H := hx j
      change x.val j=m j+(x.val i-m i)*v j
      linarith
    · push_neg at h'
      obtain ⟨j,hj⟩ := h'
      exact False.elim (power_extremizer_no_independent_pair hσ Λ hΛ hK hF hE hq hMax hMaxEnergy i j hi
        (fun H=>by obtain ⟨a,ha⟩ := H; exact hj a ha))

theorem actual_compact_powerConcave_line_localization {σ : ℝ} (hσ : 0<σ)
    (hK : IsCompact K) {F E : Set (RealCoords n)} (hF : IsClosed F) (hE : IsClosed E)
    (Λ0 : State K) (hΛ0 : PowerConcaveMeasure σ (ambientLaw Λ0)) :
    ∃ (Λ : State K) (m v : RealCoords n), PowerConcaveMeasure σ (ambientLaw Λ)∧
      (ambientLaw Λ0).real F≤(ambientLaw Λ).real F∧(ambientLaw Λ0).real E≤(ambientLaw Λ).real E∧
      (∀ᵐ x : K ∂law Λ,∃ t : ℝ,x.val=m+t•v) := by
  obtain ⟨Λ,hΛ,hq,hMax,hMaxEnergy⟩ :=
    actual_power_localization_maximizer hσ hF hE ((ambientLaw Λ0).real E) Λ0 hΛ0 le_rfl
  obtain ⟨m,v,hline⟩ := power_extremizer_supported_line hσ Λ hΛ hK hF.measurableSet hE.measurableSet
    hq hMax hMaxEnergy
  exact ⟨Λ,m,v,hΛ,hMax Λ0 hΛ0 le_rfl,hq,hline⟩


end CompactProbability
end
end R193.Actual
