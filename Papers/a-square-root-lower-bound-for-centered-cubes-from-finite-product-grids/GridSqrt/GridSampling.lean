import GridSqrt.UniformBallot
import GridSqrt.ActualTransfer
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Measure

/-! The actual joint sampling measure and the exact geometric averaging
identity connecting sampled last-level events to finite-grid volumes.
Draft source, not compiled. -/
noncomputable section
open scoped Classical
namespace GridSqrt
open MeasureTheory ProbabilityTheory Set Filter Real Finset
open scoped ENNReal BigOperators

def spacingVectorLaw (n m : ℕ) : Measure (Point n) :=
  Measure.pi (fun _ : Fin n=>spacingLaw m)

def siteVectorLaw (n m : ℕ) : Measure (Label n m) :=
  Measure.pi (fun _ : Fin n=>siteLaw m)

def noiseVectorLaw (n : ℕ) (b : ℝ) : Measure (Point n) :=
  Measure.pi (fun _ : Fin n=>noiseLaw b)

def spacingVector {n : ℕ} (s : Point n) : Point n := fun i=>(2:ℝ)^(s i)

theorem spacingVector_validAE (n m : ℕ) (hm : 4≤m) :
    ∀ᵐ s ∂spacingVectorLaw n m,validSpacing m (spacingVector s) := by
  letI (i : Fin n) := spacing_probability hm
  unfold spacingVectorLaw
  apply eventually_all.2
  intro i
  have hs := (Measure.tendsto_eval_ae_ae (μ:=fun _ : Fin n=>spacingLaw m) (i:=i)).eventually
    (spacing_ae_support hm)
  exact hs.mono (fun s hs=>⟨powTwo_one_le hs.1,
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hs.2⟩)

theorem siteLaw_apply_singleton {m : ℕ} (k : Fin m) :
    siteLaw m {k}=ENNReal.ofReal ((m:ℝ)⁻¹) := by
  unfold siteLaw
  rw [FunLike.coe_sum,Finset.sum_apply]
  simp only [Measure.smul_apply,Measure.dirac_apply' _ (measurableSet_singleton k),
    smul_eq_mul,Set.indicator_apply,Set.mem_singleton_iff,mul_ite,mul_zero,mul_one]
  simp [eq_comm,Pi.one_apply]

theorem siteVectorLaw_apply_singleton {n m : ℕ} (hm : 0<m) (k : Label n m) :
    siteVectorLaw n m {k}=weight n m := by
  letI (i : Fin n) : IsProbabilityMeasure (siteLaw m) := ⟨site_mass hm⟩
  have he : ({k} : Set (Label n m))=Set.univ.pi (fun i=>{k i}) := by
    ext w
    simp [Set.mem_pi,funext_iff]
  unfold siteVectorLaw
  rw [he,Measure.pi_pi]
  simp_rw [siteLaw_apply_singleton,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ←ENNReal.ofReal_pow (by positivity : 0≤(m:ℝ)⁻¹)] <;> rfl

/-- Actual uniform label vector, with one atom for each of m^n labels,
not an assumption on a modeled grid density. -/
theorem siteVectorLaw_sum {n m : ℕ} (hm : 0<m) :
    siteVectorLaw n m=∑ k : Label n m,weight n m • Measure.dirac k := by
  letI (i : Fin n) : IsProbabilityMeasure (siteLaw m) := ⟨site_mass hm⟩
  ext E hE
  have he : E=⋃ k∈(Finset.univ.filter (fun k : Label n m=>k∈E)),{k} := by
    ext w; simp
  have hdisj : PairwiseDisjoint (↑(Finset.univ.filter (fun k : Label n m=>k∈E)) : Set _)
      (fun k=>({k}:Set (Label n m))) := by
    intro a ha b hb hab
    exact Set.disjoint_singleton.mpr hab
  conv_lhs => rw [he,measure_biUnion_finset hdisj (fun k _=>measurableSet_singleton k)]
  simp_rw [siteVectorLaw_apply_singleton hm]
  rw [FunLike.coe_sum,Finset.sum_apply]
  simp only [Measure.smul_apply,Measure.dirac_apply' _ hE,smul_eq_mul,
    Set.indicator_apply,Pi.one_apply,mul_ite,mul_one,mul_zero,Finset.sum_filter]

/-- Product of the true independent noise distributions equals
normalized Lebesgue measure on the actual centered cube. -/
theorem noiseVectorLaw_eq {n : ℕ} {b : ℝ} (hb : 0<b) :
    noiseVectorLaw n b=ENNReal.ofReal ((b^n)⁻¹) • volume.restrict (cube b 0) := by
  letI (i : Fin n) : IsProbabilityMeasure (noiseLaw b) := ⟨noise_mass hb⟩
  unfold noiseVectorLaw
  apply Measure.pi_eq
  intro A hA
  rw [Measure.smul_apply,Measure.restrict_apply (MeasurableSet.univ_pi hA),smul_eq_mul]
  have he : Set.univ.pi A∩cube b (0:Point n)=
      Set.univ.pi (fun i=>A i∩Icc (-b/2) (b/2)) := by
    have hc0 : cube b (0:Point n)=Set.univ.pi (fun _ : Fin n=>Icc (-b/2) (b/2)) := by
      simp only [cube,Pi.zero_apply,zero_sub,zero_add,neg_div]
    rw [hc0]
    ext w
    constructor
    · rintro ⟨hA',hB'⟩ i hi
      exact ⟨hA' i hi,hB' i hi⟩
    · intro h
      exact ⟨fun i hi=>(h i hi).1,fun i hi=>(h i hi).2⟩
  rw [he,volume_pi_pi]
  simp_rw [noiseLaw,Measure.smul_apply,Measure.restrict_apply (hA _),smul_eq_mul,
    Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ←ENNReal.ofReal_pow (by positivity : 0≤b⁻¹),inv_pow] <;> rfl

/-- Literal translation of normalized cube noise by an actual grid site. -/
theorem translated_noise_apply {n : ℕ} {b : ℝ} (hb : 0<b) (y : Point n)
    {E : Set (Point n)} (hE : MeasurableSet E) :
    noiseVectorLaw n b ((fun u=>y+u) ⁻¹' E)=
      ENNReal.ofReal ((b^n)⁻¹)*volume (E∩cube b y) := by
  have hf : Measurable (fun u : Point n=>y+u) := measurable_const.add measurable_id
  rw [noiseVectorLaw_eq hb,Measure.smul_apply,Measure.restrict_apply (hf hE),smul_eq_mul]
  have he : (fun u=>y+u) ⁻¹' E ∩ cube b (0:Point n)=
      (fun u=>y+u) ⁻¹' (E∩cube b y) := by
    ext u
    constructor <;> rintro ⟨h₁,h₂⟩ <;> refine ⟨h₁,?_⟩
    · intro i hi
      obtain ⟨hl,hu⟩ := h₂ i hi
      simp at hl hu
      change y i-b/2≤y i+u i ∧ y i+u i≤y i+b/2
      exact ⟨by linarith,by linarith⟩
    · intro i hi
      obtain ⟨hl,hu⟩ := h₂ i hi
      simp at hl hu
      have h : -b/2≤u i ∧ u i≤b/2 := ⟨by linarith,by linarith⟩
      simpa only [Pi.zero_apply,zero_sub,zero_add,neg_div,Set.mem_Icc] using h
  rw [he]
  have hmap := (measurePreserving_add_left (volume : Measure (Point n)) y).map_eq
  rw [←Measure.map_apply hf (hE.inter (cube_measurable b y)),hmap]

/-- Generic actual finite-Dirac product receiver; isolate Fubini from
the dependent Pi/grid elaboration. -/
theorem finiteDirac_prod_apply {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace Ω]
    (ν : Measure Ω) [SFinite ν] (w : ι→ℝ≥0∞)
    {E : Set (ι×Ω)} (hE : MeasurableSet E) :
    ((∑ k : ι,w k • Measure.dirac k).prod ν) E =
      ∑ k : ι,w k*ν (Prod.mk k ⁻¹' E) := by
  rw [←Measure.sum_fintype (fun k : ι=>w k • Measure.dirac k),Measure.prod_sum_left,
    Measure.sum_apply _ hE,tsum_fintype]
  apply Finset.sum_congr rfl
  intro k _
  rw [Measure.prod_smul_left,Measure.dirac_prod,smul_apply,
    Measure.map_apply measurable_prodMk_left hE,smul_eq_mul]

/-- Exact mass of the sampled fixed grid as a finite sum of translated
noise masses. -/
theorem fixed_grid_sample_mass_sum {n m : ℕ} (hm : 0<m) {b : ℝ} (hb : 0<b)
    (d : Point n) {E : Set (Point n)} (hE : MeasurableSet E) :
    ((siteVectorLaw n m).prod (noiseVectorLaw n b))
      ((fun ku : Label n m×Point n=>gridPoint d ku.1+ku.2) ⁻¹' E)=
    ∑ k : Label n m,weight n m*
      (ENNReal.ofReal ((b^n)⁻¹)*volume (E∩cube b (gridPoint d k))) := by
  letI : IsProbabilityMeasure (noiseLaw b) := ⟨noise_mass hb⟩
  letI (i : Fin n) : IsProbabilityMeasure (noiseLaw b) := inferInstance
  letI : IsProbabilityMeasure (noiseVectorLaw n b) := by
    unfold noiseVectorLaw
    infer_instance
  let f (ku : Label n m×Point n) := gridPoint d ku.1+ku.2
  have hf : Measurable f :=
    (measurable_of_finite (gridPoint d)).comp measurable_fst |>.add measurable_snd
  let T : Set (Label n m×Point n) := f ⁻¹' E
  have hT : MeasurableSet T := hf hE
  change ((siteVectorLaw n m).prod (noiseVectorLaw n b)) T=_
  calc
    _ = ∑ k : Label n m,weight n m*noiseVectorLaw n b (Prod.mk k ⁻¹' T) := by
      rw [siteVectorLaw_sum hm]
      exact finiteDirac_prod_apply (noiseVectorLaw n b) (fun _=>weight n m) hT
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      congr 1
      change noiseVectorLaw n b ((fun u=>gridPoint d k+u) ⁻¹' E)=_
      exact translated_noise_apply hb _ hE

/-- Actual cube-average density of the finite atomic grid. -/
theorem gridAverage_indicator_sum {n m : ℕ} {b : ℝ} (hb : 0<b)
    (d : Point n) (x : Point n) :
    measureAverage (gridMeasure m d) b x=
      ∑ k : Label n m,(cube b (gridPoint d k)).indicator
        (fun _=>weight n m*ENNReal.ofReal ((b^n)⁻¹)) x := by
  have hsymm (x y : Point n) : y∈cube b x ↔ x∈cube b y := by
    constructor <;> intro h i hi <;> obtain ⟨hl,hu⟩:=h i hi <;>
      exact ⟨by linarith,by linarith⟩
  unfold measureAverage gridMeasure
  rw [FunLike.coe_sum,Finset.sum_apply,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [Measure.smul_apply,smul_eq_mul,
    Measure.dirac_apply' _ (cube_measurable b x)]
  simp only [Set.indicator_apply,Pi.one_apply]
  by_cases hk : gridPoint d k∈cube b x
  · have hk' := (hsymm x _).mp hk
    simp [hk,hk',ENNReal.ofReal_inv_of_pos (pow_pos hb _)]
  · have hk' : x∉cube b (gridPoint d k) := fun h=>hk ((hsymm x _).mpr h)
    simp [hk,hk']

/-- Integrate this literal density over an arbitrary measurable set. -/
theorem fixed_grid_average_integral_sum {n m : ℕ} {b : ℝ} (hb : 0<b)
    (d : Point n) {E : Set (Point n)} (hE : MeasurableSet E) :
    (∫⁻ x in E,measureAverage (gridMeasure m d) b x ∂volume)=
      ∑ k : Label n m,weight n m*
        (ENNReal.ofReal ((b^n)⁻¹)*volume (E∩cube b (gridPoint d k))) := by
  let F (k : Label n m) : Point n→ℝ≥0∞ :=
    (cube b (gridPoint d k)).indicator (fun _=>weight n m*ENNReal.ofReal ((b^n)⁻¹))
  have hf (k : Label n m) : Measurable (F k) :=
    measurable_const.indicator (cube_measurable b (gridPoint d k))
  have he : (fun x=>measureAverage (gridMeasure m d) b x)=(fun x=>∑ k : Label n m,F k x) :=
    funext (gridAverage_indicator_sum hb d)
  rw [he,lintegral_finsetSum' _ (fun k _=>(hf k).aemeasurable)]
  apply Finset.sum_congr rfl
  intro k _
  unfold F
  rw [lintegral_indicator_const (cube_measurable b (gridPoint d k)),
    Measure.restrict_apply (cube_measurable b (gridPoint d k))]
  rw [inter_comm]
  ring

/-- The fixed-spacing sample law has exactly the true grid averaging density. -/
theorem fixed_grid_sample_density {n m : ℕ} (hm : 0<m) {b : ℝ} (hb : 0<b)
    (d : Point n) {E : Set (Point n)} (hE : MeasurableSet E) :
    ((siteVectorLaw n m).prod (noiseVectorLaw n b))
      ((fun ku : Label n m×Point n=>gridPoint d ku.1+ku.2) ⁻¹' E)=
        ∫⁻ x in E,measureAverage (gridMeasure m d) b x ∂volume :=
  (fixed_grid_sample_mass_sum hm hb d hE).trans (fixed_grid_average_integral_sum hb d hE).symm

/-- The actual sampled grid average is measurable jointly in the
spacing vector and the center. -/
theorem gridAverage_joint_measurable (n m j : ℕ) :
    Measurable (fun z : Point n×Point n=>
      measureAverage (gridMeasure m (spacingVector z.1)) (side n j) z.2) := by
  have hs (i : Fin n) : Measurable (fun z : Point n×Point n=>spacingVector z.1 i) := by
    unfold spacingVector
    simp_rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    fun_prop
  have hc (i : Fin n) : Measurable (fun z : Point n×Point n=>
      capture m (spacingVector z.1 i) (side n j) (z.2 i)) :=
    capture_measurable m (hs i) measurable_const ((measurable_pi_apply i).comp measurable_snd)
  have hprod : Measurable (fun z : Point n×Point n=>
      ∏ i,capture m (spacingVector z.1 i) (side n j) (z.2 i)) :=
    Finset.measurable_prod _ (fun i _=>hc i)
  unfold measureAverage
  simp_rw [gridMeasure_cube]
  exact measurable_const.mul ((measurable_of_countable (fun k : ℕ=>(k:ℝ≥0∞))).comp hprod)
    |>.div_const _

theorem spatialDoubleCount_measurable (n m j : ℕ) :
    Measurable (fun z : Point n×Point n=>
      (spatialDoubleCoords m (spacingVector z.1) (side n j) z.2).card) := by
  have hsum : (fun z : Point n×Point n=>
      (spatialDoubleCoords m (spacingVector z.1) (side n j) z.2).card) =
      fun z=>∑ i : Fin n,if capture m (spacingVector z.1 i) (side n j) (z.2 i)=2
        then (1:ℕ) else 0 := by
    funext z
    unfold spatialDoubleCoords
    rw [←Finset.sum_filter,Finset.sum_const]
    simp
  rw [hsum]
  apply Finset.measurable_sum
  intro i _
  have hs : Measurable (fun z : Point n×Point n=>spacingVector z.1 i) := by
    unfold spacingVector
    simp_rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    fun_prop
  exact Measurable.ite ((capture_measurable m hs measurable_const
    ((measurable_pi_apply i).comp measurable_snd)) (measurableSet_singleton 2))
    measurable_const measurable_const

def jointLate (n m j : ℕ) : Set (Point n×Point n) :=
    {z | z.2∈lateEvent (m:=m) j (spacingVector z.1)}

theorem jointLate_measurable (n m j : ℕ) : MeasurableSet (jointLate n m j) := by
  have hpos : MeasurableSet {z : Point n×Point n |
      0 < measureAverage (gridMeasure m (spacingVector z.1)) (side n j) z.2} :=
    measurableSet_lt measurable_const (gridAverage_joint_measurable n m j)
  have hcount : MeasurableSet {z : Point n×Point n |
      (spatialDoubleCoords m (spacingVector z.1) (side n j) z.2).card=j} :=
    spatialDoubleCount_measurable n m j (measurableSet_singleton _)
  let A (h : ℕ) := {z : Point n×Point n | 1≤h → j+h≤lastScale n m →
      (spatialDoubleCoords m (spacingVector z.1) (side n (j+h)) z.2).card<j+h}
  have hA (h : ℕ) : MeasurableSet (A h) := by
    by_cases hh : 1≤h ∧ j+h≤lastScale n m
    · have he : A h = {z : Point n×Point n |
          (spatialDoubleCoords m (spacingVector z.1) (side n (j+h)) z.2).card<j+h} := by
        ext z; simp [A,hh.1,hh.2]
      rw [he]
      exact measurableSet_lt (spatialDoubleCount_measurable n m (j+h)) measurable_const
    · have he : A h=Set.univ := by
        ext z
        constructor
        · intro _; exact Set.mem_univ _
        · intro _
          change 1≤h→j+h≤lastScale n m→_
          intro hh₁ hh₂
          exact (hh ⟨hh₁,hh₂⟩).elim
      rw [he];exact MeasurableSet.univ
  have he : jointLate n m j =
      ({z : Point n×Point n | 0<measureAverage (gridMeasure m (spacingVector z.1)) (side n j) z.2} ∩
        {z : Point n×Point n | (spatialDoubleCoords m (spacingVector z.1) (side n j) z.2).card=j}) ∩
      ⋂ h,A h := by
    ext z
    simp [jointLate,lateEvent,spatialDoubleCoords,A,and_assoc]
  rw [he]
  exact (hpos.inter hcount).inter (MeasurableSet.iInter hA)

theorem lateEvent_measurable_of_logSpacing {n m j : ℕ} (s : Point n) :
    MeasurableSet (lateEvent (m:=m) j (spacingVector s)) :=
  measurable_prodMk_left (jointLate_measurable n m j)

/-- Actual sampling at one side, using the two true arrow-product
measure-preserving rearrangements. -/
theorem jointLate_measure_integral {n m j : ℕ} (hm : 4≤m) :
    jointLaw n m j (actualLateEvent (m:=m) j)=
      ∫⁻ s, ∫⁻ x in lateEvent (m:=m) j (spacingVector s),
        measureAverage (gridMeasure m (spacingVector s)) (side n j) x ∂volume
        ∂spacingVectorLaw n m := by
  let b := side n j
  letI : IsProbabilityMeasure (spacingLaw m) := spacing_probability hm
  letI : IsProbabilityMeasure (siteLaw m) := ⟨site_mass (by omega)⟩
  letI : IsProbabilityMeasure (noiseLaw b) := ⟨noise_mass (side_pos _ _)⟩
  letI : IsProbabilityMeasure ((siteLaw m).prod (noiseLaw b)) := inferInstance
  letI (i : Fin n) : IsProbabilityMeasure (spacingLaw m) := inferInstance
  letI (i : Fin n) : IsProbabilityMeasure (siteLaw m) := inferInstance
  letI (i : Fin n) : IsProbabilityMeasure (noiseLaw b) := inferInstance
  letI (i : Fin n) : IsProbabilityMeasure ((siteLaw m).prod (noiseLaw b)) := inferInstance
  letI : IsProbabilityMeasure (Measure.pi fun _ : Fin n=>(siteLaw m).prod (noiseLaw b)) := inferInstance
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ (Fin m×ℝ) (Fin n)
  let G (z : Point n×(Fin n→Fin m×ℝ)) : Point n×Point n :=
    (z.1,fun i=>(z.2 i).1.val*(spacingVector z.1 i)+(z.2 i).2)
  have hG : Measurable G := by
    unfold G spacingVector
    simp_rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    fun_prop
  let E := G ⁻¹' jointLate n m j
  have hE : MeasurableSet E := hG (jointLate_measurable _ _ _)
  have he : actualLateEvent (n:=n) (m:=m) j = e ⁻¹' E := by
    ext w
    rfl
  have hpres := measurePreserving_arrowProdEquivProdArrow ℝ (Fin m×ℝ) (Fin n)
    (fun _=>spacingLaw m) (fun _=>(siteLaw m).prod (noiseLaw b))
  rw [he,←Measure.map_apply e.measurable hE]
  change (Measure.map e (jointLaw n m j)) E=_
  rw [show Measure.map e (jointLaw n m j)=
      (spacingVectorLaw n m).prod (Measure.pi fun _ : Fin n=>(siteLaw m).prod (noiseLaw b))
      from hpres.map_eq,Measure.prod_apply hE]
  apply lintegral_congr
  intro s
  let e' := MeasurableEquiv.arrowProdEquivProdArrow (Fin m) ℝ (Fin n)
  let B : Set (Label n m×Point n) :=
    (fun ku=>gridPoint (spacingVector s) ku.1+ku.2) ⁻¹'
      lateEvent (m:=m) j (spacingVector s)
  have hB : MeasurableSet B :=
    ((measurable_of_finite (gridPoint (spacingVector s))).comp measurable_fst
      |>.add measurable_snd) (lateEvent_measurable_of_logSpacing s)
  have he' : Prod.mk s ⁻¹' E = e' ⁻¹' B := by ext w;rfl
  have hpres' := measurePreserving_arrowProdEquivProdArrow (Fin m) ℝ (Fin n)
    (fun _=>siteLaw m) (fun _=>noiseLaw b)
  rw [he',←Measure.map_apply e'.measurable hB,hpres'.map_eq]
  exact fixed_grid_sample_density (by omega) (side_pos _ _) _
    (lateEvent_measurable_of_logSpacing s)

/-- Under its own last-level event, the actual finite-grid average is
exactly the original atomic mass m^{-n}. -/
theorem lateEvent_average_eq {n m j : ℕ} (hn : 0<n) (hm : 4≤m)
    (hj : j≤lastScale n m) {d : Point n} (hd : validSpacing m d)
    {x : Point n} (hx : x∈lateEvent (m:=m) j d) :
    measureAverage (gridMeasure m d) (side n j) x=weight n m := by
  have h := positive_gridAverage_formula hn hm hd hj hx.1
  have hc : (spatialDoubleCoords m d (side n j) x).card=j := hx.2.1
  have h2 : (2:ℝ≥0∞)^j≠0 := by positivity
  have htop : (2:ℝ≥0∞)^j≠∞ := by finiteness
  rw [hc,mul_div_assoc,ENNReal.div_self h2 htop,mul_one] at h
  exact h

theorem jointLate_volume_identity {n m j : ℕ} (hn : 0<n) (hm : 4≤m)
    (hj : j≤lastScale n m) :
    jointLaw n m j (actualLateEvent (m:=m) j)=
      ∫⁻ s,weight n m*volume (lateEvent (m:=m) j (spacingVector s))
        ∂spacingVectorLaw n m := by
  rw [jointLate_measure_integral hm]
  apply lintegral_congr_ae
  filter_upwards [spacingVector_validAE n m hm] with s hs
  have he : measureAverage (gridMeasure m (spacingVector s)) (side n j) =ᵐ[
      volume.restrict (lateEvent (m:=m) j (spacingVector s))] (fun _=>weight n m) := by
    filter_upwards [ae_restrict_mem (lateEvent_measurable_of_logSpacing s)] with x hx
    exact lateEvent_average_eq hn hm hj hs hx
  rw [lintegral_congr_ae he,lintegral_const,Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter]


/-- Exact averaging inequality, equation (2.2) of the public v1 paper:
the sum of true sampled last-level probabilities is dominated by the
actual supremum over deterministic grid spacings. -/
theorem gridBest_ge_jointLate_sum {n m : ℕ} (hn : 0<n) (hm : 4≤m) :
    (∑ j∈range (lastScale n m+1),jointLaw n m j (actualLateEvent (m:=m) j))≤
      gridBest n m := by
  let R := range (lastScale n m+1)
  letI (i : Fin n) : IsProbabilityMeasure (spacingLaw m) := spacing_probability hm
  letI : IsProbabilityMeasure (spacingVectorLaw n m) := by
    unfold spacingVectorLaw; infer_instance
  have he (j : ℕ) (hj : j∈R) :
      jointLaw n m j (actualLateEvent (m:=m) j)=
      ∫⁻ s,weight n m*volume (lateEvent (m:=m) j (spacingVector s))
        ∂spacingVectorLaw n m :=
    jointLate_volume_identity hn hm (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  rw [Finset.sum_congr rfl he]
  have hmeas (j : ℕ) : Measurable (fun s : Point n=>
      weight n m*volume (lateEvent (m:=m) j (spacingVector s))) :=
    measurable_const.mul (measurable_measure_prodMk_left (jointLate_measurable n m j))
  rw [←lintegral_finsetSum' _ (fun j _=>(hmeas j).aemeasurable)]
  have hbound : ∀ᵐ s ∂spacingVectorLaw n m,
      (∑ j∈R,weight n m*volume (lateEvent (m:=m) j (spacingVector s)))≤gridBest n m := by
    filter_upwards [spacingVector_validAE n m hm] with s hs
    rw [←Finset.mul_sum]
    have hd : PairwiseDisjoint (↑R : Set ℕ) (fun j=>lateEvent (m:=m) j (spacingVector s)) := by
      intro j hj k hk hne
      rcases lt_or_gt_of_ne hne with h|h
      · exact lateEvent_disjoint _ h (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
      · exact (lateEvent_disjoint _ h (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).symm
    rw [←measure_biUnion_finset hd (fun j _=>lateEvent_measurable_of_logSpacing s)]
    have hsub : (⋃ j∈R,lateEvent (m:=m) j (spacingVector s))⊆
        gridLevel m (spacingVector s) := by
      intro x hx
      simp only [mem_iUnion] at hx
      obtain ⟨j,hj,hx⟩ := hx
      exact lateEvent_subset_level hn hm hs (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hx
    exact (mul_le_mul_right (measure_mono hsub) _).trans
      (le_iSup_of_le (spacingVector s) (le_iSup_of_le hs le_rfl))
  refine (lintegral_mono_ae hbound).trans_eq ?_
  rw [lintegral_const,measure_univ,mul_one]

end GridSqrt
