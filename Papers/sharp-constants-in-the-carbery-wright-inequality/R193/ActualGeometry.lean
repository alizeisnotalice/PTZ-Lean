import R193.ActualAffine
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Actual finite-dimensional objects for the polynomial statement in R193 v5.
Fradelizi's geometric comparison is named as a missing external bridge, not
introduced as an axiom. The simplex and its volume realization are actual. -/
namespace R193.Actual
open MeasureTheory Set Real Filter Topology
open scoped ENNReal Pointwise BigOperators

abbrev RealCoords (n : ℕ) := Fin n → ℝ

/-- Finite coefficient family in a real normed vector space. This expresses
actual Banach-valued polynomials, not only scalar-valued measurable functions. -/
abbrev VectorPolynomial (n : ℕ) (E : Type*) [Zero E] := (Fin n →₀ ℕ) →₀ E

noncomputable def vpEval {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : VectorPolynomial n E) (x : RealCoords n) : E :=
  ∑ m ∈ P.support, (∏ i : Fin n, x i ^ m i) • P m

def vpDegreeLE {n : ℕ} {E : Type*} [Zero E]
    (P : VectorPolynomial n E) (k : ℕ) : Prop :=
  ∀ m ∈ P.support, (∑ i : Fin n, m i) ≤ k

lemma vpEval_continuous {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : VectorPolynomial n E) : Continuous (vpEval P) := by
  unfold vpEval
  apply continuous_finset_sum
  intro m hm
  fun_prop

noncomputable def vpSize {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : VectorPolynomial n E) (x : RealCoords n) : ℝ := ‖vpEval P x‖

lemma vpSize_measurable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : VectorPolynomial n E) : Measurable (vpSize P) :=
  (vpEval_continuous P).norm.measurable

/-- Standard compact-set form of log concavity of a finite Borel measure.
The geometric comparison for this class is still to be formalized. -/
def LogConcaveMeasure {n : ℕ} (μ : Measure (RealCoords n)) : Prop :=
  ∀ (A B : Set (RealCoords n)), IsCompact A → IsCompact B →
    ∀ s : ℝ, 0 < s → s < 1 →
      (μ.real A)^(1-s)*(μ.real B)^s ≤ μ.real ((1-s) • A + s • B)

def IsConvexBody {n : ℕ} (K : Set (RealCoords n)) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

noncomputable def normalizedVolume {n : ℕ} (K : Set (RealCoords n)) :=
  ((volume : Measure (RealCoords n)) K)⁻¹ • ((volume : Measure (RealCoords n)).restrict K)

theorem normalizedVolume_probability {n : ℕ} {K : Set (RealCoords n)} (hK : IsConvexBody K) :
    IsProbabilityMeasure (normalizedVolume K) := by
  have hpos : 0 < (volume : Measure (RealCoords n)) K :=
    (isOpen_interior.measure_pos volume hK.2.2).trans_le (measure_mono interior_subset)
  have hfin := hK.1.measure_ne_top (μ:=(volume : Measure (RealCoords n)))
  constructor
  rw [normalizedVolume, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply MeasurableSet.univ, univ_inter,
    ENNReal.inv_mul_cancel hpos.ne' hfin]

/-- Full-dimensional simplex in ℝ^n: origin and n coordinate vectors. -/
def solidSimplex (n : ℕ) : Set (RealCoords n) :=
  {x | (∀ i, 0≤x i) ∧ ∑ i, x i ≤ 1}

lemma solidSimplex_closed (n : ℕ) : IsClosed (solidSimplex n) := by
  have h : solidSimplex n =
      (⋂ i : Fin n, {x : RealCoords n | 0≤x i}) ∩ {x | ∑ i, x i ≤ 1} := by
    ext x
    simp [solidSimplex]
  rw [h]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le (by fun_prop) continuous_const)

lemma solidSimplex_subset_box (n : ℕ) :
    solidSimplex n ⊆ Icc (0 : RealCoords n) (fun _ => 1) := by
  intro x hx
  have h0 : ∀ i, 0≤x i := hx.1
  have hsum : ∑ i, x i ≤ 1 := hx.2
  constructor
  · exact h0
  · intro i
    exact (Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)).trans hsum

lemma solidSimplex_compact (n : ℕ) : IsCompact (solidSimplex n) :=
  isCompact_Icc.of_isClosed_subset (solidSimplex_closed n) (solidSimplex_subset_box n)

lemma solidSimplex_convex (n : ℕ) : Convex ℝ (solidSimplex n) := by
  intro x hx y hy a b ha hb hab
  have hx0 : ∀ i, 0 ≤ x i := hx.1
  have hy0 : ∀ i, 0 ≤ y i := hy.1
  have hxs : ∑ i, x i ≤ 1 := hx.2
  have hys : ∑ i, y i ≤ 1 := hy.2
  constructor
  · intro i
    change 0≤a*x i+b*y i
    exact add_nonneg (mul_nonneg ha (hx0 i)) (mul_nonneg hb (hy0 i))
  · change ∑ i : Fin n, (a*x i+b*y i) ≤ 1
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    nlinarith

lemma solidSimplex_interior {n : ℕ} (hn : 1≤n) : (interior (solidSimplex n)).Nonempty := by
  let U : Set (RealCoords n) := {x | (∀ i, 0<x i) ∧ ∑ i, x i < 1}
  have hU : IsOpen U := by
    rw [show U=(⋂ i : Fin n,{x : RealCoords n | 0<x i}) ∩ {x | ∑ i, x i<1} by ext x; simp [U]]
    exact (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)).inter
      (isOpen_lt (by fun_prop) continuous_const)
  have hsub : U ⊆ solidSimplex n := fun x hx => ⟨fun i => (hx.1 i).le,hx.2.le⟩
  let x : RealCoords n := fun _ => 1/(2*(n:ℝ))
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hx : x ∈ U := by
    constructor
    · intro i
      dsimp [x]
      positivity
    · change (∑ i : Fin n, 1/(2*(n:ℝ))) < 1
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      have he : (n:ℝ)*(1/(2*(n:ℝ)))=1/2 := by field_simp; ring
      rw [he]
      norm_num
  exact ⟨x,mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hU.mem_nhds hx) hsub)⟩

theorem solidSimplex_isConvexBody {n : ℕ} (hn : 1≤n) : IsConvexBody (solidSimplex n) :=
  ⟨solidSimplex_compact n,solidSimplex_convex n,solidSimplex_interior hn⟩



noncomputable def coordUnit {n : ℕ} (i : Fin n) : RealCoords n :=
  fun j => if j=i then 1 else 0

lemma coordUnit_nonneg {n : ℕ} (i j : Fin n) : 0 ≤ coordUnit i j := by
  unfold coordUnit
  split_ifs <;> norm_num

lemma coordUnit_sum {n : ℕ} (i : Fin n) : ∑ j, coordUnit i j = 1 := by
  simp [coordUnit]

theorem simplex_slice_homothety {n : ℕ} (i : Fin n) {a : ℝ}
    (ha0 : 0≤a) (ha1 : a<1) :
    {x : RealCoords n | a ≤ x i} ∩ solidSimplex n =
      (a • coordUnit i) +ᵥ ((1-a) • solidSimplex n) := by
  have hc : 0<1-a := sub_pos.mpr ha1
  ext x
  constructor
  · intro hx
    have hxi : a ≤ x i := hx.1
    have hx0 : ∀ j, 0≤x j := hx.2.1
    have hxs : ∑ j, x j ≤ 1 := hx.2.2
    let y : RealCoords n := fun j => (x j-a*coordUnit i j)/(1-a)
    have hy : y ∈ solidSimplex n := by
      constructor
      · intro j
        dsimp [y]
        apply div_nonneg _ hc.le
        by_cases h : j=i
        · subst j; simpa [coordUnit] using sub_nonneg.mpr hxi
        · simpa [coordUnit,h] using hx0 j
      · change ∑ j : Fin n, (x j-a*coordUnit i j)/(1-a) ≤ 1
        rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, coordUnit_sum, mul_one]
        exact (div_le_one hc).mpr (by linarith)
    rw [Set.mem_vadd_set]
    refine ⟨(1-a) • y,Set.smul_mem_smul_set hy,?_⟩
    ext j
    change a*coordUnit i j+(1-a)*y j=x j
    dsimp [y]
    field_simp [hc.ne']
  · rw [Set.mem_vadd_set]
    rintro ⟨z,hz,hez⟩
    rw [Set.mem_smul_set] at hz
    obtain ⟨y,hy,rfl⟩ := hz
    rw [← hez]
    have hy0 : ∀ j,0≤y j := hy.1
    have hys : ∑ j,y j≤1 := hy.2
    constructor
    · change a ≤ a*coordUnit i i+(1-a)*y i
      simp [coordUnit]
      exact mul_nonneg hc.le (hy0 i)
    · constructor
      · intro j
        change 0≤a*coordUnit i j+(1-a)*y j
        exact add_nonneg (mul_nonneg ha0 (coordUnit_nonneg _ _)) (mul_nonneg hc.le (hy0 j))
      · change ∑ j : Fin n,(a*coordUnit i j+(1-a)*y j)≤1
        rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,coordUnit_sum,mul_one]
        nlinarith

lemma simplex_slice_one {n : ℕ} (i : Fin n) :
    {x : RealCoords n | 1 ≤ x i} ∩ solidSimplex n ⊆ {coordUnit i} := by
  intro x hx
  have hxi : 1≤x i := hx.1
  have hx0 : ∀ j, 0≤x j := hx.2.1
  have hxs : ∑ j, x j≤1 := hx.2.2
  have hbox := solidSimplex_subset_box n hx.2
  have hex : x i=1 := le_antisymm (hbox.2 i) hxi
  change x = coordUnit i
  ext j
  by_cases hj : j=i
  · subst j; simp [hex,coordUnit]
  · have hle : x i+x j ≤ ∑ k : Fin n,x k := by
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg (s := {i,j}) (t:=Finset.univ)
        (f:=x) (Finset.subset_univ _) (fun k _ _ => hx0 k)
      have hne : i≠j := Ne.symm hj
      simpa [Finset.sum_pair hne] using hsum
    have hz : x j=0 := by linarith [hx0 j]
    simp [coordUnit,hj,hz]

lemma simplex_slice_volume {n : ℕ} (i : Fin n) {a : ℝ} (ha0 : 0≤a) (ha1 : a<1) :
    (volume : Measure (RealCoords n)) ({x | a ≤ x i} ∩ solidSimplex n) =
      ENNReal.ofReal ((1-a)^n) * volume (solidSimplex n) := by
  rw [simplex_slice_homothety i ha0 ha1, measure_vadd,
      Measure.addHaar_smul_of_nonneg volume (sub_nonneg.mpr ha1.le),
      Module.finrank_pi,Fintype.card_fin]

instance simplexLaw_noAtoms (n : ℕ) : NoAtoms (simplexLaw n) := by
  unfold simplexLaw densityLaw
  infer_instance

/-- Real distributional identity: the model measure is exactly the first
scaled coordinate law on a full-dimensional convex body in ℝ^n. -/
theorem actual_simplex_marginal {n : ℕ} (hn : 1≤n) (i : Fin n) :
    Measure.map (fun x : RealCoords n => (n:ℝ)*x i) (normalizedVolume (solidSimplex n)) =
      simplexLaw n := by
  letI := normalizedVolume_probability (solidSimplex_isConvexBody hn)
  letI := simplexLaw_probability hn
  letI : Nonempty (Fin n) := ⟨i⟩
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hn0 : n≠0 := by omega
  have hpos : 0 < (volume : Measure (RealCoords n)) (solidSimplex n) :=
    (isOpen_interior.measure_pos volume (solidSimplex_interior hn)).trans_le (measure_mono interior_subset)
  have hfin : volume (solidSimplex n) ≠ ⊤ := (solidSimplex_compact n).measure_ne_top
  have hm : Measurable (fun x : RealCoords n => (n:ℝ)*x i) := by fun_prop
  apply Measure.ext_of_Ici
  intro t
  rw [Measure.map_apply hm measurableSet_Ici,normalizedVolume,Measure.smul_apply,smul_eq_mul,
    Measure.restrict_apply (hm measurableSet_Ici)]
  have hpre : (fun x : RealCoords n => (n:ℝ)*x i) ⁻¹' Ici t = {x | t/(n:ℝ) ≤ x i} := by
    ext x
    simp only [mem_preimage,mem_Ici,mem_setOf_eq]
    rw [div_le_iff₀ hn',mul_comm]
  rw [hpre]
  have htail : (simplexLaw n) (Ici t) = ENNReal.ofReal (simplexSurv n t) := by
    have h1 : (simplexLaw n) (Ici t) = (simplexLaw n) (Ioi t) := by
      apply measure_congr
      have hae : ∀ᵐ w ∂simplexLaw n, w ≠ t := by
        rw [ae_iff]
        simpa using (measure_singleton t : (simplexLaw n) {t}=0)
      filter_upwards [hae] with w hw
      apply propext
      exact le_iff_lt_or_eq.trans (or_iff_left_of_imp (fun heq => (hw heq.symm).elim))
    rw [h1,← ENNReal.ofReal_toReal (measure_ne_top (simplexLaw n) _)]
    exact congrArg ENNReal.ofReal (simplexLaw_survival hn t)
  rw [htail]
  by_cases ht : t≤0
  · have hs : {x : RealCoords n | t/(n:ℝ) ≤ x i} ∩ solidSimplex n = solidSimplex n := by
      exact inter_eq_right.mpr (fun x hx =>
        (div_nonpos_of_nonpos_of_nonneg ht hn'.le).trans (hx.1 i))
    rw [hs, ENNReal.inv_mul_cancel hpos.ne' hfin, simplexSurv]
    simp [ht]
  · have ht0 : 0<t := lt_of_not_ge ht
    by_cases htn : t<(n:ℝ)
    · have ha0 : 0≤t/(n:ℝ) := div_nonneg ht0.le hn'.le
      have ha1 : t/(n:ℝ)<1 := (div_lt_one hn').mpr htn
      rw [simplex_slice_volume i ha0 ha1, simplexSurv_eq ht0.le, max_eq_right (sub_nonneg.mpr ha1.le)]
      rw [← mul_assoc, mul_comm ((volume (solidSimplex n))⁻¹), mul_assoc,
        ENNReal.inv_mul_cancel hpos.ne' hfin, mul_one]
    · have hge : (n:ℝ)≤t := le_of_not_gt htn
      have hsubset : {x : RealCoords n | t/(n:ℝ) ≤ x i} ∩ solidSimplex n ⊆ {coordUnit i} :=
        fun x hx => simplex_slice_one i ⟨((one_le_div hn').mpr hge).trans hx.1,hx.2⟩
      have hzero : (volume : Measure (RealCoords n)) ({x | t/(n:ℝ) ≤ x i} ∩ solidSimplex n)=0 :=
        measure_mono_null hsubset (measure_singleton _)
      rw [hzero,mul_zero,simplexSurv_eq ht0.le,
        max_eq_left (sub_nonpos.mpr ((one_le_div hn').mpr hge)),zero_pow hn0,ENNReal.ofReal_zero]



noncomputable def coordExponentEmbedding {n : ℕ} (i : Fin n) : ℕ ↪ (Fin n →₀ ℕ) :=
  ⟨Finsupp.single i,Finsupp.single_injective i⟩

noncomputable def coordLift {n : ℕ} (i : Fin n) (P : Polynomial ℝ) : VectorPolynomial n ℝ :=
  Finsupp.embDomain (coordExponentEmbedding i) P.toFinsupp

lemma coordLift_eval {n : ℕ} (i : Fin n) (P : Polynomial ℝ) (x : RealCoords n) :
    vpEval (coordLift i P) x = P.eval (x i) := by
  classical
  change (coordLift i P).sum (fun m a => (∏ j : Fin n,x j ^ m j) * a) = _
  unfold coordLift
  rw [Finsupp.sum_embDomain,Polynomial.eval_eq_sum]
  change P.toFinsupp.sum (fun e a => (∏ j : Fin n,x j ^ (coordExponentEmbedding i e) j) * a) = P.toFinsupp.sum (fun e a => a * x i ^ e)
  apply Finsupp.sum_congr
  intro e he
  have hprod : (∏ j : Fin n,x j ^ (coordExponentEmbedding i e) j) = (x i)^e := by
    change (∏ j : Fin n,x j ^ (Finsupp.single i e) j) = _
    calc
      _ = ∏ j : Fin n, if j=i then x j^e else 1 := by
        apply Finset.prod_congr rfl
        intro j hj
        by_cases h : j=i
        · subst j; simp
        · simp [Finsupp.single_apply,h,Ne.symm h]
      _ = _ := by rw [Finset.prod_ite_eq',if_pos (Finset.mem_univ i)]
  rw [hprod,mul_comm]

lemma coordLift_degreeLE {n : ℕ} (i : Fin n) (P : Polynomial ℝ) {k : ℕ}
    (hP : P.natDegree≤k) : vpDegreeLE (coordLift i P) k := by
  intro m hm
  rw [coordLift,Finsupp.support_embDomain] at hm
  obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp hm
  have hsum : (∑ j : Fin n,(coordExponentEmbedding i e) j)=e := by
    change (∑ j : Fin n,(Finsupp.single i e) j)=e
    simp [Finsupp.single_apply]
  rw [hsum]
  exact (Polynomial.le_natDegree_of_mem_supp e he).trans hP

noncomputable def scaledCoordLift {n : ℕ} (i : Fin n) (P : Polynomial ℝ) :
    VectorPolynomial n ℝ :=
  coordLift i (P.comp (Polynomial.C (n:ℝ)*Polynomial.X))

lemma scaledCoordLift_eval {n : ℕ} (i : Fin n) (P : Polynomial ℝ) (x : RealCoords n) :
    vpEval (scaledCoordLift i P) x = P.eval ((n:ℝ)*x i) := by
  simp [scaledCoordLift,coordLift_eval]

lemma scaledCoordLift_degreeLE {n : ℕ} (i : Fin n) (P : Polynomial ℝ) {k : ℕ}
    (hP : P.natDegree≤k) : vpDegreeLE (scaledCoordLift i P) k := by
  apply coordLift_degreeLE
  have hdeg : (Polynomial.C (n:ℝ)*Polynomial.X).natDegree ≤ 1 := by
    have hh : (Polynomial.C (n:ℝ)*Polynomial.X).natDegree ≤
      (Polynomial.C (n:ℝ)).natDegree+(Polynomial.X : Polynomial ℝ).natDegree :=
      Polynomial.natDegree_mul_le
    simpa using hh
  calc
    _ ≤ P.natDegree*(Polynomial.C (n:ℝ)*Polynomial.X).natDegree := Polynomial.natDegree_comp_le
    _ ≤ k*1 := Nat.mul_le_mul hP hdeg
    _ = k := by simp

/-- Actual finite-dimensional convex-body upper-bound assertion for scalar
polynomials, used as hypothesis only when proving the *necessary* constant. -/
def UniformBodyScalarBound (n k : ℕ) (r C : ℝ) : Prop :=
  ∀ K : Set (RealCoords n), IsConvexBody K →
    ∀ P : VectorPolynomial n ℝ, vpDegreeLE P k → ∀ u > 0,
    Integrable (fun x => (vpSize P x)^r) (normalizedVolume K) →
    0 < momentNorm (normalizedVolume K) (vpSize P) r →
    (normalizedVolume K).real {x | vpSize P x≤u} ≤
      C*(u/momentNorm (normalizedVolume K) (vpSize P) r)^(1/(k:ℝ))

/-- Transfer scalar polynomial tests through the true simplex coordinate law. -/
theorem simplexScalarBound_of_body {n k : ℕ} (hn : 1≤n) {r C : ℝ}
    (hC : UniformBodyScalarBound n k r C) :
    UniformScalarBound (simplexLaw n) k r C := by
  let i : Fin n := ⟨0,by omega⟩
  let μ := normalizedVolume (solidSimplex n)
  have hmap : Measure.map (fun x : RealCoords n => (n:ℝ)*x i) μ = simplexLaw n :=
    actual_simplex_marginal hn i
  have hmeas : Measurable (fun x : RealCoords n => (n:ℝ)*x i) := by fun_prop
  intro P hP u hu hPi hN
  let Q := scaledCoordLift i P
  have hsize : ∀ x, vpSize Q x = |P.eval ((n:ℝ)*x i)| := by
    intro x
    simp [Q,vpSize,scaledCoordLift_eval,Real.norm_eq_abs]
  have hPM : Measurable (fun w : ℝ => |P.eval w|^r) := P.continuous.abs.measurable.pow_const r
  have hQi : Integrable (fun x => (vpSize Q x)^r) μ := by
    have h := (integrable_map_measure hPM.aestronglyMeasurable hmeas.aemeasurable).mp
      (show Integrable (fun w : ℝ => |P.eval w|^r) (Measure.map (fun x : RealCoords n => (n:ℝ)*x i) μ) by rw [hmap]; exact hPi)
    simpa only [Function.comp_def,hsize] using h
  have hN_eq : momentNorm μ (vpSize Q) r = momentNorm (simplexLaw n) (fun w => |P.eval w|) r := by
    unfold momentNorm
    simp_rw [hsize]
    rw [← integral_map hmeas.aemeasurable hPM.aestronglyMeasurable,hmap]
  have hset : μ.real {x | vpSize Q x≤u} = (simplexLaw n).real {w | |P.eval w|≤u} := by
    rw [← hmap,MeasureTheory.measureReal_def,MeasureTheory.measureReal_def,
      Measure.map_apply hmeas (measurableSet_le P.continuous.abs.measurable measurable_const)]
    have hs : {x | vpSize Q x≤u} = (fun x : RealCoords n => (n:ℝ)*x i) ⁻¹' {w | |P.eval w|≤u} := by
      ext x
      simp [hsize]
    rw [hs]
  have hb := hC (solidSimplex n) (solidSimplex_isConvexBody hn) Q
    (scaledCoordLift_degreeLE i P hP) u hu hQi (by change 0<momentNorm μ (vpSize Q) r; rwa [hN_eq])
  change μ.real {x | vpSize Q x≤u} ≤ C*(u/momentNorm μ (vpSize Q) r)^(1/(k:ℝ)) at hb
  rwa [hset,hN_eq] at hb

/-- Unconditional necessity of the true fixed-dimensional convex-body
constant, via actual scalar polynomial tests on the solid simplex. -/
theorem actual_fixed_dimension_least_constant {n k : ℕ} (hn : 1≤n) (hk : 1≤k)
    {r C : ℝ} (hr : 0<r) (hC : UniformBodyScalarBound n k r C) :
    C_kr k r (simplexMoment n ((k:ℝ)*r)) ≤ C :=
  actual_simplex_least_constant hn hk hr (simplexScalarBound_of_body hn hC)

universe v

/-- Missing geometric input, isolated as the actual tail theorem for all
finite-dimensional log-concave measures and real Banach-valued polynomials.
This is the Fradelizi comparison used in the article, not an axiom.  No
assumption concerning the moments or optimal constants is in this input. -/
def FradeliziExpBridge : Prop :=
  ∀ (n : ℕ) (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
    ∀ (μ : Measure (RealCoords n)), IsProbabilityMeasure μ → LogConcaveMeasure μ →
    ∀ (P : VectorPolynomial n E) (k : ℕ), 1≤k → vpDegreeLE P k →
    ∀ u > 0, ∀ t > 0, μ.real {x | vpSize P x≤u}=exponentialLaw.real (Iic t) →
      ∀ a ≥ 1, μ {x | u*(chebT k).eval a < vpSize P x} ≤ exponentialLaw (Ioi ((1+a)*t/2))

/-- Corresponding geometric input for normalized Lebesgue probability on a
full-dimensional convex body. The law on the right is the true simplex
coordinate law, not an arbitrary scalar parameter. -/
def FradeliziBodyBridge : Prop :=
  ∀ (n : ℕ) (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
    1≤n → ∀ K : Set (RealCoords n), IsConvexBody K →
    ∀ (P : VectorPolynomial n E) (k : ℕ), 1≤k → vpDegreeLE P k →
    ∀ u > 0, ∀ t > 0, (normalizedVolume K).real {x | vpSize P x≤u}=(simplexLaw n).real (Iic t) →
      ∀ a ≥ 1, (normalizedVolume K) {x | u*(chebT k).eval a < vpSize P x} ≤ (simplexLaw n) (Ioi ((1+a)*t/2))

/-- Actual probability-space form, combining degree one and higher degree,
conditional solely on the geometric tail comparison. -/
theorem actual_polynomial_logconcave_upper (hF : FradeliziExpBridge.{v})
    {n : ℕ} {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure (RealCoords n)) [IsProbabilityMeasure μ] (hμ : LogConcaveMeasure μ)
    (P : VectorPolynomial n E) {k : ℕ} (hk : 1≤k) (hP : vpDegreeLE P k)
    {r u : ℝ} (hr : 0<r) (hu : 0<u)
    (hPi : Integrable (fun x => (vpSize P x)^r) μ) (hN : 0<momentNorm μ (vpSize P) r) :
    μ.real {x | vpSize P x≤u} ≤
      C_kr k r (expMoment ((k:ℝ)*r)) * (u/momentNorm μ (vpSize P) r)^(1/(k:ℝ)) := by
  have hZ0 : ∀ x, 0≤vpSize P x := fun _ => norm_nonneg _
  have hf := hF n E μ inferInstance hμ P k hk hP u hu
  by_cases h1 : k=1
  · subst k
    simpa [C_kr_one] using actual_affine_exponential μ (vpSize_measurable P) hZ0 hr hu hPi hN hf
  · have h2 : 2≤k := by omega
    rw [C_kr_of_ge_two h2]
    exact actual_higherDegree_exponential μ (vpSize_measurable P) hZ0 h2 hr hu hPi hN hf

/-- Actual normalized-volume version of the paper's upper inequality,
conditional only on the geometric comparison, for all positive moments,
all thresholds, all positive dimensions and all Banach-valued polynomials. -/
theorem actual_polynomial_body_upper (hF : FradeliziBodyBridge.{v})
    {n : ℕ} (hn : 1≤n) {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K : Set (RealCoords n)} (hK : IsConvexBody K)
    (P : VectorPolynomial n E) {k : ℕ} (hk : 1≤k) (hP : vpDegreeLE P k)
    {r u : ℝ} (hr : 0<r) (hu : 0<u)
    (hPi : Integrable (fun x => (vpSize P x)^r) (normalizedVolume K))
    (hN : 0<momentNorm (normalizedVolume K) (vpSize P) r) :
    (normalizedVolume K).real {x | vpSize P x≤u} ≤
      C_kr k r (simplexMoment n ((k:ℝ)*r)) *
      (u/momentNorm (normalizedVolume K) (vpSize P) r)^(1/(k:ℝ)) := by
  letI := normalizedVolume_probability hK
  have hZ0 : ∀ x, 0≤vpSize P x := fun _ => norm_nonneg _
  have hf := hF n E hn K hK P k hk hP u hu
  by_cases h1 : k=1
  · subst k
    simpa [C_kr_one] using actual_affine_simplex (normalizedVolume K) (vpSize_measurable P) hZ0 hn hr hu hPi hN hf
  · have h2 : 2≤k := by omega
    rw [C_kr_of_ge_two h2]
    exact actual_higherDegree_simplex (normalizedVolume K) (vpSize_measurable P) hZ0 hn h2 hr hu hPi hN hf

/-- Once the geometric tail theorem is proved, the true scalar fixed-dimension
uniform constant is exactly the paper's coefficient. The upper estimate is
also established for Banach-valued polynomials by the previous theorem; a
scalar family is enough to certify necessity. -/
theorem actual_fixed_dimension_isLeast (hF : FradeliziBodyBridge.{0}) {n k : ℕ}
    (hn : 1≤n) (hk : 1≤k) {r : ℝ} (hr : 0<r) :
    IsLeast {C : ℝ | UniformBodyScalarBound n k r C}
      (C_kr k r (simplexMoment n ((k:ℝ)*r))) := by
  constructor
  · intro K hK P hP u hu hPi hN
    exact actual_polynomial_body_upper hF hn hK P hk hP hr hu hPi hN
  · intro C hC
    exact actual_fixed_dimension_least_constant hn hk hr hC

end R193.Actual
