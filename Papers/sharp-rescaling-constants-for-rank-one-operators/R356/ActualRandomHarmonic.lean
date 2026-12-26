import R356.ActualGaussianCoefficients
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Finset Metric
open scoped Topology ENNReal InnerProductSpace RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000
local instance randSphereProb (d:ℕ) [Fact (0<d)]:IsProbabilityMeasure (sphereProb d):=sphereProb_probability Fact.out
local instance randGaussProb (n:ℕ):IsProbabilityMeasure (gaussCoeff n):=gaussCoeff_probability n

lemma gaussCoeff_norm_sq_integrable (n:ℕ):Integrable (fun x:Space n=>‖x‖^2) (gaussCoeff n):=by
  have h (i:Fin n):Integrable (fun x:Space n=>(x i)^2) (gaussCoeff n):=by
    exact (gaussCoeff_coordinate n i).integrable_comp (sphereNormal_integrable_pow 2).aestronglyMeasurable |>.mpr (sphereNormal_integrable_pow 2)
  have he (x:Space n):‖x‖^2=∑ i:Fin n,(x i)^2:=by
    rw [EuclideanSpace.norm_eq,Real.sq_sqrt (sum_nonneg (fun _ _=>sq_nonneg _))]
    simp [Real.norm_eq_abs,sq_abs]
  simp_rw [he]
  exact integrable_finset_sum _ (fun i _=>h i)

lemma gaussCoeff_norm_integrable (n:ℕ):Integrable (fun x:Space n=>‖x‖) (gaussCoeff n):=by
  letI:=gaussCoeff_probability n
  apply ((integrable_const (1:ℝ)).add (gaussCoeff_norm_sq_integrable n)).mono' continuous_norm.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  change ‖x‖≤1+‖x‖^2
  nlinarith [sq_nonneg (‖x‖-1)]

def randomHarmonic {d k n:ℕ} [Fact (0<d)] (b:OrthonormalBasis (Fin n) ℝ (sphereHarmonicImage d k))
    (g:Space n) (x:Space d):ℝ:=
  ⟪polyVector (harmY b) x,g⟫_ℝ

lemma randomHarmonic_eq_sum {d k n:ℕ} [Fact (0<d)] (b:OrthonormalBasis (Fin n) ℝ (sphereHarmonicImage d k))
    (g:Space n) (x:Space d):
    randomHarmonic b g x=∑ i:Fin n,g i*harmY b i x:=by
  unfold randomHarmonic
  rw [PiLp.inner_apply]
  apply sum_congr rfl
  intro i _
  simp [polyVector_apply,real_inner_comm,mul_comm]

lemma randomHarmonic_harmonic {d k n:ℕ} [Fact (0<d)] (b:OrthonormalBasis (Fin n) ℝ (sphereHarmonicImage d k))
    (g:Space n):SphereHarmonic k (randomHarmonic b g):=by
  let c:ℝ:=(Real.sqrt (Fintype.card (Fin n):ℝ))⁻¹
  let v:=∑ i:Fin n,(g i*c) • b i
  have he:randomHarmonic b g=fun x=>harmEval d k x v:=by
    funext x
    rw [randomHarmonic_eq_sum]
    unfold v
    rw [map_sum]
    simp only [map_smul,smul_eq_mul,harmY,c]
    apply sum_congr rfl;intro i _;ring
  rw [he]
  exact harmEval_harmonic v

lemma randomHarmonic_cont_pair {d k n:ℕ} [Fact (0<d)] (b:OrthonormalBasis (Fin n) ℝ (sphereHarmonicImage d k)):
    Continuous (fun p:Space n×UnitSphere d=>randomHarmonic b p.1 p.2.1):=
  ((polyVector_continuous (fun i=>(harmY_harmonic b i).1.smooth.continuous)).comp
    (continuous_subtype_val.comp continuous_snd)).inner continuous_fst

lemma randomHarmonic_bound {d k n:ℕ} [Fact (0<d)] (hd:2≤d) (b:OrthonormalBasis (Fin n) ℝ (sphereHarmonicImage d k))
    (g:Space n) (u:UnitSphere d):
    |randomHarmonic b g u.1|≤‖g‖:=by
  unfold randomHarmonic
  calc
    _≤‖polyVector (harmY b) u.1‖*‖g‖:=abs_real_inner_le_norm _ _
    _=_:=by rw [actual_normalized_vector_norm hd b u,one_mul]

def randomL1 {d k n:ℕ} [Fact (0<d)] (b:OrthonormalBasis (Fin n) ℝ (sphereHarmonicImage d k))
    (g:Space n):ℝ:=∫ u:UnitSphere d,|randomHarmonic b g u.1| ∂sphereProb d

def randomL2sq {d k n:ℕ} [Fact (0<d)] (b:OrthonormalBasis (Fin n) ℝ (sphereHarmonicImage d k))
    (g:Space n):ℝ:=∫ u:UnitSphere d,(randomHarmonic b g u.1)^2 ∂sphereProb d

lemma randomL1_measurable {d k n:ℕ} [Fact (0<d)] (b:OrthonormalBasis (Fin n) ℝ (sphereHarmonicImage d k)):
    Measurable (randomL1 b):=((randomHarmonic_cont_pair b).abs.stronglyMeasurable.integral_prod_right').measurable

lemma randomL1_nonneg {d k n:ℕ} [Fact (0<d)] (b:OrthonormalBasis (Fin n) ℝ (sphereHarmonicImage d k))
    (g:Space n):0≤randomL1 b g:=integral_nonneg (fun _=>abs_nonneg _)

lemma randomL1_prod_integrable {d k n:ℕ} [Fact (0<d)] (hd:2≤d)
    (b:OrthonormalBasis (Fin n) ℝ (sphereHarmonicImage d k)):
    Integrable (fun p:Space n×UnitSphere d=>|randomHarmonic b p.1 p.2.1|) ((gaussCoeff n).prod (sphereProb d)):=by
  letI:=gaussCoeff_probability n
  letI : IsProbabilityMeasure (sphereProb d) := sphereProb_probability (d:=d) Fact.out
  letI : IsFiniteMeasure (sphereProb d) := ⟨by rw [sphereProb_univ (d:=d) Fact.out]; exact ENNReal.one_lt_top⟩
  letI : SigmaFinite (sphereProb d) := IsFiniteMeasure.toSigmaFinite _
  letI : SFinite (sphereProb d) := by infer_instance
  have hI:Integrable (fun p:Space n×UnitSphere d=>‖p.1‖*(1:ℝ)) ((gaussCoeff n).prod (sphereProb d)):=
    (gaussCoeff_norm_integrable n).mul_prod (integrable_const _)
  exact hI.mono' (randomHarmonic_cont_pair b).abs.aestronglyMeasurable (Eventually.of_forall (fun p=>by
    change ‖|randomHarmonic b p.1 p.2.1|‖≤‖p.1‖*1
    rw [Real.norm_eq_abs,abs_abs,mul_one]
    exact randomHarmonic_bound hd b _ _))

lemma randomL2_prod_integrable {d k n:ℕ} [Fact (0<d)] (hd:2≤d)
    (b:OrthonormalBasis (Fin n) ℝ (sphereHarmonicImage d k)):
    Integrable (fun p:Space n×UnitSphere d=>randomHarmonic b p.1 p.2.1^2) ((gaussCoeff n).prod (sphereProb d)):=by
  letI:=gaussCoeff_probability n
  letI : IsProbabilityMeasure (sphereProb d) := sphereProb_probability (d:=d) Fact.out
  letI : IsFiniteMeasure (sphereProb d) := ⟨by rw [sphereProb_univ (d:=d) Fact.out]; exact ENNReal.one_lt_top⟩
  letI : SigmaFinite (sphereProb d) := IsFiniteMeasure.toSigmaFinite _
  letI : SFinite (sphereProb d) := by infer_instance
  have hI:Integrable (fun p:Space n×UnitSphere d=>‖p.1‖^2*(1:ℝ)) ((gaussCoeff n).prod (sphereProb d)):=
    (gaussCoeff_norm_sq_integrable n).mul_prod (integrable_const _)
  exact hI.mono' ((randomHarmonic_cont_pair b).pow 2).aestronglyMeasurable (Eventually.of_forall (fun p=>by
    change ‖randomHarmonic b p.1 p.2.1^2‖≤‖p.1‖^2*1
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),mul_one,←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (randomHarmonic_bound hd b _ _) _))

lemma randomL1_expectation {d k n:ℕ} [Fact (0<d)] (hd:2≤d)
    (b:OrthonormalBasis (Fin n) ℝ (sphereHarmonicImage d k)):
    (∫ g,randomL1 b g ∂gaussCoeff n)=gaussianAbsMean:=by
  letI:=gaussCoeff_probability n
  letI : IsProbabilityMeasure (sphereProb d) := sphereProb_probability (d:=d) Fact.out
  letI : IsFiniteMeasure (sphereProb d) := ⟨by rw [sphereProb_univ (d:=d) Fact.out]; exact ENNReal.one_lt_top⟩
  letI : SigmaFinite (sphereProb d) := IsFiniteMeasure.toSigmaFinite _
  letI : SFinite (sphereProb d) := by infer_instance
  have hn:0<n:=by simpa using harmBasis_card_pos hd b
  unfold randomL1
  rw [integral_integral_swap (μ:=gaussCoeff n) (ν:=sphereProb d) (f:=fun g:Space n=>fun u:UnitSphere d=>|randomHarmonic b g u.1|) (randomL1_prod_integrable hd b)]
  have he (u:UnitSphere d):(∫ g,|randomHarmonic b g u.1| ∂gaussCoeff n)=gaussianAbsMean:=
    gaussian_projection_abs hn (actual_normalized_vector_norm hd b u)
  simp_rw [he]
  simp [Measure.real, sphereProb_univ (d:=d) Fact.out]

lemma randomL2_expectation {d k n:ℕ} [Fact (0<d)] (hd:2≤d)
    (b:OrthonormalBasis (Fin n) ℝ (sphereHarmonicImage d k)):
    (∫ g,randomL2sq b g ∂gaussCoeff n)=1:=by
  letI:=gaussCoeff_probability n
  letI : IsProbabilityMeasure (sphereProb d) := sphereProb_probability (d:=d) Fact.out
  letI : IsFiniteMeasure (sphereProb d) := ⟨by rw [sphereProb_univ (d:=d) Fact.out]; exact ENNReal.one_lt_top⟩
  letI : SigmaFinite (sphereProb d) := IsFiniteMeasure.toSigmaFinite _
  letI : SFinite (sphereProb d) := by infer_instance
  have hn:0<n:=by simpa using harmBasis_card_pos hd b
  unfold randomL2sq
  rw [integral_integral_swap (μ:=gaussCoeff n) (ν:=sphereProb d) (f:=fun g:Space n=>fun u:UnitSphere d=>(randomHarmonic b g u.1)^2) (randomL2_prod_integrable hd b)]
  have he (u:UnitSphere d):(∫ g,(randomHarmonic b g u.1)^2 ∂gaussCoeff n)=1:=
    gaussian_projection_second hn (actual_normalized_vector_norm hd b u)
  simp_rw [he]
  simp [Measure.real,sphereProb_univ (d:=d) Fact.out]

end
end R356.Actual
