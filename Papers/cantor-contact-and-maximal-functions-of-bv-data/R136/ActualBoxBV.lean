import R136.BVCoordinateLine
import R136.ActualNoCantorOutput
import R136.BVUpperDensityReverse
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

def bvBox {d:ℕ} (a b:Fin d→ℝ):Set (BVSpace d):=
  {x|∀ i:Fin d,a i<x i ∧ x i<b i}

def boxIndicator {d:ℕ} (a b:Fin d→ℝ):BVSpace d→ℝ:=
  (bvBox a b).indicator (fun _=>1)

lemma bvBox_measurable {d:ℕ} (a b:Fin d→ℝ):MeasurableSet (bvBox a b):=by
  let e:=EuclideanSpace.measurableEquiv (Fin d)
  have hEq:bvBox a b=e ⁻¹' (Set.pi univ (fun i=>Ioo (a i) (b i))):=by
    ext x
    change (∀i,a i<x i ∧ x i<b i) ↔ ∀i∈(univ:Set (Fin d)),a i<x i ∧ x i<b i
    simp
  rw [hEq]
  exact e.measurable (MeasurableSet.univ_pi fun _=>measurableSet_Ioo)

lemma bvBox_volume {d:ℕ} (a b:Fin d→ℝ):
    volume (bvBox a b)=∏ i:Fin d,ENNReal.ofReal (b i-a i):=by
  classical
  let e:=EuclideanSpace.measurableEquiv (Fin d)
  have hEq:bvBox a b=e ⁻¹' (Set.pi univ (fun i=>Ioo (a i) (b i))):=by
    ext x
    change (∀i,a i<x i ∧ x i<b i) ↔ ∀i∈(univ:Set (Fin d)),a i<x i ∧ x i<b i
    simp
  rw [hEq,(EuclideanSpace.volume_preserving_measurableEquiv (Fin d)).measure_preimage
     (MeasurableSet.univ_pi (fun i=>measurableSet_Ioo)).nullMeasurableSet,
    MeasureTheory.volume_pi_pi]
  simp [Real.volume_Ioo]
  
lemma boxIndicator_measurable {d:ℕ} (a b:Fin d→ℝ):Measurable (boxIndicator a b):=
  measurable_const.indicator (bvBox_measurable a b)

lemma boxIndicator_integrable {d:ℕ} (a b:Fin d→ℝ):Integrable (boxIndicator a b) volume:=by
  have hV:volume (bvBox a b)<⊤:=by
    rw [bvBox_volume]
    exact ENNReal.prod_lt_top (fun i _=>ENNReal.ofReal_lt_top)
  exact (integrable_indicator_iff (bvBox_measurable a b)).mpr
    (integrableOn_const (hC:=by simp) (hs:=hV.ne))

lemma bvBox_nonneg {d:ℕ} (a b:Fin d→ℝ) (x:BVSpace d):0≤boxIndicator a b x:=by
  unfold boxIndicator
  by_cases hx:x∈bvBox a b <;> simp [hx]

lemma boxIndicator_le_one {d:ℕ} (a b:Fin d→ℝ) (x:BVSpace d):boxIndicator a b x≤1:=by
  unfold boxIndicator
  by_cases hx:x∈bvBox a b <;> simp [hx]

def transverseBox {n:ℕ} (i:Fin (n+1)) (a b:Fin (n+1)→ℝ):Set (Fin n→ℝ):=
  Set.pi univ (fun j=>Ioo (a (i.succAbove j)) (b (i.succAbove j)))

lemma transverseBox_measurable {n:ℕ} (i:Fin (n+1)) (a b:Fin (n+1)→ℝ):
    MeasurableSet (transverseBox i a b):=
  MeasurableSet.univ_pi (fun _=>measurableSet_Ioo)

lemma transverseBox_finite {n:ℕ} (i:Fin (n+1)) (a b:Fin (n+1)→ℝ):
    volume (transverseBox i a b)<⊤:=by
  unfold transverseBox
  rw [MeasureTheory.volume_pi_pi]
  exact ENNReal.prod_lt_top (fun _ _=>by rw [Real.volume_Ioo];exact ENNReal.ofReal_lt_top)

lemma box_slice {n:ℕ} (i:Fin (n+1)) (a b:Fin (n+1)→ℝ) (z:Fin n→ℝ) (t:ℝ):
    boxIndicator a b (coordinateLine i z t)=
      (transverseBox i a b).indicator (fun _=>(1:ℝ)) z*(Ioo (a i) (b i)).indicator (fun _=>(1:ℝ)) t:=by
  have H:coordinateLine i z t∈bvBox a b↔z∈transverseBox i a b ∧ t∈Ioo (a i) (b i):=by
    constructor
    · intro hx
      refine ⟨?_,?_⟩
      · intro j _
        change a (i.succAbove j)<z j ∧ z j<b (i.succAbove j)
        rw [←coordinateLine_other i z t j]
        exact hx _
      · change a i<t ∧ t<b i
        rw [←coordinateLine_same i z t]
        exact hx i
    · rintro ⟨hz,ht⟩ j
      refine Fin.succAboveCases i ?_ (fun k=>?_) j
      · simpa only [coordinateLine_same] using ht
      · simpa only [coordinateLine_other] using hz k (mem_univ k)
  unfold boxIndicator
  by_cases hz:z∈transverseBox i a b <;> by_cases ht:t∈Ioo (a i) (b i) <;> simp [H,hz,ht]

/-- Directional test action of a genuine axis-parallel box is bounded by
twice the transverse Euclidean volume times the test sup norm; exact line
FTC and Fubini, including the open interval boundary. -/
lemma box_action_bound {n:ℕ} {a b:Fin (n+1)→ℝ} (hab:∀i,a i≤b i)
    (i:Fin (n+1)) (φ:BVTestSpace (n+1)) {B:ℝ} (hB:0≤B) (hBd:∀x,|φ.1 x|≤B):
    |∫ x,boxIndicator a b x*fderiv ℝ φ.1 x (EuclideanSpace.single i 1)|≤
      (2*(volume (transverseBox i a b)).toReal)*B:=by
  let v:=EuclideanSpace.single i (1:ℝ)
  let F:=fun x:BVSpace (n+1)=>boxIndicator a b x*fderiv ℝ φ.1 x v
  have hI:Integrable F volume:=local_test_product_integrable (boxIndicator_integrable a b).locallyIntegrable
    φ.1 (φ.2.1.of_le (by norm_num)) φ.2.2 v
  have hMP:MeasurePreserving (coordSplit i).symm:= (coordSplit_preserving i).symm _
  have hInt:Integrable (fun p:ℝ×(Fin n→ℝ)=>F ((coordSplit i).symm p)) (volume:Measure (ℝ×(Fin n→ℝ))):=
    (hMP.integrable_comp_emb (coordSplit i).symm.measurableEmbedding).mpr hI
  have hInt':Integrable (fun p:ℝ×(Fin n→ℝ)=>F ((coordSplit i).symm p))
      ((volume:Measure ℝ).prod (volume:Measure (Fin n→ℝ))):=hInt
  have hEq:∫ x,F x=∫ z:Fin n→ℝ,∫ t:ℝ,F (coordinateLine i z t):=by
    rw [←hMP.integral_comp' F]
    change (∫ p:ℝ×(Fin n→ℝ),F ((coordSplit i).symm p) ∂((volume:Measure ℝ).prod volume))=_
    rw [integral_prod_symm _ hInt']
    rfl
  have lineEq(z:Fin n→ℝ):(∫ t:ℝ,F (coordinateLine i z t))=
      (transverseBox i a b).indicator (fun _=>(1:ℝ)) z*
      (φ.1 (coordinateLine i z (b i))-φ.1 (coordinateLine i z (a i))):=by
    unfold F
    simp_rw [box_slice,mul_assoc]
    rw [integral_const_mul]
    congr 1
    rw [←coordinateLine_test_FTC i z (φ.2.1.of_le (by norm_num)) (hab i),←integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro t
    by_cases ht:t∈Ioo (a i) (b i) <;> simp [ht,v]
  change |∫ x,F x|≤_
  rw [hEq]
  simp_rw [lineEq]
  rw [←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hC:Integrable ((transverseBox i a b).indicator (fun _=>(2*B))) volume:=
    (integrable_indicator_iff (transverseBox_measurable i a b)).mpr
      (integrableOn_const (hC:=by finiteness) (hs:=(transverseBox_finite i a b).ne))
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _=>norm_nonneg _) hC
    (Eventually.of_forall fun z=>?_)).trans_eq ?_
  · change ‖(transverseBox i a b).indicator (fun _=>(1:ℝ)) z*(φ.1 (coordinateLine i z (b i))-φ.1 (coordinateLine i z (a i)))‖≤(transverseBox i a b).indicator (fun _=>2*B) z
    by_cases hz:z∈transverseBox i a b
    · rw [indicator_of_mem hz,indicator_of_mem hz,one_mul,Real.norm_eq_abs]
      exact (abs_sub _ _).trans (by linarith [hBd (coordinateLine i z (b i)),hBd (coordinateLine i z (a i))])
    · simp [hz]
  · rw [integral_indicator (transverseBox_measurable i a b),integral_const,smul_eq_mul,Measure.real_def,
      Measure.restrict_apply_univ]
    ring

/-- Genuine BV certificate for every bounded axis-parallel open box. -/
theorem actual_box_BV {n:ℕ} (a b:Fin (n+1)→ℝ) (hab:∀i,a i≤b i):
    ActualBV (boxIndicator a b):=by
  have hI:=boxIndicator_integrable a b
  refine ⟨hI,?_⟩
  obtain ⟨G,_⟩:=actualGradient_of_sup_actions (boxIndicator a b) hI.locallyIntegrable
    (fun i=>2*(volume (transverseBox i a b)).toReal) (fun _=>by positivity)
    (fun i φ B hB hb=>by
      change ‖-(∫ x,boxIndicator a b x*fderiv ℝ φ.1 x (EuclideanSpace.single i 1))‖≤_
      rw [norm_neg,Real.norm_eq_abs]
      exact box_action_bound hab i φ hB hb)
  exact ⟨G⟩

end
end R136
