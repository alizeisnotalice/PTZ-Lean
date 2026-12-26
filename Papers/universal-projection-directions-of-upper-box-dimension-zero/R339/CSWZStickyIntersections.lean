import R339.CSWZWeightedClusterActual
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

def finiteMass {I:Type*}(F:Finset I)(w:I→ℝ):ℝ:=∑i∈F,w i

lemma finiteMass_nonneg {I:Type*}(F:Finset I)(w:I→ℝ)(h:∀i∈F,0 ≤ w i):0 ≤ finiteMass F w:=Finset.sum_nonneg h
lemma finiteMass_mono {I:Type*}{F G:Finset I}{w:I→ℝ}(h:F⊆G)(hW:∀i∈G,0 ≤ w i):finiteMass F w ≤ finiteMass G w:=
  Finset.sum_le_sum_of_subset_of_nonneg h fun i hi _=> hW i hi

lemma finiteMass_inter_indicator {I:Type*}(P A B:Finset I)(w:I→ℝ)(hA:A⊆P)(hB:B⊆P):
    finiteMass (A∩B) w=∑p∈P,(if p∈A then (1:ℝ) else 0)*(if p∈B then (1:ℝ) else 0)*w p:=by
  unfold finiteMass
  have H:P.filter (fun p=> p∈A∧p∈B)=A∩B:=by
    ext p
    simp only [Finset.mem_filter,Finset.mem_inter]
    exact ⟨fun h=> h.2,fun h=> ⟨hA h.1,h⟩⟩
  rw [←H,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases h:p∈A  <;>  by_cases h':p∈B  <;>  simp [h,h']

lemma finiteMass_indicator {I:Type*}(P A:Finset I)(w:I→ℝ)(hA:A⊆P):
    finiteMass A w=∑p∈P,(if p∈A then (1:ℝ) else 0)*w p:=by
  have H:=finiteMass_inter_indicator P A A w hA hA
  rw [Finset.inter_self] at H
  refine H.trans (Finset.sum_congr rfl ?_)
  intro p _
  split  <;>  simp_all

lemma weighted_average_exists {I:Type*}(F:Finset I)(hF:F.Nonempty)(w f:I→ℝ)(hw:∀i∈F,0 ≤ w i)
    (hM:∑i∈F,w i=1)(a:ℝ)(h: a ≤ ∑i∈F,w i*f i):∃i∈F,a ≤ f i:=by
  obtain ⟨i,hi,hmax⟩:=Finset.exists_max_image F f hF
  refine ⟨i,hi,?_⟩
  calc
    _ ≤ ∑j∈F,w j*f j:=h
    _ ≤ ∑j∈F,w j*f i:=Finset.sum_le_sum fun j hj=> mul_le_mul_of_nonneg_left (hmax j hj) (hw j hj)
    _=f i:=by rw [←Finset.sum_mul,hM,one_mul]

lemma weighted_popular_threshold {I:Type*}(F:Finset I)(w f:I→ℝ)(hw:∀i∈F,0 ≤ w i)
    (hM:∑i∈F,w i=1)(a B:ℝ)(ha:0 < a)(hB:0 < B)
    (h: a ≤ ∑i∈F,w i*f i)(hf:∀i∈F,f i ≤ B):
    a/(2*B) ≤ finiteMass (F.filter fun i=> a/2 ≤ f i) w:=by
  let T:=F.filter fun i=> a/2 ≤ f i
  have hSub:T⊆F:=Finset.filter_subset _ _
  have H:∑i∈F,w i*f i ≤ B*finiteMass T w+a/2:=by
    calc
      _ = ∑i∈F,((if a/2 ≤ f i then w i*f i else 0)+(if a/2 ≤ f i then 0 else w i*f i)) := by
        apply Finset.sum_congr rfl
        intro i hi
        split  <;>  simp
      _ ≤ ∑i∈F,(if a/2 ≤ f i then w i*B else 0)+∑i∈F,w i*(a/2):=by
        rw [Finset.sum_add_distrib]
        apply add_le_add
        · apply Finset.sum_le_sum
          intro i hi
          by_cases H:a/2 ≤ f i
          · simp only [if_pos H];exact mul_le_mul_of_nonneg_left (hf i hi) (hw i hi)
          · simp [H]
        · apply Finset.sum_le_sum
          intro i hi
          split
          · exact mul_nonneg (hw i hi) (by linarith)
          · exact mul_le_mul_of_nonneg_left (by linarith) (hw i hi)
      _=_:=by
        rw [←Finset.sum_filter,←Finset.sum_mul,←Finset.sum_mul,hM,one_mul]
        change finiteMass T w*B+a/2=_
        ring
  apply (div_le_iff₀ (by positivity:0 < 2*B)).mpr
  nlinarith only [h,H]

/-- Weighted common-reference intersection selection in the actual
finite point measure, using only Cauchy-Schwarz and finite sums. -/
theorem sticky_reference_intersections {I X:Type*}(F:Finset I)(hF:F.Nonempty)(w:I→ℝ)(hw:∀i∈F,0 ≤ w i)
    (hM:∑i∈F,w i=1)(P:Finset X)(μ:X→ℝ)(hμ:∀p∈P,0 ≤ μ p)
    (Q:I→Finset X)(hQ:∀i∈F,Q i⊆P)(a B:ℝ)(ha:0 < a)(hB:0 < B)
    (hP:finiteMass P μ ≤ B)(hLower:∀i∈F,a ≤ finiteMass (Q i) μ):
    ∃i∈F,∃T⊆F, a^2/(2*B^2) ≤ finiteMass T w∧∀i'∈T,a^2/(2*B) ≤ finiteMass (Q i∩Q i') μ:=by
  let b:=fun i p=> if p∈Q i then (1:ℝ) else 0
  let d:=fun p=> ∑i∈F,w i*b i p
  have hMean:a ≤ ∑p∈P,μ p*d p:=by
    calc
      _=(∑i∈F,w i)*a:=by rw [hM,one_mul]
      _=∑i∈F,w i*a:=Finset.sum_mul _ _ _
      _ ≤ ∑i∈F,w i*finiteMass (Q i) μ:=Finset.sum_le_sum fun i hi=> mul_le_mul_of_nonneg_left (hLower i hi) (hw i hi)
      _=∑p∈P,μ p*d p:=by
        calc
          _=∑i∈F,∑p∈P,w i*(b i p*μ p):=by
            apply Finset.sum_congr rfl
            intro i hi
            rw [finiteMass_indicator P (Q i) μ (hQ i hi),Finset.mul_sum]
          _=∑p∈P,∑i∈F,w i*(b i p*μ p):=Finset.sum_comm
          _=_:=by
            apply Finset.sum_congr rfl
            intro p hp
            unfold d
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i hi
            ring
  have hMass:0 ≤ finiteMass P μ:=finiteMass_nonneg P μ hμ
  have hSq: a^2 ≤ B*(∑p∈P,μ p*(d p)^2):=by
    have H:=Finset.sum_mul_sq_le_sq_mul_sq P (fun p=> Real.sqrt (μ p)) (fun p=> Real.sqrt (μ p)*d p)
    have H1:∀p∈P,Real.sqrt (μ p)*((Real.sqrt (μ p))*d p)=μ p*d p:=by
      intro p hp
      rw [←mul_assoc,←sq,Real.sq_sqrt (hμ p hp)]
    have H2:∀p∈P,(Real.sqrt (μ p))^2=μ p:=fun p hp=> Real.sq_sqrt (hμ p hp)
    have H3:∀p∈P,(Real.sqrt (μ p)*d p)^2=μ p*(d p)^2:=by intro p hp;rw [mul_pow,Real.sq_sqrt (hμ p hp)]
    rw [Finset.sum_congr rfl H1,Finset.sum_congr rfl H2,Finset.sum_congr rfl H3] at H
    exact (pow_le_pow_left₀ ha.le hMean 2).trans (H.trans (mul_le_mul_of_nonneg_right hP (Finset.sum_nonneg fun p hp=> mul_nonneg (hμ p hp) (sq_nonneg _))))
  have hDouble:(∑i∈F,w i*(∑j∈F,w j*finiteMass (Q i∩Q j) μ))=∑p∈P,μ p*(d p)^2:=by
    calc
      _=∑i∈F,∑j∈F,∑p∈P,w i*(w j*(b i p*b j p*μ p)):=by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        rw [finiteMass_inter_indicator P (Q i) (Q j) μ (hQ i hi) (hQ j hj),Finset.mul_sum,Finset.mul_sum]
      _=∑p∈P,∑i∈F,∑j∈F,w i*(w j*(b i p*b j p*μ p)):=by
        calc
          _=∑i∈F,∑p∈P,∑j∈F,w i*(w j*(b i p*b j p*μ p)):=by
            apply Finset.sum_congr rfl
            intro i hi
            exact Finset.sum_comm
          _=_:=Finset.sum_comm
      _=_:=by
        apply Finset.sum_congr rfl
        intro p hp
        unfold d
        rw [pow_two,Finset.sum_mul,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mul_sum,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring
  have hAB: a^2/B ≤ ∑i∈F,w i*(∑j∈F,w j*finiteMass (Q i∩Q j) μ):=by
    rw [hDouble]
    exact (div_le_iff₀ hB).mpr (by linarith only [hSq])
  obtain ⟨i,hi,hI⟩:=weighted_average_exists F hF w (fun i=> ∑j∈F,w j*finiteMass (Q i∩Q j) μ) hw hM _ hAB
  have hPop:=weighted_popular_threshold F w (fun j=> finiteMass (Q i∩Q j) μ) hw hM (a^2/B) B (by positivity) hB hI
    (fun j hj=> (finiteMass_mono ((Finset.inter_subset_left).trans (hQ i hi)) hμ).trans hP)
  let T:=F.filter fun j=> a^2/B/2 ≤ finiteMass (Q i∩Q j) μ
  refine ⟨i,hi,T,Finset.filter_subset _ _,?_,?_⟩
  · convert hPop using 1
    field_simp [hB.ne']  <;>  ring
  · intro j hj
    have hJ:=(Finset.mem_filter.mp hj).2
    rw [show a^2/(2*B)=a^2/B/2 by ring]
    exact hJ

end
end R339.CSWZ
