import R363.ActualProductLaw
namespace R363
open MeasureTheory Set Real Filter Topology Finset
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 3000000

def subsetMeasure {d:ℕ} (J:Finset (Fin d)):Measure (Fin d→ℝ):=
  Measure.pi (fun i=>if i∈J then expMeasure else Measure.dirac 0)
def independentExp (d:ℕ):Measure (Fin d→ℝ):=Measure.pi (fun _=>expMeasure)
def maskLoss {d:ℕ} (J:Finset (Fin d)) (y:Fin d→ℝ):Fin d→ℝ:=
  fun i=>if i∈J then y i else 0

lemma subsetMeasure_prob {d:ℕ} (J:Finset (Fin d)):IsProbabilityMeasure (subsetMeasure J):=by
  letI:=expMeasure_prob
  letI (i:Fin d):IsProbabilityMeasure (if i∈J then expMeasure else Measure.dirac (0:ℝ)):=by split_ifs <;> infer_instance
  unfold subsetMeasure
  infer_instance
lemma independentExp_prob (d:ℕ):IsProbabilityMeasure (independentExp d):=by
  letI:=expMeasure_prob
  unfold independentExp
  infer_instance

lemma maskLoss_measurePreserving {d:ℕ} (J:Finset (Fin d)):
    MeasurePreserving (maskLoss J) (independentExp d) (subsetMeasure J):=by
  letI:=expMeasure_prob
  letI (i:Fin d):IsProbabilityMeasure (if i∈J then expMeasure else Measure.dirac (0:ℝ)):=by split_ifs <;> infer_instance
  have H (i:Fin d):MeasurePreserving (fun y:ℝ=>if i∈J then y else 0)
      expMeasure (if i∈J then expMeasure else Measure.dirac (0:ℝ)):=by
    split_ifs with hi
    · exact MeasurePreserving.id expMeasure
    · exact ⟨measurable_const,by rw [Measure.map_const,measure_univ,one_smul]⟩
  exact measurePreserving_pi _ _ H

theorem mixture_product_expand {d:ℕ} (p:Fin d→ℝ) (hp0:∀ i,0≤p i) (hp1:∀ i,p i≤1):
    Measure.pi (fun i=>mixtureMeasure (p i))=
      ∑ J:Finset (Fin d),ENNReal.ofReal (piWeight p J) • subsetMeasure J:=by
  classical
  letI (i:Fin d):IsProbabilityMeasure (mixtureMeasure (p i)):=mixture_prob (hp0 i) (hp1 i)
  apply Measure.pi_eq
  intro R hR
  simp only [mixtureMeasure,Measure.add_apply,Measure.smul_apply,smul_eq_mul,Measure.coe_finset_sum,Finset.sum_apply]
  have hE (J:Finset (Fin d)):subsetMeasure J (Set.pi univ R)=
      (∏ i∈J,expMeasure (R i))*(∏ i∈Jᶜ,Measure.dirac 0 (R i)):=by
    letI:=expMeasure_prob
    letI (i:Fin d):IsProbabilityMeasure (if i∈J then expMeasure else Measure.dirac (0:ℝ)):=by split_ifs <;> infer_instance
    unfold subsetMeasure
    rw [Measure.pi_pi]
    have he:(∏ i:Fin d,(fun i=>if i∈J then expMeasure else Measure.dirac 0) i (R i))=
      ∏ i:Fin d,if i∈J then expMeasure (R i) else Measure.dirac 0 (R i):=by apply prod_congr rfl;intro i _;by_cases hi:i∈J <;> simp [hi]
    rw [he,Finset.prod_ite,Finset.filter_mem_eq_inter,Finset.univ_inter,show ((Finset.univ:Finset (Fin d)).filter (fun i=>i∉J))=Jᶜ from by ext i;simp]
  simp_rw [hE]
  have hP:=Fintype.prod_add (fun i:Fin d=>ENNReal.ofReal (p i)*expMeasure (R i))
    (fun i=>ENNReal.ofReal (1-p i)*Measure.dirac 0 (R i))
  rw [show (∏ x:Fin d,(ENNReal.ofReal (1-p x)*Measure.dirac 0 (R x)+ENNReal.ofReal (p x)*expMeasure (R x)))=
    (∏ x:Fin d,(ENNReal.ofReal (p x)*expMeasure (R x)+ENNReal.ofReal (1-p x)*Measure.dirac 0 (R x))) by apply prod_congr rfl;intro i _;ring,hP]
  apply sum_congr rfl
  intro J _
  unfold piWeight
  rw [ENNReal.ofReal_mul (prod_nonneg (fun i _=>hp0 i)),ENNReal.ofReal_prod_of_nonneg (fun i _=>hp0 i),ENNReal.ofReal_prod_of_nonneg (fun i _=>sub_nonneg.mpr (hp1 i))]
  simp only [Finset.prod_mul_distrib]
  ring

lemma boundedMeasurable_integrable {α:Type*} [MeasurableSpace α] {ν:Measure α} [IsFiniteMeasure ν]
    {f:α→ℝ} (hf:Measurable f) {K:ℝ} (hK:0≤K) (h:∀ x,|f x|≤K):Integrable f ν:=by
  exact (integrable_const K).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun x=>by rw [Real.norm_eq_abs];exact h x)

theorem integral_mixture_expand {d:ℕ} (p:Fin d→ℝ) (hp0:∀ i,0≤p i) (hp1:∀ i,p i≤1)
    (f:(Fin d→ℝ)→ℝ) (hf:Measurable f) {K:ℝ} (hK:0≤K) (hb:∀ x,|f x|≤K):
    ∫ x,f x ∂Measure.pi (fun i=>mixtureMeasure (p i))=
      ∑ J:Finset (Fin d),piWeight p J*(∫ y,f (maskLoss J y) ∂independentExp d):=by
  letI (J:Finset (Fin d)):IsProbabilityMeasure (subsetMeasure J):=subsetMeasure_prob J
  rw [mixture_product_expand p hp0 hp1,integral_finset_sum_measure]
  · apply sum_congr rfl;intro J _
    rw [integral_smul_measure,ENNReal.toReal_ofReal (piWeight_nonneg hp0 hp1 J),smul_eq_mul]
    rw [←(maskLoss_measurePreserving J).map_eq,integral_map (maskLoss_measurePreserving J).measurable.aemeasurable hf.aestronglyMeasurable]
  · intro J _
    exact (boundedMeasurable_integrable (ν:=subsetMeasure J) hf hK hb).smul_measure ENNReal.ofReal_ne_top

end
end R363
