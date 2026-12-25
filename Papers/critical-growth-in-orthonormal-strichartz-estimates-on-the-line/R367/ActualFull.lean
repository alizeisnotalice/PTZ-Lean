import R367.ActualGram
import R367.ActualKernelPrefix
import R367.ActualSchroedingerFeature
import R367.ActualWeightedTest
import R367.EnergyIntervals
import R367.Main

-- FILE ActualFiniteRate
namespace R367
open Real Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

def finCoeffNorm {N:ℕ} (β:ℝ) (coeff:Fin N→ℝ) : ℝ :=
  (∑ j, |coeff j|^β)^(1/β)

def descendingPerm {N:ℕ} (d:Fin N→ℝ) : Equiv.Perm (Fin N) :=
  (Fin.revPerm).trans (Tuple.sort d)

lemma descending_antitone {N:ℕ} (d:Fin N→ℝ) : Antitone (d ∘ descendingPerm d) := by
  intro i j hij
  exact (Tuple.monotone_sort d) (Fin.rev_le_rev.2 hij)

def extendSorted {N:ℕ} (d:Fin N→ℝ) (n:ℕ) : ℝ :=
  if h:n<N then d (descendingPerm d ⟨n,h⟩) else 0

lemma extendSorted_nonneg {N:ℕ} (d:Fin N→ℝ) (hd:∀ j,0 ≤ d j) (n:ℕ) :
    0 ≤ extendSorted d n := by unfold extendSorted; split_ifs <;> simp [hd]

lemma extendSorted_anti {N:ℕ} (d:Fin N→ℝ) (hd:∀ j,0 ≤ d j) :
    Antitone (extendSorted d) := by
  intro i j hij
  unfold extendSorted
  split_ifs with hj hi
  · exact descending_antitone d (show (⟨i,hi⟩:Fin N) ≤ ⟨j,hj⟩ from hij)
  · omega
  · exact hd _
  · rfl

lemma sorted_sum {N:ℕ} (d:Fin N→ℝ) (p:ℝ→ℝ) :
    (∑ j∈range N,p (extendSorted d j))=∑ j,p (d j) := by
  rw [← Fin.sum_univ_eq_sum_range]
  have h (j:Fin N) : extendSorted d j = d (descendingPerm d j) := by simp [extendSorted,j.isLt]
  simp_rw [h]
  exact Equiv.sum_comp (descendingPerm d) (fun j=>p (d j))

lemma sorted_prefix {N:ℕ} (d:Fin N→ℝ) (hd:∀ j,0 ≤ d j) (K:ℝ) (hK:0 ≤ K)
    (hsub:∀ M:ℕ,∀ i:Fin M→Fin N,Function.Injective i→∑ j,d (i j)^2 ≤ K^2*Real.log (1+(M:ℝ))) :
    ∀ M,1 ≤ M→∑ j∈range M,extendSorted d j ^2 ≤ K^2*Real.log (1+(M:ℝ)) := by
  intro M hM
  by_cases hMN:M ≤ N
  · rw [← Fin.sum_univ_eq_sum_range]
    let i : Fin M→Fin N := fun j=>descendingPerm d (Fin.castLE hMN j)
    have hinj : Function.Injective i := (descendingPerm d).injective.comp (Fin.castLE_injective hMN)
    have h (j:Fin M) : extendSorted d j = d (i j) := by simp [extendSorted,i,lt_of_lt_of_le j.isLt hMN]; rfl
    simp_rw [h]
    exact hsub M i hinj
  · have hNM:N ≤ M := by omega
    have hsum : (∑ j∈range M, extendSorted d j ^2)=∑ j∈range N,extendSorted d j ^2 := by
      symm
      apply Finset.sum_subset (Finset.range_mono hNM)
      intro j hj hj'
      have hn : ¬j<N := fun h=>hj' (mem_range.2 h)
      simp [extendSorted,hn]
    rw [hsum,sorted_sum d (fun x:ℝ=>x^2)]
    have h := hsub N id Function.injective_id
    exact h.trans (by gcongr)

theorem finite_q_bound {N:ℕ} (d:Fin N→ℝ) (hd:∀ j,0 ≤ d j) (K q:ℝ) (hK:0 ≤ K)
    (hq2:2<q) (hq3:q ≤ 3)
    (hsub:∀ M:ℕ,∀ i:Fin M→Fin N,Function.Injective i→∑ j,d (i j)^2 ≤ K^2*Real.log (1+(M:ℝ))) :
    (∑ j,d j^q)^(1/q) ≤ Real.sqrt 3*K*(q-2)^(-(1/2:ℝ)) := by
  rw [← sorted_sum d (fun x=>x^q)]
  exact schatten_q_bound hK hq2 hq3 (extendSorted_nonneg d hd) (extendSorted_anti d hd)
    (sorted_prefix d hd K hK hsub) N

/-- The exact finite-cardinality crossover follows from the actual prefix
bound on every finite orthonormal subfamily. -/
theorem finite_crossover {N:ℕ} (hN:1 ≤ N) (d coeff:Fin N→ℝ)
    (hd:∀ j,0 ≤ d j) (hCoeff:∀ j,0 ≤ coeff j) (K β:ℝ) (hK:0 ≤ K)
    (hβlo:3/2 ≤ β) (hβhi:β ≤ 2)
    (hsub:∀ M:ℕ,∀ i:Fin M→Fin N,Function.Injective i→∑ j,d (i j)^2 ≤ K^2*Real.log (1+(M:ℝ))) :
    ∑ j,coeff j*d j ≤ Real.sqrt 3*K*growthRate β N*finCoeffNorm β coeff := by
  have hl : 0 ≤ Real.log (1+(N:ℝ)) := Real.log_nonneg (by exact le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hsq := hsub N id Function.injective_id
  have hnorm : (∑ j,d j^2)^(1/2:ℝ) ≤ K*Real.sqrt (Real.log (1+(N:ℝ))) := by
    rw [← Real.sqrt_eq_rpow]
    calc
      _ ≤ Real.sqrt (K^2*Real.log (1+(N:ℝ))) := Real.sqrt_le_sqrt hsq
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg K),Real.sqrt_sq hK]
  have hCoeff2 : (∑ j,coeff j^2)^(1/2:ℝ) ≤ finCoeffNorm β coeff := by
    let lam : ℕ→ℝ := fun j=>if h:j<N then coeff ⟨j,h⟩ else 0
    have hnn (j:ℕ):0 ≤ lam j := by dsimp [lam]; split_ifs <;> simp [hCoeff]
    have hmono := lp_norm_mono (lam:=lam) (N:=N) (p:=β) (r:=2) (by linarith) hβhi hnn
    rw [← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range] at hmono
    have he (i:Fin N):lam i=coeff i := by simp [lam,i.isLt]
    simp_rw [he,Real.rpow_two] at hmono
    simpa only [finCoeffNorm,abs_of_nonneg (hCoeff _)] using hmono
  have hholder : ∑ j,coeff j*d j ≤ (∑ j,coeff j^2)^(1/2:ℝ)*(∑ j,d j^2)^(1/2:ℝ) := by
    simpa only [abs_of_nonneg (hCoeff _),abs_of_nonneg (hd _),Real.rpow_two] using
      (Real.inner_le_Lp_mul_Lq Finset.univ coeff d Real.HolderConjugate.two_two)
  have hcoef : 0 ≤ finCoeffNorm β coeff := Real.rpow_nonneg (Finset.sum_nonneg (fun j _=>Real.rpow_nonneg (abs_nonneg _) _)) _
  have hthree : 1 ≤ Real.sqrt 3 := by exact Real.one_le_sqrt.mpr (by norm_num)
  have hendpoint : ∑ j,coeff j*d j ≤ Real.sqrt 3*K*Real.sqrt (Real.log (1+(N:ℝ)))*finCoeffNorm β coeff := by
    refine hholder.trans ?_
    calc
      _ ≤ finCoeffNorm β coeff*(K*Real.sqrt (Real.log (1+(N:ℝ)))) := by gcongr
      _ ≤ _ := by
        have hp := mul_le_mul_of_nonneg_right hthree (show 0 ≤ K*Real.sqrt (Real.log (1+(N:ℝ)))*finCoeffNorm β coeff by positivity)
        nlinarith only [hp]
  by_cases hβ : β=2
  · simpa [growthRate,hβ] using hendpoint
  have hβlt : β<2 := lt_of_le_of_ne hβhi hβ
  obtain ⟨hq2,hq3,hqinv⟩ := conj_exp_in_two_three hβlo hβlt
  let q := β/(β-1)
  have hq := finite_q_bound d hd K q hK hq2 hq3 hsub
  have hholderq := Real.inner_le_Lp_mul_Lq Finset.univ coeff d (holder_conj_beta (by linarith : 1<β))
  simp only [abs_of_nonneg (hCoeff _),abs_of_nonneg (hd _)] at hholderq
  have hstrict : ∑ j,coeff j*d j ≤ Real.sqrt 3*K*(2-β)^(-(1/2:ℝ))*finCoeffNorm β coeff := by
    refine hholderq.trans ?_
    have hq' := hq.trans (mul_le_mul_of_nonneg_left hqinv (by positivity : 0 ≤ Real.sqrt 3*K))
    have h := mul_le_mul_of_nonneg_left hq' hcoef
    simpa [finCoeffNorm,abs_of_nonneg (hCoeff _),mul_comm,mul_left_comm,mul_assoc,q] using h
  rw [growthRate,if_neg hβ]
  rcases min_choice (Real.sqrt (Real.log (1+(N:ℝ)))) ((2-β)^(-(1/2:ℝ))) with h|h
  · rw [h]; exact hendpoint
  · rw [h]; exact hstrict
end
end R367

-- FILE ActualEvalOperator
namespace R367
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal NNReal Topology Classical InnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000

lemma feature_norm_constant (δ:ℝ) (hδ:0<δ) (z:ST) :
    ‖featureLp δ hδ z‖ = ‖featureLp δ hδ 0‖ := by
  nlinarith [feature_norm_sq δ hδ z,feature_norm_sq δ hδ 0,
    norm_nonneg (featureLp δ hδ z),norm_nonneg (featureLp δ hδ 0)]

lemma evaluation_bound (δ:ℝ) (hδ:0<δ) (f:LineL2) (z:ST) :
    ‖regularEvolution δ hδ f z‖ ≤ ‖featureLp δ hδ 0‖*‖f‖ := by
  unfold regularEvolution
  exact (norm_inner_le_norm _ _).trans_eq (by rw [feature_norm_constant])

variable (σ : Measure ST) [IsFiniteMeasure σ]

abbrev TestL2 := Lp ℂ 2 σ

lemma evaluation_mem (δ:ℝ) (hδ:0<δ) (f:LineL2) :
    MemLp (regularEvolution δ hδ f) 2 σ :=
  MemLp.of_bound (regularEvolution_continuous δ hδ f).aestronglyMeasurable _
    (Eventually.of_forall (evaluation_bound δ hδ f))

def evaluationLinear (δ:ℝ) (hδ:0<δ) : LineL2→ₗ[ℂ] TestL2 σ where
  toFun f := (evaluation_mem σ δ hδ f).toLp (regularEvolution δ hδ f)
  map_add' f g := by
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    exact Eventually.of_forall fun z=>inner_add_right _ _ _
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul c ((evaluation_mem σ δ hδ f).toLp (regularEvolution δ hδ f)),
      (evaluation_mem σ δ hδ (c•f)).coeFn_toLp,
      (evaluation_mem σ δ hδ f).coeFn_toLp] with z h1 h2 h3
    change (evaluation_mem σ δ hδ (c•f)).toLp (regularEvolution δ hδ (c•f)) z =
      (c•(evaluation_mem σ δ hδ f).toLp (regularEvolution δ hδ f)) z
    rw [h2,h1]
    change regularEvolution δ hδ (c•f) z = c * (evaluation_mem σ δ hδ f).toLp (regularEvolution δ hδ f) z
    rw [h3]
    exact inner_smul_right _ _ _

lemma evaluationLinear_bound (δ:ℝ) (hδ:0<δ) (f:LineL2) :
    ‖evaluationLinear σ δ hδ f‖ ≤ (‖featureLp δ hδ 0‖*Real.sqrt (σ Set.univ).toReal) * ‖f‖ := by
  change ‖(evaluation_mem σ δ hδ f).toLp (regularEvolution δ hδ f)‖ ≤ _
  have h := lp_sq_norm σ _ (evaluation_mem σ δ hδ f)
  have hI : (∫⁻ z,‖regularEvolution δ hδ f z‖ₑ^2 ∂σ) ≤ ENNReal.ofReal ((‖featureLp δ hδ 0‖*‖f‖)^2) * σ Set.univ := by
    rw [← lintegral_const]
    apply lintegral_mono
    intro z
    change ‖regularEvolution δ hδ f z‖ₑ^2 ≤ ENNReal.ofReal ((‖featureLp δ hδ 0‖*‖f‖)^2)
    rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (evaluation_bound δ hδ f z) 2)
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top σ _)) hI
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _)] at hh
  have hsq : ‖(evaluation_mem σ δ hδ f).toLp (regularEvolution δ hδ f)‖^2 ≤ ((‖featureLp δ hδ 0‖*Real.sqrt (σ Set.univ).toReal)*‖f‖)^2 := by
    rw [h,mul_pow,mul_pow,Real.sq_sqrt ENNReal.toReal_nonneg]
    nlinarith only [hh]
  exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hsq

def evaluationCLM (δ:ℝ) (hδ:0<δ) : LineL2→L[ℂ] TestL2 σ :=
  (evaluationLinear σ δ hδ).mkContinuous _ (evaluationLinear_bound σ δ hδ)

lemma eval_coe_ae (δ:ℝ) (hδ:0<δ) (f:LineL2) :
    evaluationCLM σ δ hδ f =ᵐ[σ] regularEvolution δ hδ f :=
  (evaluation_mem σ δ hδ f).coeFn_toLp

/-- Actual Hilbert-space valued adjoint integral of the regularized
evaluation operator. -/
def adjointCandidate (δ:ℝ) (hδ:0<δ) (g:TestL2 σ) : LineL2 :=
  ∫ z, g z • featureLp δ hδ z ∂σ

lemma adjointCandidate_integrable (δ:ℝ) (hδ:0<δ) (g:TestL2 σ) :
    Integrable (fun z=>g z • featureLp δ hδ z) σ := by
  have hg := (Lp.memLp g).integrable (by norm_num)
  apply (hg.norm.mul_const ‖featureLp δ hδ 0‖).mono'
    ((Lp.aestronglyMeasurable g).smul (featureLp_continuous δ hδ).aestronglyMeasurable)
  filter_upwards with z
  rw [norm_smul,feature_norm_constant]

theorem actual_eval_adjoint (δ:ℝ) (hδ:0<δ) (g:TestL2 σ) :
    (evaluationCLM σ δ hδ).adjoint g = adjointCandidate σ δ hδ g := by
  apply ext_inner_left ℂ
  intro f
  rw [ContinuousLinearMap.adjoint_inner_right,adjointCandidate,← integral_inner (adjointCandidate_integrable σ δ hδ g)]
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [eval_coe_ae σ δ hδ f] with z hz
  rw [hz,inner_smul_right,RCLike.inner_apply]
  simp [regularEvolution,mul_comm,RCLike.inner_apply,inner_conj_symm]

/-- True LL* kernel pairing identity for every L² test vector. -/
theorem eval_adjoint_square (δ:ℝ) (hδ:0<δ) (g:TestL2 σ) :
    (‖(evaluationCLM σ δ hδ).adjoint g‖^2:ℂ) =
      ∫ z : ST×ST, featureKernel δ hδ z * (star (g z.1)*g z.2) ∂σ.prod σ := by
  let L := evaluationCLM σ δ hδ
  have hg : Integrable (fun z=>‖g z‖) σ := ((Lp.memLp g).integrable (by norm_num)).norm
  have hI : Integrable (fun z:ST×ST=>featureKernel δ hδ z*(star (g z.1)*g z.2)) (σ.prod σ) := by
    apply ((hg.mul_prod hg).const_mul (‖featureLp δ hδ 0‖^2)).mono'
    · exact (featureKernel_continuous δ hδ).aestronglyMeasurable.mul
        ((continuous_star.comp_aestronglyMeasurable ((Lp.aestronglyMeasurable g).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)).mul
          ((Lp.aestronglyMeasurable g).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))
    · filter_upwards with z
      simp only [norm_mul,norm_star]
      have hk := norm_inner_le_norm (𝕜:=ℂ) (featureLp δ hδ z.1) (featureLp δ hδ z.2)
      rw [feature_norm_constant δ hδ z.1,feature_norm_constant δ hδ z.2,← pow_two] at hk
      exact mul_le_mul_of_nonneg_right hk (by positivity)
  rw [integral_prod _ hI]
  change (‖L.adjoint g‖^2:ℂ) = _
  have he : (‖L.adjoint g‖^2:ℂ)=inner ℂ (L.adjoint g) (L.adjoint g) := (inner_self_eq_norm_sq_to_K (𝕜:=ℂ) (L.adjoint g)).symm
  rw [he,ContinuousLinearMap.adjoint_inner_left,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [eval_coe_ae σ δ hδ (L.adjoint g)] with z hz
  change (L (L.adjoint g)) z * star (g z) = _
  rw [hz,regularEvolution,actual_eval_adjoint,adjointCandidate,← integral_inner (adjointCandidate_integrable σ δ hδ g),
    ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with y
  rw [inner_smul_right]
  change (g y * featureKernel δ hδ (z,y))*star (g z) = _
  ring

end
end R367

-- FILE ActualRegularUpper
namespace R367
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1600000

def regularDensity {N:ℕ} (δ:ℝ) (hδ:0<δ) (f:Fin N→LineL2) (coeff:Fin N→ℝ) (z:SpaceTime) : ℝ≥0∞ :=
  ENNReal.ofReal (∑ j,coeff j*‖regularEvolution δ hδ (f j) z‖^2)

lemma regularDensity_measurable {N:ℕ} (δ:ℝ) (hδ:0<δ) (f:Fin N→LineL2) (coeff:Fin N→ℝ) :
    Measurable (regularDensity δ hδ f coeff) :=
  (Finset.measurable_sum _ fun j _=>measurable_const.mul ((regularEvolution_continuous δ hδ (f j)).measurable.norm.pow_const 2)).ennreal_ofReal

def actualUpperConst : ℝ := Real.sqrt 3*Real.sqrt (prefixScalar*kernelD^2)
lemma actualUpperConst_pos : 0<actualUpperConst := by
  unfold actualUpperConst kernelD
  have := prefixScalar_pos; positivity

/-- The actual Gram prefix receiver for regularized Schrödinger evaluation
on an arbitrary genuine weighted test measure. -/
theorem actual_eval_prefix (V:WeightedTest) (δ:ℝ) (hδ:0<δ)
    {N:ℕ} (f:Fin N→LineL2) (hf:Orthonormal ℂ f) :
    ∑ j,‖evaluationCLM V.measure δ hδ (f j)‖^4 ≤ prefixScalar*kernelD^2*((timeEnergy V.w) Set.univ).toReal*Real.log (1+(N:ℝ)) := by
  let σ := V.measure
  let L := evaluationCLM σ δ hδ
  let B := prefixScalar*kernelD^2*((timeEnergy V.w) Set.univ).toReal
  have hB : 0 ≤ B := by dsimp [B]; have := prefixScalar_pos; positivity
  refine gram_prefix_transfer L B hB ?_ f hf
  intro ι _ g hg
  by_cases hcard : Fintype.card ι=0
  · haveI : IsEmpty ι := Fintype.card_eq_zero_iff.1 hcard
    simp
  let r (i:ι) : SpaceTime→ℂ := (Lp.aestronglyMeasurable (g i)).mk (g i)
  have hr (i:ι) : Measurable (r i) := (Lp.aestronglyMeasurable (g i)).measurable_mk
  have hre (i:ι) : r i=ᵐ[σ]g i := (Lp.aestronglyMeasurable (g i)).ae_eq_mk.symm
  have hmem (i:ι) : MemLp (r i) 2 σ := (memLp_congr_ae (hre i)).2 (Lp.memLp (g i))
  have he (i:ι) : (hmem i).toLp (r i)=g i := by
    apply Lp.ext
    exact ((hmem i).coeFn_toLp).trans (hre i)
  have ho : Orthonormal ℂ (fun i=>(hmem i).toLp (r i)) := by simpa only [he] using hg
  have hpre := actual_kernel_prefix σ Prod.fst kernelD (featureKernel δ hδ) Finset.univ
    (by simpa using Nat.pos_of_ne_zero hcard : 1 ≤ Finset.univ.card)
    measurable_fst V.hw V.hw0 V.timeMarginal (featureKernel_continuous δ hδ).measurable
    (featureKernel_bound δ hδ) r hr hmem ho
  have hterm (i:ι) :
      ‖kernelPair σ (featureKernel δ hδ) (r i)‖^2 = ‖L.adjoint (g i)‖^4 := by
    unfold kernelPair
    have heq : ∫ z:SpaceTime×SpaceTime,featureKernel δ hδ z*(star (r i z.1)*r i z.2) ∂σ.prod σ =
      ∫ z:SpaceTime×SpaceTime,featureKernel δ hδ z*(star (g i z.1)*g i z.2) ∂σ.prod σ := by
      apply integral_congr_ae
      filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=σ) (ν:=σ)).ae_eq (hre i),
        (Measure.quasiMeasurePreserving_snd (μ:=σ) (ν:=σ)).ae_eq (hre i)] with z h1 h2
      change r i z.1 = g i z.1 at h1
      change r i z.2 = g i z.2 at h2
      rw [h1,h2]
    rw [heq,← eval_adjoint_square σ δ hδ,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_norm]
    ring
  simpa only [hterm,Finset.card_univ,B] using hpre

/-- Exact weighted mixed-density test upper estimate for actual regularized
evolution, with uniform joint N/β growth and no unproved receiver. -/
theorem actual_regular_weighted_upper {N:ℕ} (hN:1 ≤ N) (V:WeightedTest)
    (δ:ℝ) (hδ:0<δ) (f:Fin N→LineL2) (hf:Orthonormal ℂ f)
    (coeff:Fin N→ℝ) (hCoeff:∀ j,0 ≤ coeff j) {β:ℝ} (hβlo:3/2 ≤ β) (hβhi:β ≤ 2) :
    (∫⁻ z,regularDensity δ hδ f coeff z ∂V.measure) ≤ ENNReal.ofReal (actualUpperConst*growthRate β N*finCoeffNorm β coeff)*V.norm := by
  let L := evaluationCLM V.measure δ hδ
  let d (j:Fin N) : ℝ := ‖L (f j)‖^2
  let M := ((timeEnergy V.w) Set.univ).toReal
  let K := Real.sqrt (prefixScalar*kernelD^2*M)
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hK2 : K^2=prefixScalar*kernelD^2*M := Real.sq_sqrt (by have := prefixScalar_pos; positivity)
  have hsub (P:ℕ) (i:Fin P→Fin N) (hinj:Function.Injective i) :
      ∑ j,d (i j)^2 ≤ K^2*Real.log (1+(P:ℝ)) := by
    rw [hK2]
    have h := actual_eval_prefix V δ hδ (f ∘ i) (hf.comp i hinj)
    simpa only [d,L,Function.comp_apply,M,← pow_mul] using h
  have hpair := finite_crossover hN d coeff (fun j=>sq_nonneg _) hCoeff K β hK hβlo hβhi hsub
  have hI (j:Fin N) :
      (∫⁻ z,ENNReal.ofReal (‖regularEvolution δ hδ (f j) z‖^2) ∂V.measure) = ENNReal.ofReal (d j) := by
    have hmem := evaluation_mem V.measure δ hδ (f j)
    have hh := lp_sq_norm V.measure _ hmem
    have hfin := (lp_sq_mem_iff V.measure _ hmem.1).1 hmem
    change d j=(∫⁻ z,‖regularEvolution δ hδ (f j) z‖ₑ^2 ∂V.measure).toReal at hh
    simp_rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]
    rw [hh,ENNReal.ofReal_toReal hfin]
  have heq (z:SpaceTime) : regularDensity δ hδ f coeff z =
      ∑ j,ENNReal.ofReal (coeff j)*ENNReal.ofReal (‖regularEvolution δ hδ (f j) z‖^2) := by
    unfold regularDensity
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _=>mul_nonneg (hCoeff j) (sq_nonneg _))]
    exact Finset.sum_congr rfl fun j _=>ENNReal.ofReal_mul (hCoeff j)
  simp_rw [heq]
  rw [lintegral_finset_sum _ (fun j _=>measurable_const.mul
    ((regularEvolution_continuous δ hδ (f j)).measurable.norm.pow_const 2).ennreal_ofReal)]
  have hLI (j:Fin N) : (∫⁻ z,ENNReal.ofReal (coeff j)*ENNReal.ofReal (‖regularEvolution δ hδ (f j) z‖^2) ∂V.measure) = ENNReal.ofReal (coeff j)*ENNReal.ofReal (d j) := by
    rw [lintegral_const_mul _ ((regularEvolution_continuous δ hδ (f j)).measurable.norm.pow_const 2).ennreal_ofReal,hI]
  simp_rw [hLI]
  simp_rw [← ENNReal.ofReal_mul (hCoeff _)]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _=>mul_nonneg (hCoeff j) (sq_nonneg _))]
  refine (ENNReal.ofReal_le_ofReal hpair).trans_eq ?_
  have hR : 0 ≤ growthRate β N := (growthRate_pos hβhi hN).le
  have hC : 0 ≤ finCoeffNorm β coeff := Real.rpow_nonneg (Finset.sum_nonneg fun _ _=>Real.rpow_nonneg (abs_nonneg _) _) _
  unfold WeightedTest.norm actualUpperConst
  rw [← ENNReal.ofReal_toReal (measure_ne_top (timeEnergy V.w) _),ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
    ← ENNReal.ofReal_mul (by have := prefixScalar_pos; positivity),← Real.sqrt_eq_rpow]
  congr 1
  dsimp [K,M]
  rw [Real.sqrt_mul (by have := prefixScalar_pos; positivity)]
  ring

end
end R367

-- FILE ActualMixedNorm
namespace R367
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1000000

def spatialSup (ρ : SpaceTime→ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  essSup (fun x:ℝ=>ρ (t,x)) volume

def mixedNorm (ρ : SpaceTime→ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ t:ℝ,(spatialSup ρ t)^2)^(1/2:ℝ)

lemma spatialSup_le_iff (ρ : SpaceTime→ℝ≥0∞) (t:ℝ) (a:ℝ≥0∞) :
    spatialSup ρ t ≤ a ↔ volume {x:ℝ|a<ρ (t,x)}=0 := by
  constructor
  · intro h
    have hae : ∀ᵐ x:ℝ ∂volume, ρ (t,x) ≤ a := by
      filter_upwards [ENNReal.ae_le_essSup (μ:=volume) (fun x:ℝ=>ρ (t,x))] with x hx
      exact hx.trans h
    simpa only [not_le] using (ae_iff.1 hae)
  · intro h
    apply essSup_le_of_ae_le
    have hae : ∀ᵐ x:ℝ ∂volume, ρ (t,x) ≤ a := ae_iff.2 (by simpa only [not_le] using h)
    exact hae

lemma spatialSup_measurable {ρ : SpaceTime→ℝ≥0∞} (hρ:Measurable ρ) : Measurable (spatialSup ρ) := by
  apply measurable_of_Iic
  intro a
  have hS : MeasurableSet {z:SpaceTime|a<ρ z} := measurableSet_lt measurable_const hρ
  have h := measurable_measure_prodMk_left (ν:=volume) hS
  have he : spatialSup ρ ⁻¹' Iic a = (fun t:ℝ=>volume {x:ℝ|a<ρ (t,x)}) ⁻¹' {0} := by
    ext t
    exact spatialSup_le_iff ρ t a
  rw [he]
  exact (measurableSet_singleton 0).preimage h

lemma spatialSup_mono {ρ f : SpaceTime→ℝ≥0∞} (h : ρ ≤ f) : spatialSup ρ ≤ spatialSup f :=
  fun t=>essSup_mono_ae (Eventually.of_forall fun x=>h (t,x))

def box (n:ℕ) : Set SpaceTime := Icc (-(n:ℝ)) (n:ℝ) ×ˢ Icc (-(n:ℝ)) (n:ℝ)

def truncDensity (ρ:SpaceTime→ℝ≥0∞) (n:ℕ) : SpaceTime→ℝ≥0∞ :=
  (box n).indicator (fun z=>min (n:ℝ≥0∞) (ρ z))

lemma trunc_measurable {ρ:SpaceTime→ℝ≥0∞} (hρ:Measurable ρ) (n:ℕ) :
    Measurable (truncDensity ρ n) := (measurable_const.min hρ).indicator
      (measurableSet_Icc.prod measurableSet_Icc)

lemma trunc_le (ρ:SpaceTime→ℝ≥0∞) (n:ℕ) (z:SpaceTime) : truncDensity ρ n z ≤ ρ z := by
  by_cases hz:z∈box n <;> simp [truncDensity,hz,min_le_right]

lemma trunc_bounded (ρ:SpaceTime→ℝ≥0∞) (n:ℕ) (z:SpaceTime) : truncDensity ρ n z ≤ n := by
  by_cases hz:z∈box n <;> simp [truncDensity,hz,min_le_left]

lemma box_subset {n m:ℕ} (h:n ≤ m) : box n⊆box m := by
  intro z hz
  exact ⟨⟨by linarith [hz.1.1,(show (n:ℝ) ≤ m from by exact_mod_cast h)],by linarith [hz.1.2,(show (n:ℝ) ≤ m from by exact_mod_cast h)]⟩,
    ⟨by linarith [hz.2.1,(show (n:ℝ) ≤ m from by exact_mod_cast h)],by linarith [hz.2.2,(show (n:ℝ) ≤ m from by exact_mod_cast h)]⟩⟩

lemma trunc_mono (ρ:SpaceTime→ℝ≥0∞) : Monotone (truncDensity ρ) := by
  intro n m h z
  by_cases hz:z∈box n
  · simp only [truncDensity,indicator_of_mem hz,indicator_of_mem (box_subset h hz)]
    exact min_le_min_right _ (by exact_mod_cast h)
  · simp [truncDensity,hz]

lemma trunc_iSup (ρ:SpaceTime→ℝ≥0∞) (z:SpaceTime) : (⨆ n:ℕ,truncDensity ρ n z)=ρ z := by
  apply le_antisymm (iSup_le fun n=>trunc_le ρ n z)
  apply le_of_forall_lt
  intro a ha
  have ha' : a ≠ ⊤ := ne_of_lt (ha.trans_le le_top)
  obtain ⟨N,hN⟩ := exists_nat_gt (max |z.1| (max |z.2| a.toReal))
  have hz : z∈box N := by
    exact ⟨abs_le.1 (le_max_left _ _ |>.trans hN.le),abs_le.1 (le_max_left _ _ |>.trans (le_max_right _ _ |>.trans hN.le))⟩
  have han : a<(N:ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal ha',← ENNReal.ofReal_natCast]
    have hp : (0:ℝ)<N := lt_of_le_of_lt ENNReal.toReal_nonneg ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hN))
    exact (ENNReal.ofReal_lt_ofReal_iff hp).2 ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hN))
  exact (lt_min han ha).trans_le (by simpa [truncDensity,hz] using le_iSup (fun n=>truncDensity ρ n z) N)

lemma sup_trunc_iSup (ρ:SpaceTime→ℝ≥0∞) (t:ℝ) :
    (⨆ n:ℕ,spatialSup (truncDensity ρ n) t)=spatialSup ρ t := by
  apply le_antisymm (iSup_le fun n=>spatialSup_mono (trunc_le ρ n) t)
  apply essSup_le_of_ae_le
  have h : ∀ᵐ x:ℝ ∂volume, ∀ n:ℕ,truncDensity ρ n (t,x) ≤ spatialSup (truncDensity ρ n) t :=
    ae_all_iff.2 fun n=>ENNReal.ae_le_essSup _
  filter_upwards [h] with x hx
  rw [← trunc_iSup ρ (t,x)]
  exact iSup_le fun n=>(hx n).trans (le_iSup (fun n=>spatialSup (truncDensity ρ n) t) n)

lemma sup_trunc_bounded (ρ:SpaceTime→ℝ≥0∞) (n:ℕ) (t:ℝ) :
    spatialSup (truncDensity ρ n) t ≤ n :=
  essSup_le_of_ae_le _ (Eventually.of_forall fun x=>trunc_bounded ρ n (t,x))

lemma sup_trunc_zero (ρ:SpaceTime→ℝ≥0∞) (n:ℕ) {t:ℝ} (ht:t∉Icc (-(n:ℝ)) (n:ℝ)) :
    spatialSup (truncDensity ρ n) t=0 := by
  apply ENNReal.essSup_eq_zero_iff.2
  exact Eventually.of_forall fun x=>by
    have hbox : (t,x)∉box n := fun h=>ht h.1
    simp [truncDensity,hbox]

/-- The positive section of the truncated density at half of its essential
supremum. -/
def selectorSet (ρ:SpaceTime→ℝ≥0∞) (n:ℕ) : Set SpaceTime :=
  {z|spatialSup (truncDensity ρ n) z.1/2 < truncDensity ρ n z}

def selectorSection (ρ:SpaceTime→ℝ≥0∞) (n:ℕ) (t:ℝ) : Set ℝ :=
  (fun x=>(t,x)) ⁻¹' selectorSet ρ n

def selectorMass (ρ:SpaceTime→ℝ≥0∞) (n:ℕ) (t:ℝ) : ℝ≥0∞ :=
  volume (selectorSection ρ n t)

lemma selectorSet_measurable {ρ:SpaceTime→ℝ≥0∞} (hρ:Measurable ρ) (n:ℕ) :
    MeasurableSet (selectorSet ρ n) :=
  measurableSet_lt ((spatialSup_measurable (trunc_measurable hρ n)).comp measurable_fst |>.div_const _)
    (trunc_measurable hρ n)

lemma selectorMass_measurable {ρ:SpaceTime→ℝ≥0∞} (hρ:Measurable ρ) (n:ℕ) :
    Measurable (selectorMass ρ n) :=
  measurable_measure_prodMk_left (selectorSet_measurable hρ n)

lemma selectorSection_measurable {ρ:SpaceTime→ℝ≥0∞} (hρ:Measurable ρ) (n:ℕ) (t:ℝ) :
    MeasurableSet (selectorSection ρ n t) :=
  (selectorSet_measurable hρ n).preimage (measurable_const.prodMk measurable_id)

lemma selectorMass_finite {ρ:SpaceTime→ℝ≥0∞} (n:ℕ) (t:ℝ) :
    selectorMass ρ n t ≠ ⊤ := by
  have hsub : selectorSection ρ n t⊆Icc (-(n:ℝ)) (n:ℝ) := by
    intro x hx
    have hx' : spatialSup (truncDensity ρ n) t /2 < truncDensity ρ n (t,x) := hx
    by_contra h
    have hbox : (t,x)∉box n := fun hz=>h hz.2
    simp [truncDensity,hbox] at hx'
  exact ne_top_of_le_ne_top (isCompact_Icc.measure_ne_top)
    (measure_mono hsub)

lemma selectorMass_nonzero {ρ:SpaceTime→ℝ≥0∞} (n:ℕ) (t:ℝ)
    (hm:spatialSup (truncDensity ρ n) t ≠ 0) : selectorMass ρ n t ≠ 0 := by
  intro hz
  have he : spatialSup (truncDensity ρ n) t ≤ spatialSup (truncDensity ρ n) t/2 :=
    (spatialSup_le_iff (truncDensity ρ n) t _).2 hz
  let m := spatialSup (truncDensity ρ n) t
  have hfin : m ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (sup_trunc_bounded ρ n t)
  have hh := ENNReal.toReal_mono (b:=m/2) (by finiteness) he
  rw [ENNReal.toReal_div,ENNReal.toReal_ofNat] at hh
  exact (not_le_of_gt (ENNReal.toReal_pos hm hfin)) (by linarith)

def selector (ρ:SpaceTime→ℝ≥0∞) (n:ℕ) : SpaceTime→ℝ≥0∞ :=
  (selectorSet ρ n).indicator (fun z=>spatialSup (truncDensity ρ n) z.1/selectorMass ρ n z.1)

lemma selector_measurable {ρ:SpaceTime→ℝ≥0∞} (hρ:Measurable ρ) (n:ℕ) :
    Measurable (selector ρ n) := by
  unfold selector
  exact (((spatialSup_measurable (trunc_measurable hρ n)).comp measurable_fst).div
    ((selectorMass_measurable hρ n).comp measurable_fst)).indicator (selectorSet_measurable hρ n)

lemma selector_marginal {ρ:SpaceTime→ℝ≥0∞} (hρ:Measurable ρ) (n:ℕ) (t:ℝ) :
    (∫⁻ x:ℝ,selector ρ n (t,x))=spatialSup (truncDensity ρ n) t := by
  let m := spatialSup (truncDensity ρ n) t
  have he : (fun x:ℝ=>selector ρ n (t,x))=
      (selectorSection ρ n t).indicator (fun _=>m/selectorMass ρ n t) := by
    funext x
    rfl
  rw [he,lintegral_indicator_const (selectorSection_measurable hρ n t)]
  change m / selectorMass ρ n t * selectorMass ρ n t=m
  by_cases hm:m=0
  · simp [hm]
  · exact ENNReal.div_mul_cancel (selectorMass_nonzero n t hm) (selectorMass_finite n t)

lemma trunc_sup_integral_finite (ρ:SpaceTime→ℝ≥0∞) (n:ℕ) (p:ℕ) (hp:0<p) :
    (∫⁻ t:ℝ,(spatialSup (truncDensity ρ n) t)^p)<⊤ := by
  have h : (∫⁻ t:ℝ,(spatialSup (truncDensity ρ n) t)^p) ≤ ∫⁻ t:ℝ,(Icc (-(n:ℝ)) (n:ℝ)).indicator (fun _=>(n:ℝ≥0∞)^p) t := by
    apply lintegral_mono
    intro t
    change spatialSup (truncDensity ρ n) t ^ p ≤ _
    by_cases ht:t∈Icc (-(n:ℝ)) (n:ℝ)
    · rw [indicator_of_mem ht]
      exact pow_le_pow_left' (sup_trunc_bounded ρ n t) p
    · rw [sup_trunc_zero ρ n ht,indicator_of_notMem ht,zero_pow (ne_of_gt hp)]
  apply lt_of_le_of_lt h
  rw [lintegral_indicator_const measurableSet_Icc]
  exact ENNReal.mul_lt_top (by simp) (isCompact_Icc.measure_lt_top)

def selectorTest {ρ:SpaceTime→ℝ≥0∞} (hρ:Measurable ρ) (n:ℕ) : WeightedTest where
  V := selector ρ n
  hV := selector_measurable hρ n
  w := fun t=>(spatialSup (truncDensity ρ n) t).toReal
  hw := (spatialSup_measurable (trunc_measurable hρ n)).ennreal_toReal
  hw0 := fun _=>ENNReal.toReal_nonneg
  marginal := fun t=>by
    rw [selector_marginal hρ,ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (sup_trunc_bounded ρ n t))]
  finiteMass := by
    simp_rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (sup_trunc_bounded ρ n _))]
    simpa using trunc_sup_integral_finite ρ n 1 (by norm_num)
  finiteEnergy := by
    simp_rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (sup_trunc_bounded ρ n _))]
    exact trunc_sup_integral_finite ρ n 2 (by norm_num)

lemma selectorTest_norm {ρ:SpaceTime→ℝ≥0∞} (hρ:Measurable ρ) (n:ℕ) :
    (selectorTest hρ n).norm=(∫⁻ t:ℝ,spatialSup (truncDensity ρ n) t^2)^(1/2:ℝ) := by
  rw [WeightedTest.norm,timeEnergy,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  congr 1
  apply lintegral_congr
  intro t
  change ENNReal.ofReal ((spatialSup (truncDensity ρ n) t).toReal^2)=_
  rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg,ENNReal.ofReal_toReal
    (ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (sup_trunc_bounded ρ n t))]

lemma selectorTest_lower {ρ:SpaceTime→ℝ≥0∞} (hρ:Measurable ρ) (n:ℕ) :
    (∫⁻ t:ℝ,spatialSup (truncDensity ρ n) t^2)/2 ≤ ∫⁻ z,ρ z ∂(selectorTest hρ n).measure := by
  rw [(selectorTest hρ n).pairing hρ]
  change _ ≤ ∫⁻ z,selector ρ n z * ρ z ∂planarVol
  rw [lintegral_prod _ ((selector_measurable hρ n).mul hρ).aemeasurable,div_eq_mul_inv,
    ← lintegral_mul_const _ ((spatialSup_measurable (trunc_measurable hρ n)).pow_const 2)]
  apply lintegral_mono
  intro t
  let m := spatialSup (truncDensity ρ n) t
  have he : m^2*(2:ℝ≥0∞)⁻¹ = (∫⁻ x:ℝ,selector ρ n (t,x))*(m/2) := by
    rw [selector_marginal hρ,pow_two,div_eq_mul_inv,mul_assoc]
  change m^2*2⁻¹ ≤ ∫⁻ x:ℝ,selector ρ n (t,x)*ρ (t,x)
  have hm : Measurable (fun x:ℝ=>selector ρ n (t,x)) := (selector_measurable hρ n).comp (measurable_const.prodMk measurable_id)
  rw [he,← lintegral_mul_const _ hm]
  apply lintegral_mono
  intro x
  by_cases hx:(t,x)∈selectorSet ρ n
  · exact mul_le_mul_left' ((show m/2<truncDensity ρ n (t,x) from hx).le.trans (trunc_le ρ n _)) _
  · simp [selector,hx]

/-- Actual mixed norm recovery via section tests, with a harmless factor 2.
All selector weights, their time marginals and their finite integrals have
been constructed above. -/
theorem mixedNorm_of_dual_upper {ρ:SpaceTime→ℝ≥0∞} (hρ:Measurable ρ)
    (A:ℝ≥0∞) (hA:A ≠ ⊤)
    (hupper:∀ V:WeightedTest,(∫⁻ z,ρ z ∂V.measure) ≤ A*V.norm) :
    mixedNorm ρ ≤ 2*A := by
  have htr (n:ℕ) : (∫⁻ t:ℝ,spatialSup (truncDensity ρ n) t^2) ≤ (2*A)^2 := by
    let M := ∫⁻ t:ℝ,spatialSup (truncDensity ρ n) t^2
    have hM : M ≠ ⊤ := (trunc_sup_integral_finite ρ n 2 (by norm_num)).ne
    have h := (selectorTest_lower hρ n).trans (hupper (selectorTest hρ n))
    rw [selectorTest_norm] at h
    change M/2 ≤ A*M^(1/2:ℝ) at h
    have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top hA (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hM)) h
    rw [ENNReal.toReal_div,ENNReal.toReal_ofNat,ENNReal.toReal_mul,← ENNReal.toReal_rpow,← Real.sqrt_eq_rpow] at hr
    apply (ENNReal.toReal_le_toReal hM (by finiteness)).1
    rw [ENNReal.toReal_pow,ENNReal.toReal_mul,ENNReal.toReal_ofNat]
    by_cases hz:M.toReal=0
    · rw [hz]; positivity
    · have hs := Real.sqrt_pos.2 (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hz))
      have he := Real.sq_sqrt (ENNReal.toReal_nonneg (a:=M))
      have hh : Real.sqrt M.toReal ≤ 2*A.toReal := by
        apply le_of_mul_le_mul_right (a:=Real.sqrt M.toReal) _ hs
        nlinarith only [he,hr]
      nlinarith [pow_le_pow_left₀ hs.le hh 2]
  have he (t:ℝ) : spatialSup ρ t ^2=⨆ n:ℕ,spatialSup (truncDensity ρ n) t^2 := by
    rw [← sup_trunc_iSup,← ENNReal.rpow_two]
    exact (ENNReal.orderIsoRpow 2 (by norm_num)).map_iSup _ |>.trans (by simp [ENNReal.rpow_two])
  unfold mixedNorm
  simp_rw [he]
  rw [lintegral_iSup (fun n=>(spatialSup_measurable (trunc_measurable hρ n)).pow_const 2)]
  · have hS : (⨆ n:ℕ,∫⁻ t:ℝ,spatialSup (truncDensity ρ n) t^2) ≤ (2*A)^2 := iSup_le htr
    have h := ENNReal.rpow_le_rpow hS (by norm_num : (0:ℝ) ≤ 1/2)
    rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul] at h
    norm_num at h
    exact h
  · intro n m h t
    exact pow_le_pow_left' (spatialSup_mono (trunc_mono ρ h) t) _

end
end R367

-- FILE ActualEvolutionData
namespace R367
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal NNReal Topology Classical FourierTransform
noncomputable section
set_option maxHeartbeats 1800000

/-- Standard unitary Fourier convention: exp(-4π²itξ²). -/
def multiplier (δ t ξ : ℝ) : ℂ := star (schrFeature δ (t,0) ξ)

lemma multiplier_norm (δ t ξ:ℝ) : ‖multiplier δ t ξ‖=Real.exp (-δ*ξ^2) := by
  rw [multiplier,norm_star,feature_norm]

lemma multiplier_measurable (δ t:ℝ) : Measurable (multiplier δ t) :=
  continuous_star.measurable.comp (((feature_continuous δ).comp (continuous_const.prodMk continuous_id)).measurable)

lemma multiplier_mem (δ t:ℝ) (hδ:0 ≤ δ) (f:LineL2) :
    MemLp (fun ξ=>multiplier δ t ξ * f ξ) 2 volume := by
  refine (Lp.memLp f).mono ?_ ?_
  · exact (multiplier_measurable δ t).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)
  · filter_upwards with ξ
    rw [norm_mul,multiplier_norm]
    have hx : Real.exp (-δ*ξ^2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ξ])
    simpa using mul_le_mul_of_nonneg_right hx (norm_nonneg (f ξ))

def frequencyTime (δ t:ℝ) (hδ:0 ≤ δ) (f:LineL2) : LineL2 :=
  (multiplier_mem δ t hδ f).toLp (fun ξ=>multiplier δ t ξ * f ξ)

def actualTimeEvolution (t:ℝ) (f:LineL2) : LineL2 :=
  R367F.actualFourierL2.symm (frequencyTime 0 t (by norm_num) f)

lemma frequencyTime_zero_norm (t:ℝ) (f:LineL2) :
    ‖frequencyTime 0 t (by norm_num) f‖=‖f‖ := by
  unfold frequencyTime
  rw [Lp.norm_toLp,Lp.norm_def]
  congr 1
  apply eLpNorm_congr_norm_ae
  filter_upwards with ξ
  simp [norm_mul,multiplier_norm]

lemma timeEvolution_norm (t:ℝ) (f:LineL2) : ‖actualTimeEvolution t f‖=‖f‖ := by
  unfold actualTimeEvolution
  rw [LinearIsometryEquiv.norm_map,frequencyTime_zero_norm]

lemma multiplier_integrable_zero (t:ℝ) (f:LineL2) (hf:Integrable (fun ξ=>f ξ)) :
    Integrable (fun ξ=>multiplier 0 t ξ * f ξ) := by
  apply hf.norm.mono' ((multiplier_measurable 0 t).aestronglyMeasurable.mul hf.1)
  filter_upwards with ξ
  simp [norm_mul,multiplier_norm]

/-- The inverse Fourier oscillatory integral for integrable frequency data. -/
def inverseEvolutionIntegral (f:ℝ→ℂ) (z:SpaceTime) : ℂ :=
  ∫ ξ:ℝ, star (schrFeature 0 z ξ) * f ξ

lemma invEvolution_continuous {f:ℝ→ℂ} (hf:Integrable f) : Continuous (inverseEvolutionIntegral f) := by
  rw [continuous_iff_continuousAt]
  intro z
  apply continuousAt_of_dominated (bound:=fun ξ:ℝ=>‖f ξ‖)
  · exact Eventually.of_forall fun t=>((continuous_star.measurable.comp
      ((feature_continuous 0).comp (continuous_const.prodMk continuous_id)).measurable).aestronglyMeasurable.mul hf.1)
  · exact Eventually.of_forall fun t=>Eventually.of_forall fun ξ=>by simp [norm_mul,norm_star,feature_norm]
  · exact hf.norm
  · exact Eventually.of_forall fun ξ=>(((feature_continuous 0).comp (continuous_id.prodMk continuous_const)).star.mul
      continuous_const).continuousAt

lemma inverseEvolution_eq_fourier (f:ℝ→ℂ) (t x:ℝ) :
    inverseEvolutionIntegral f (t,x) = 𝓕⁻ (fun ξ=>multiplier 0 t ξ*f ξ) x := by
  rw [Real.fourierIntegralInv_eq']
  unfold inverseEvolutionIntegral
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [schrFeature,multiplier,← Complex.exp_conj,smul_eq_mul]
  have he : (starRingEnd ℂ) ((-(0*ξ^2):ℝ):ℂ)+(starRingEnd ℂ) (Complex.I*(timePhase (t,x) ξ:ℂ)) =
      ((2*Real.pi*ξ*x:ℝ):ℂ)*Complex.I +
      ((starRingEnd ℂ) ((-(0*ξ^2):ℝ):ℂ)+(starRingEnd ℂ) (Complex.I*(timePhase (t,0) ξ:ℂ))) := by
    simp [timePhase,Complex.conj_I,map_ofNat]
    push_cast; ring
  change (starRingEnd ℂ) (Complex.exp _) * f ξ = Complex.exp _ * ((starRingEnd ℂ) (Complex.exp _) * f ξ)
  rw [← Complex.exp_conj,← Complex.exp_conj,map_add,he,Complex.exp_add,← map_add]
  have hi : inner ℝ ξ x=ξ*x := by simp [RCLike.inner_apply,mul_comm]
  rw [hi]
  push_cast; ring

/-- Exact fixed-time inverse Fourier compatibility for integrable L² input. -/
lemma invEvolution_ae_time (f:LineL2) (hf:Integrable (fun ξ=>f ξ)) (t:ℝ) :
    (fun x:ℝ=>inverseEvolutionIntegral f (t,x)) =ᵐ[volume] actualTimeEvolution t f := by
  simp_rw [inverseEvolution_eq_fourier]
  exact R367F.fupInverse_ae (multiplier_integrable_zero t f hf) (multiplier_mem 0 t (by norm_num) f)

/-- A strictly positive Gaussian probability measure on the time axis; its
null sets are exactly Lebesgue null sets. This auxiliary measure makes the
joint L² realization a true isometry. -/
def auxTime : Measure ℝ := volume.withDensity (fun t=>ENNReal.ofReal ((Real.sqrt Real.pi)⁻¹*Real.exp (-1*t^2)))

instance : IsProbabilityMeasure auxTime := ⟨by
  rw [auxTime,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have hI := (integrable_exp_neg_mul_sq (b:=1) (by norm_num)).const_mul (Real.sqrt Real.pi)⁻¹
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _=>by positivity),
    integral_const_mul,integral_gaussian,div_one,inv_mul_cancel₀ (Real.sqrt_ne_zero'.2 Real.pi_pos),ENNReal.ofReal_one]⟩

lemma auxTime_ac_vol : auxTime ≪ (volume:Measure ℝ) := withDensity_absolutelyContinuous _ _
lemma vol_ac_auxTime : (volume:Measure ℝ) ≪ auxTime := by
  unfold auxTime
  exact withDensity_absolutelyContinuous' (by fun_prop) (Eventually.of_forall fun t=>by
    exact ne_of_gt (ENNReal.ofReal_pos.2 (by positivity)))

abbrev auxST : Measure SpaceTime := auxTime.prod (volume:Measure ℝ)
abbrev SpaceTimeL2 := Lp ℂ 2 auxST

lemma auxST_ac_planar : auxST ≪ planarVol := auxTime_ac_vol.prod Measure.AbsolutelyContinuous.rfl
lemma planar_ac_auxST : planarVol ≪ auxST := vol_ac_auxTime.prod Measure.AbsolutelyContinuous.rfl

lemma lp_energy_real (f:LineL2) : (∫⁻ ξ,‖f ξ‖ₑ^2) = ENNReal.ofReal ‖f‖^2 := by
  have h2 := Lp.memLp f
  have hfin := (lp_sq_mem_iff volume _ h2.1).1 h2
  have h := lp_sq_norm volume _ h2
  rw [Lp.toLp_coeFn] at h
  rw [← ENNReal.ofReal_toReal hfin,← h,ENNReal.ofReal_pow (norm_nonneg _) 2]

/-- For integrable frequency input, the joint actual solution has exactly
the frequency L² norm under the auxiliary time probability. -/
lemma core_evolution_energy (f:LineL2) (hf:Integrable (fun ξ=>f ξ)) :
    (∫⁻ z,‖inverseEvolutionIntegral f z‖ₑ^2 ∂auxST) = ENNReal.ofReal ‖f‖^2 := by
  rw [lintegral_prod _ ((invEvolution_continuous hf).measurable.enorm.pow_const 2).aemeasurable]
  have hsection (t:ℝ) :
      (∫⁻ x:ℝ,‖inverseEvolutionIntegral f (t,x)‖ₑ^2)= ENNReal.ofReal ‖f‖^2 := by
    have hh := invEvolution_ae_time f hf t
    have he : (fun x:ℝ=>‖inverseEvolutionIntegral f (t,x)‖ₑ^2) =ᵐ[volume] fun x=>‖actualTimeEvolution t f x‖ₑ^2 := hh.mono fun x hx=>by dsimp at hx ⊢; rw [hx]
    rw [lintegral_congr_ae he,lp_energy_real,timeEvolution_norm]
  simp_rw [hsection,lintegral_const,measure_univ,mul_one]

lemma core_evolution_mem (f:LineL2) (hf:Integrable (fun ξ=>f ξ)) :
    MemLp (inverseEvolutionIntegral f) 2 auxST :=
  (lp_sq_mem_iff auxST _ (invEvolution_continuous hf).aestronglyMeasurable).2
    (by rw [core_evolution_energy f hf]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

end
end R367

-- FILE ActualEvolution
namespace R367
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal NNReal Topology Classical FourierTransform
noncomputable section
set_option maxHeartbeats 1800000

def integrableFreq : Submodule ℂ LineL2 where
  carrier := {f|Integrable (fun ξ=>f ξ)}
  zero_mem' := by
    change Integrable (fun ξ=>(0:LineL2) ξ)
    exact (integrable_zero ℝ ℂ volume).congr (Lp.coeFn_zero ℂ 2 volume).symm
  add_mem' {f g} hf hg := by
    change Integrable (fun ξ=>f ξ) at hf
    change Integrable (fun ξ=>g ξ) at hg
    exact (hf.add hg).congr (Lp.coeFn_add f g).symm
  smul_mem' c f hf := by
    change Integrable (fun ξ=>f ξ) at hf
    exact (hf.smul c).congr (Lp.coeFn_smul c f).symm

lemma invIntegral_add {f g : ℝ→ℂ} (hf:Integrable f) (hg:Integrable g) :
    inverseEvolutionIntegral (f+g)=inverseEvolutionIntegral f+inverseEvolutionIntegral g := by
  funext z
  have hF : Integrable (fun ξ=>star (schrFeature 0 z ξ)*f ξ) :=
    hf.norm.mono' (((continuous_star.measurable.comp
      ((feature_continuous 0).comp (continuous_const.prodMk continuous_id)).measurable).aestronglyMeasurable).mul hf.1)
      (Eventually.of_forall fun ξ=>by simp [norm_mul,norm_star,feature_norm])
  have hG : Integrable (fun ξ=>star (schrFeature 0 z ξ)*g ξ) :=
    hg.norm.mono' (((continuous_star.measurable.comp
      ((feature_continuous 0).comp (continuous_const.prodMk continuous_id)).measurable).aestronglyMeasurable).mul hg.1)
      (Eventually.of_forall fun ξ=>by simp [norm_mul,norm_star,feature_norm])
  simp only [inverseEvolutionIntegral,Pi.add_apply,mul_add,integral_add hF hG]

lemma invIntegral_smul (f:ℝ→ℂ) (c:ℂ) : inverseEvolutionIntegral (c•f)=c•inverseEvolutionIntegral f := by
  funext z
  change (∫ ξ,star (schrFeature 0 z ξ)*(c*f ξ)) = c*(∫ ξ,star (schrFeature 0 z ξ)*f ξ)
  simp_rw [mul_left_comm (star (schrFeature 0 z _)) c]
  rw [integral_const_mul]

lemma invIntegral_congr {f g:ℝ→ℂ} (h:f=ᵐ[volume]g) :
    inverseEvolutionIntegral f=inverseEvolutionIntegral g := by
  funext z
  exact integral_congr_ae (h.mono fun ξ hξ=>by simp [inverseEvolutionIntegral,hξ])

def coreEvolution (f:integrableFreq) : SpaceTimeL2 :=
  (core_evolution_mem (f:LineL2) f.property).toLp (inverseEvolutionIntegral f.val)

lemma coreEvolution_norm (f:integrableFreq) : ‖coreEvolution f‖=‖f‖ := by
  have h := lp_sq_norm auxST _ (core_evolution_mem (f:LineL2) f.property)
  rw [core_evolution_energy (f:LineL2) f.property,ENNReal.toReal_pow,ENNReal.toReal_ofReal (norm_nonneg _)] at h
  change ‖coreEvolution f‖^2=‖f‖^2 at h
  nlinarith [norm_nonneg (coreEvolution f),norm_nonneg f]

def coreEvolutionIso : integrableFreq→ₗᵢ[ℂ] SpaceTimeL2 where
  toFun := coreEvolution
  map_add' f g := by
    unfold coreEvolution
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    have h1 : inverseEvolutionIntegral (fun ξ=>((f+g:integrableFreq):LineL2) ξ)=
        inverseEvolutionIntegral (fun ξ=>f.val ξ+g.val ξ) := invIntegral_congr (Lp.coeFn_add f.val g.val)
    rw [h1]
    change inverseEvolutionIntegral ((fun ξ=>f.val ξ)+(fun ξ=>g.val ξ)) =ᵐ[auxST] _
    rw [invIntegral_add f.property g.property]
  map_smul' c f := by
    unfold coreEvolution
    rw [← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    have h1 : inverseEvolutionIntegral (fun ξ=>((c•f:integrableFreq):LineL2) ξ)=
        inverseEvolutionIntegral (c•(fun ξ=>f.val ξ)) := invIntegral_congr (Lp.coeFn_smul c f.val)
    rw [h1,invIntegral_smul]
    rfl
  norm_map' := coreEvolution_norm

lemma integrableFreq_dense : DenseRange integrableFreq.subtypeL := by
  apply Dense.mono _ R367F.actualSchwartz_dense
  rintro x ⟨f,rfl⟩
  have hf : Integrable (fun ξ=>f.toLp 2 volume ξ) :=
    f.integrable.congr (f.coeFn_toLp 2 volume).symm
  exact ⟨⟨f.toLp 2 volume,hf⟩,rfl⟩

lemma integrableFreq_subtype_isometry : Isometry integrableFreq.subtypeL := fun _ _=>rfl

def actualEvolutionCLM : LineL2→L[ℂ] SpaceTimeL2 :=
  coreEvolutionIso.toContinuousLinearMap.extend integrableFreq.subtypeL integrableFreq_dense
    integrableFreq_subtype_isometry.isUniformInducing

lemma actualEvolution_on_core (f:integrableFreq) : actualEvolutionCLM f.val = coreEvolution f :=
  ContinuousLinearMap.extend_eq _ _ _ _ f

theorem actualEvolution_norm (f:LineL2) : ‖actualEvolutionCLM f‖=‖f‖ := by
  refine integrableFreq_dense.induction_on f
    (isClosed_eq (actualEvolutionCLM.continuous.norm) continuous_norm) ?_
  intro s
  change ‖actualEvolutionCLM s.val‖=‖s.val‖
  rw [actualEvolution_on_core,coreEvolution_norm]
  rfl

/-- Canonical jointly measurable actual Schrödinger evolution, extended from
the true inverse-Fourier phase on dense integrable L² data. -/
def actualEvolution (f:LineL2) : SpaceTime→ℂ :=
  (Lp.aestronglyMeasurable (actualEvolutionCLM f)).mk (actualEvolutionCLM f)

lemma actualEvolution_measurable (f:LineL2) : Measurable (actualEvolution f) :=
  (Lp.aestronglyMeasurable (actualEvolutionCLM f)).measurable_mk

lemma actualEvolution_rep (f:LineL2) :
    actualEvolution f =ᵐ[auxST] actualEvolutionCLM f :=
  (Lp.aestronglyMeasurable (actualEvolutionCLM f)).ae_eq_mk.symm

theorem actualEvolution_integrable_freq (f:LineL2) (hf:Integrable (fun ξ=>f ξ)) :
    actualEvolution f =ᵐ[auxST] inverseEvolutionIntegral f := by
  have h := actualEvolution_rep f
  rw [show actualEvolutionCLM f = coreEvolution ⟨f,hf⟩ from actualEvolution_on_core ⟨f,hf⟩] at h
  exact h.trans (core_evolution_mem f hf).coeFn_toLp

/-- Gaussian frequency contraction. -/
def damp (δ:ℝ) (hδ:0 ≤ δ) (f:LineL2) : LineL2 := frequencyTime δ 0 hδ f

lemma damp_integrable (δ:ℝ) (hδ:0<δ) (f:LineL2) : Integrable (fun ξ=>damp δ hδ.le f ξ) := by
  have hg : MemLp (multiplier δ 0) 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm (multiplier_measurable δ 0).aestronglyMeasurable).2
    have he (ξ:ℝ) : ‖multiplier δ 0 ξ‖^2=Real.exp (-(2*δ)*ξ^2) := by
      rw [multiplier_norm,pow_two,← Real.exp_add]
      congr 1; ring
    simp_rw [he]
    exact integrable_exp_neg_mul_sq (by positivity)
  have hi : Integrable (fun ξ=>multiplier δ 0 ξ*f ξ) := hg.integrable_mul (Lp.memLp f) (p:=2) (q:=2)
  exact hi.congr (multiplier_mem δ 0 hδ.le f).coeFn_toLp.symm

lemma regularEvolution_ae_damp (δ:ℝ) (hδ:0<δ) (f:LineL2) :
    regularEvolution δ hδ f =ᵐ[auxST] actualEvolutionCLM (damp δ hδ.le f) := by
  have hi := actualEvolution_on_core ⟨damp δ hδ.le f,damp_integrable δ hδ f⟩
  rw [hi]
  have hAll : regularEvolution δ hδ f =ᵐ[auxST] inverseEvolutionIntegral (damp δ hδ.le f) := by
    apply Eventually.of_forall
    intro z
    unfold regularEvolution featureLp inverseEvolutionIntegral
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(feature_mem δ hδ z).coeFn_toLp,(multiplier_mem δ 0 hδ.le f).coeFn_toLp] with ξ h1 h2
    rw [RCLike.inner_apply,h1]
    change f ξ*star (schrFeature δ z ξ)=star (schrFeature 0 z ξ)*(damp δ hδ.le f ξ)
    rw [show damp δ hδ.le f ξ = multiplier δ 0 ξ*f ξ from h2]
    unfold multiplier schrFeature
    change f ξ * (starRingEnd ℂ) (Complex.exp _) = (starRingEnd ℂ) (Complex.exp _) * ((starRingEnd ℂ) (Complex.exp _) * f ξ)
    rw [← Complex.exp_conj,← Complex.exp_conj,← Complex.exp_conj]
    have he : (starRingEnd ℂ) ((-(δ*ξ^2):ℝ)+Complex.I*(timePhase z ξ:ℂ)) =
      (starRingEnd ℂ) ((-(0*ξ^2):ℝ)+Complex.I*(timePhase z ξ:ℂ)) +
      (starRingEnd ℂ) ((-(δ*ξ^2):ℝ)+Complex.I*(timePhase (0,0) ξ:ℂ)) := by
      simp [timePhase,Complex.conj_I,map_ofNat]; push_cast; ring
    rw [he,Complex.exp_add]; ring
  exact hAll.trans (core_evolution_mem (damp δ hδ.le f) (damp_integrable δ hδ f)).coeFn_toLp.symm

end
end R367

-- FILE ActualEvolutionLimit
namespace R367
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal NNReal Topology Classical FourierTransform
noncomputable section
set_option maxHeartbeats 1400000

def regularStep (n:ℕ) : ℝ := 1/((n:ℝ)+1)
lemma regularStep_pos (n:ℕ) : 0<regularStep n := by unfold regularStep; positivity
lemma regularStep_tendsto : Tendsto regularStep atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

lemma damp_formula (δ:ℝ) (hδ:0 ≤ δ) (f:LineL2) :
    damp δ hδ f =ᵐ[volume] fun ξ=>((Real.exp (-δ*ξ^2)):ℂ)*f ξ := by
  have h := (multiplier_mem δ 0 hδ f).coeFn_toLp
  refine h.trans (Eventually.of_forall fun ξ=>?_ )
  change star (schrFeature δ (0,0) ξ)*f ξ = _
  have he : schrFeature δ (0,0) ξ = (Real.exp (-δ*ξ^2):ℂ) := by
    unfold schrFeature timePhase
    rw [Complex.ofReal_exp]
    congr 1
    simp [timePhase]
  have hs : star (schrFeature δ (0,0) ξ)=((Real.exp (-δ*ξ^2)):ℂ) := by
    rw [he]
    exact Complex.conj_ofReal _
  rw [hs]

/-- Strong frequency L² convergence of Gaussian regularization. -/
theorem damp_tendsto (f:LineL2) :
    Tendsto (fun n=>damp (regularStep n) (regularStep_pos n).le f) atTop (𝓝 f) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have he (n:ℕ) :
      ‖damp (regularStep n) (regularStep_pos n).le f - f‖^2 =
        ∫ ξ:ℝ,‖((Real.exp (-regularStep n*ξ^2):ℝ):ℂ)*f ξ-f ξ‖^2 := by
    let h := damp (regularStep n) (regularStep_pos n).le f-f
    have hh : (fun ξ:ℝ=>h ξ) =ᵐ[volume]
        fun ξ=>((Real.exp (-regularStep n*ξ^2):ℝ):ℂ)*f ξ-f ξ := by
      filter_upwards [Lp.coeFn_sub (damp (regularStep n) (regularStep_pos n).le f) f,
        damp_formula (regularStep n) (regularStep_pos n).le f] with ξ h1 h2
      change (damp (regularStep n) (regularStep_pos n).le f-f) ξ = _
      rw [h1]
      change damp (regularStep n) (regularStep_pos n).le f ξ - f ξ = _
      rw [h2]
    have hmem := (memLp_congr_ae hh).1 (Lp.memLp h)
    have hi := (memLp_two_iff_integrable_sq_norm hmem.1).1 hmem
    have hs := lp_sq_norm volume _ (Lp.memLp h)
    rw [Lp.toLp_coeFn] at hs
    change ‖h‖^2 = _ 
    have hhe : (fun ξ=>‖h ξ‖ₑ^2) =ᵐ[volume] (fun ξ=>‖((Real.exp (-regularStep n*ξ^2):ℝ):ℂ)*f ξ-f ξ‖ₑ^2) :=
      hh.mono fun ξ hξ=>by dsimp at hξ ⊢; rw [hξ]
    rw [hs,lintegral_congr_ae hhe]
    simp_rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x=>sq_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun x=>sq_nonneg _)]
  have hlim : Tendsto (fun n:ℕ=>∫ ξ:ℝ,‖((Real.exp (-regularStep n*ξ^2):ℝ):ℂ)*f ξ-f ξ‖^2)
      atTop (𝓝 0) := by
    have hInt := ((memLp_two_iff_integrable_sq_norm (Lp.memLp f).1).1 (Lp.memLp f)).const_mul 4
    have hh := tendsto_integral_of_dominated_convergence (μ:=volume)
      (F:=fun n:ℕ=>fun ξ:ℝ=>‖((Real.exp (-regularStep n*ξ^2):ℝ):ℂ)*f ξ-f ξ‖^2) (f:=fun _:ℝ=>0)
      (fun ξ:ℝ=>4*‖f ξ‖^2)
      (fun n=>(((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul (continuous_pow 2)))).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)).sub
        (Lp.aestronglyMeasurable f)).norm.pow 2)
      hInt
      (fun n=>Eventually.of_forall fun ξ=>by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        have hExp : Real.exp (-regularStep n*ξ^2) ≤ 1:= Real.exp_le_one_iff.2 (by nlinarith [regularStep_pos n,sq_nonneg ξ])
        have h := norm_sub_le (((Real.exp (-regularStep n*ξ^2):ℝ):ℂ)*f ξ) (f ξ)
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] at h
        have hnorm : ‖((Real.exp (-regularStep n*ξ^2):ℝ):ℂ)*f ξ-f ξ‖ ≤ 2*‖f ξ‖ :=
          h.trans (by nlinarith [mul_le_mul_of_nonneg_right hExp (norm_nonneg (f ξ))])
        have hpow := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        change ‖((Real.exp (-regularStep n*ξ^2):ℝ):ℂ)*f ξ-f ξ‖^2 ≤ 4*‖f ξ‖^2
        nlinarith [hpow])
      (Eventually.of_forall fun ξ=>by
        have hC : Continuous (fun δ:ℝ=>‖((Real.exp (-δ*ξ^2):ℝ):ℂ)*f ξ-f ξ‖^2) := by fun_prop
        simpa using (hC.continuousAt.tendsto (x:=0)).comp regularStep_tendsto)
    simpa using hh
  have h := (Real.continuous_sqrt.tendsto 0).comp hlim
  simp only [Real.sqrt_zero] at h
  convert h using 1
  funext n
  change ‖damp (regularStep n) (regularStep_pos n).le f-f‖ =
    Real.sqrt (∫ ξ:ℝ,‖((Real.exp (-regularStep n*ξ^2):ℝ):ℂ)*f ξ - f ξ‖^2)
  rw [← he,Real.sqrt_sq (norm_nonneg _)]

universe u v
/-- A finite collection of L² limits has one common a.e.-convergent
subsequence. This avoids any unproved joint representative assumption. -/
theorem finite_common_subsequence {X:Type u} [MeasurableSpace X] (μ:Measure X)
    {ι:Type v} [Fintype ι] (u:ι→ℕ→Lp ℂ 2 μ) (v:ι→Lp ℂ 2 μ)
    (h:∀ i,Tendsto (u i) atTop (𝓝 (v i))) :
    ∃ ns:ℕ→ℕ,StrictMono ns ∧ ∀ᵐ x ∂μ,∀ i,Tendsto (fun n=>u i (ns n) x) atTop (𝓝 (v i x)) := by
  have hfin (s:Finset ι) :
      ∃ ns:ℕ→ℕ,StrictMono ns ∧ ∀ᵐ x ∂μ,∀ i∈s,Tendsto (fun n=>u i (ns n) x) atTop (𝓝 (v i x)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨id,strictMono_id,Eventually.of_forall fun x i hi=>False.elim (Finset.notMem_empty _ hi)⟩
    | insert i s hi ih =>
      obtain ⟨ns,hns,hae⟩ := ih
      have hcon := (h i).comp hns.tendsto_atTop
      obtain ⟨ms,hms,hi_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hcon).exists_seq_tendsto_ae
      refine ⟨ns∘ms,hns.comp hms,?_⟩
      filter_upwards [hae,hi_ae] with x hx hxi
      intro j hj
      rcases Finset.mem_insert.1 hj with hji|hjs
      · subst j; exact hxi
      · exact (hx j hjs).comp hms.tendsto_atTop
  obtain ⟨ns,hns,hae⟩ := hfin Finset.univ
  exact ⟨ns,hns,hae.mono fun x hx i=>hx i (Finset.mem_univ _)⟩

def actualDensity {N:ℕ} (f:Fin N→LineL2) (coeff:Fin N→ℝ) (z:SpaceTime) : ℝ≥0∞ :=
  ENNReal.ofReal (∑ j,coeff j*‖actualEvolution (f j) z‖^2)

lemma actualDensity_measurable {N:ℕ} (f:Fin N→LineL2) (coeff:Fin N→ℝ) :
    Measurable (actualDensity f coeff) :=
  (Finset.measurable_sum _ fun j _=>measurable_const.mul ((actualEvolution_measurable (f j)).norm.pow_const 2)).ennreal_ofReal

/-- The actual nonregularized density satisfies the weighted test estimate
by Fatou, with genuine Lebesgue a.e. joint convergence. -/
theorem actual_density_weighted_upper {N:ℕ} (hN:1 ≤ N) (V:WeightedTest)
    (f:Fin N→LineL2) (hf:Orthonormal ℂ f) (coeff:Fin N→ℝ) (hCoeff:∀ j,0 ≤ coeff j)
    {β:ℝ} (hβlo:3/2 ≤ β) (hβhi:β ≤ 2) :
    (∫⁻ z,actualDensity f coeff z ∂V.measure) ≤ ENNReal.ofReal (actualUpperConst*growthRate β N*finCoeffNorm β coeff)*V.norm := by
  let u (i:Fin N) (n:ℕ) := actualEvolutionCLM (damp (regularStep n) (regularStep_pos n).le (f i))
  let v (i:Fin N) := actualEvolutionCLM (f i)
  have ht (i:Fin N) : Tendsto (u i) atTop (𝓝 (v i)) :=
    (actualEvolutionCLM.continuous.tendsto (f i)).comp (damp_tendsto (f i))
  obtain ⟨ns,hns,hae⟩ := finite_common_subsequence auxST u v ht
  have hreg : ∀ᵐ z ∂auxST,∀ n:ℕ,∀ i:Fin N,
      regularEvolution (regularStep n) (regularStep_pos n) (f i) z=u i n z :=
    ae_all_iff.2 fun n=>ae_all_iff.2 fun i=>regularEvolution_ae_damp _ _ _
  have hlim : ∀ᵐ z ∂auxST,∀ i:Fin N,actualEvolution (f i) z=v i z :=
    ae_all_iff.2 fun i=>actualEvolution_rep (f i)
  have hD : ∀ᵐ z ∂auxST,Tendsto (fun n=>regularDensity (regularStep (ns n)) (regularStep_pos (ns n)) f coeff z) atTop (𝓝 (actualDensity f coeff z)) := by
    filter_upwards [hae,hreg,hlim] with z h1 h2 h3
    unfold regularDensity actualDensity
    simp_rw [h2,h3]
    exact ENNReal.continuous_ofReal.tendsto _ |>.comp
      (tendsto_finset_sum _ fun i _=>tendsto_const_nhds.mul ((h1 i).norm.pow 2))
  have hac : V.measure≪auxST :=
    (withDensity_absolutelyContinuous _ _).trans planar_ac_auxST
  have hD' : ∀ᵐ z ∂V.measure,Tendsto (fun n=>regularDensity (regularStep (ns n)) (regularStep_pos (ns n)) f coeff z) atTop (𝓝 (actualDensity f coeff z)) := hac.ae_le hD
  let F (n:ℕ) := regularDensity (regularStep (ns n)) (regularStep_pos (ns n)) f coeff
  have heq : (fun z=>atTop.liminf (fun n=>F n z)) =ᵐ[V.measure] actualDensity f coeff :=
    hD'.mono fun z hz=>hz.liminf_eq
  rw [← lintegral_congr_ae heq]
  refine (lintegral_liminf_le (fun n=>regularDensity_measurable _ _ _ _)).trans ?_
  exact liminf_le_of_frequently_le' (Frequently.of_forall fun n=>
    actual_regular_weighted_upper hN V (regularStep (ns n)) (regularStep_pos (ns n)) f hf coeff hCoeff hβlo hβhi)

end
end R367

-- FILE ActualEnergyPackets
namespace R367
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal NNReal Topology Classical FourierTransform
noncomputable section
set_option maxHeartbeats 1200000

def packetFun (j:ℕ) : ℝ→ℂ :=
  (energyInterval j).indicator (fun _=>((Real.sqrt (energyIntervalLen j))⁻¹:ℂ))

lemma packet_interval_measurable (j:ℕ) : MeasurableSet (energyInterval j) := measurableSet_Icc
lemma packet_interval_volume (j:ℕ) : volume (energyInterval j)=ENNReal.ofReal (energyIntervalLen j) := by
  rw [energyInterval,Real.volume_Icc,energyIntervalLen]

lemma packet_measurable (j:ℕ) : Measurable (packetFun j) :=
  measurable_const.indicator (packet_interval_measurable j)

lemma packet_integrable_fun (j:ℕ) : Integrable (packetFun j) := by
  unfold packetFun
  exact integrable_indicator_iff (packet_interval_measurable j) |>.2 (integrableOn_const (hs:=by
    rw [packet_interval_volume]; exact ENNReal.ofReal_ne_top))

lemma packet_mem (j:ℕ) : MemLp (packetFun j) 2 volume := by
  apply (lp_sq_mem_iff _ _ (packet_measurable j).aestronglyMeasurable).2
  have h : (∫⁻ x,‖packetFun j x‖ₑ^2)=
      ENNReal.ofReal ((energyIntervalLen j)⁻¹) * volume (energyInterval j) := by
    have hsq (x:ℝ) : ‖packetFun j x‖ₑ^2=
        (energyInterval j).indicator (fun _=>ENNReal.ofReal ((energyIntervalLen j)⁻¹)) x := by
      by_cases hx:x∈energyInterval j
      · rw [packetFun,indicator_of_mem hx,indicator_of_mem hx,← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),
          norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),inv_pow,
          Real.sq_sqrt (energyIntervalLen_pos j).le]
      · simp [packetFun,hx]
    simp_rw [hsq]
    exact lintegral_indicator_const (packet_interval_measurable j) _
  rw [h,packet_interval_volume]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

def packet (j:ℕ) : LineL2 := (packet_mem j).toLp (packetFun j)

lemma packet_integrable (j:ℕ) : Integrable (fun ξ=>packet j ξ) :=
  (packet_integrable_fun j).congr (packet_mem j).coeFn_toLp.symm

theorem packet_orthonormal : Orthonormal ℂ packet := by
  rw [orthonormal_iff_ite]
  intro i j
  unfold packet
  rw [lp_inner_integral]
  by_cases hij:i=j
  · subst j
    rw [if_pos rfl]
    have hfun : (fun ξ=>packetFun i ξ*star (packetFun i ξ)) =
        (energyInterval i).indicator (fun _=>((energyIntervalLen i)⁻¹:ℂ)) := by
      funext ξ
      by_cases hx:ξ∈energyInterval i
      · rw [packetFun,indicator_of_mem hx,indicator_of_mem hx]
        change ((Real.sqrt (energyIntervalLen i):ℝ):ℂ)⁻¹ * (starRingEnd ℂ) (((Real.sqrt (energyIntervalLen i):ℝ):ℂ)⁻¹) = _
        rw [map_inv₀,Complex.conj_ofReal,← mul_inv,← pow_two,← Complex.ofReal_pow,Real.sq_sqrt (energyIntervalLen_pos i).le]
      · simp [packetFun,hx]
    rw [hfun,integral_indicator (packet_interval_measurable i),setIntegral_const,Measure.real,
      packet_interval_volume,ENNReal.toReal_ofReal (energyIntervalLen_pos i).le,Complex.real_smul,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt (energyIntervalLen_pos i)))]
  · rw [if_neg hij]
    have he (ξ:ℝ) : packetFun j ξ*star (packetFun i ξ)=0 := by
      by_cases hj:ξ∈energyInterval j
      · have hi:ξ∉energyInterval i := fun h=> Set.disjoint_left.1 (energyInterval_disjoint hij) h hj
        simp [packetFun,hi]
      · simp [packetFun,hj]
    simp_rw [he,integral_zero]

lemma packet_inv_eq (j:ℕ) :
    inverseEvolutionIntegral (packet j) = inverseEvolutionIntegral (packetFun j) :=
  invIntegral_congr (packet_mem j).coeFn_toLp

def packetTime : ℝ := (4*Real.pi^2)⁻¹
lemma packetTime_pos : 0<packetTime := by unfold packetTime; positivity

/-- Exact physical-time energy packet lower bound (squared amplitude).
The Fourier convention is the unitary e^{-2πixξ} convention. -/
theorem packet_evolution_lower {j:ℕ} (hj:1 ≤ j) {t:ℝ} (ht:t∈Icc 0 packetTime) :
    Real.cos 1 ^2 / (4*Real.sqrt j) ≤ ‖inverseEvolutionIntegral (packet j) (t,0)‖^2 := by
  let T := 4*Real.pi^2*t
  have hT0 : 0 ≤ T := by dsimp [T]; exact mul_nonneg (by positivity) ht.1
  have hT1 : T ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left ht.2 (by positivity : (0:ℝ) ≤ 4*Real.pi^2)
    unfold packetTime at h
    rwa [mul_inv_cancel₀ (by positivity : (4*Real.pi^2) ≠ 0)] at h
  have hT : T∈Icc (0:ℝ) 1 := ⟨hT0,hT1⟩
  let L := energyIntervalLen j
  have hL : 0<L := energyIntervalLen_pos j
  let J := ∫ ξ in energyInterval j, Complex.exp (-Complex.I*((T*(ξ^2-2*(j:ℝ))):ℝ))
  have hJ : (Real.cos 1)*L ≤ J.re := by
    unfold J
    change Real.cos 1*L ≤ Complex.reCLM (∫ ξ in energyInterval j,Complex.exp (-Complex.I*((T*(ξ^2-2*(j:ℝ))):ℝ)))
    rw [← Complex.reCLM.integral_comp_comm]
    · change Real.cos 1*L ≤ ∫ ξ in energyInterval j, (Complex.exp (-Complex.I * ((T*(ξ^2-2*(j:ℝ))):ℝ))).re
      have he (ξ:ℝ) : (Complex.exp (-Complex.I*((T*(ξ^2-2*(j:ℝ))):ℝ))).re =
          Real.cos (T*(ξ^2-2*(j:ℝ))) := by
        rw [show -Complex.I*((T*(ξ^2-2*(j:ℝ))):ℝ) = (((-(T*(ξ^2-2*(j:ℝ)))):ℝ):ℂ)*Complex.I by push_cast; ring,Complex.exp_ofReal_mul_I_re,Real.cos_neg]
      simp_rw [he]
      rw [show Real.cos 1*L=∫ _ in energyInterval j,Real.cos 1 by
        rw [setIntegral_const,smul_eq_mul,Measure.real,packet_interval_volume,
          ENNReal.toReal_ofReal hL.le,mul_comm]]
      apply setIntegral_mono_on
      · exact integrableOn_const (hs:=by rw [packet_interval_volume]; exact ENNReal.ofReal_ne_top)
      · exact (Real.continuous_cos.comp (continuous_const.mul ((continuous_pow 2).sub continuous_const))).continuousOn.integrableOn_Icc
      · exact packet_interval_measurable _
      · intro ξ hξ; exact cos_phase_lower_on_interval hT hξ
    · exact (Complex.continuous_exp.comp ((continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.mul ((continuous_pow 2).sub continuous_const)))))).continuousOn.integrableOn_Icc
  have hcos : 0<Real.cos 1 := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three],by linarith [Real.pi_gt_three]⟩
  have hJnorm : Real.cos 1 * L ≤ ‖J‖ := hJ.trans (Complex.re_le_norm _)
  have hevol : inverseEvolutionIntegral (packet j) (t,0) =
      ((Real.sqrt L)⁻¹:ℂ)*Complex.exp (-Complex.I*((T*2*(j:ℝ)):ℝ))*J := by
    rw [packet_inv_eq,inverseEvolutionIntegral,packetFun]
    rw [show (fun ξ=>star (schrFeature 0 (t,0) ξ)*(energyInterval j).indicator (fun _=>((Real.sqrt (energyIntervalLen j))⁻¹:ℂ)) ξ) =
      (energyInterval j).indicator (fun ξ=>star (schrFeature 0 (t,0) ξ)*((Real.sqrt (energyIntervalLen j))⁻¹:ℂ)) from by
        funext ξ; by_cases h:ξ∈energyInterval j <;> simp [h]]
    rw [integral_indicator (packet_interval_measurable j)]
    have he (ξ:ℝ) : star (schrFeature 0 (t,0) ξ)*((Real.sqrt (energyIntervalLen j))⁻¹:ℂ) =
        (((Real.sqrt L)⁻¹:ℂ)*Complex.exp (-Complex.I*((T*2*(j:ℝ)):ℝ)))*
          Complex.exp (-Complex.I*((T*(ξ^2-2*(j:ℝ))):ℝ)) := by
      rw [mul_assoc,← Complex.exp_add,schrFeature]
      change (starRingEnd ℂ) (Complex.exp _) * _ = _
      rw [← Complex.exp_conj,mul_comm]
      congr 1
      congr 1
      simp [timePhase,T,L,Complex.conj_I,map_ofNat]
      push_cast; ring
    simp_rw [he]
    rw [integral_const_mul]
  rw [hevol,norm_mul,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg L),Complex.norm_exp]
  have hE : Real.exp (-Complex.I*((T*2*(j:ℝ)):ℝ)).re=1 := by simp
  rw [hE,mul_one,mul_pow,inv_pow,Real.sq_sqrt hL.le]
  have hsq := pow_le_pow_left₀ (mul_nonneg hcos.le hL.le) hJnorm 2
  have hlen : (4*Real.sqrt j)⁻¹ ≤ L := (energyIntervalLen_bounds hj).1
  calc
    Real.cos 1^2 / (4*Real.sqrt j) ≤ Real.cos 1^2*L := by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hlen (sq_nonneg _)
    _ ≤ L⁻¹*‖J‖^2 := by
      have hh := mul_le_mul_of_nonneg_left hsq (inv_nonneg.2 hL.le)
      have he : L⁻¹*(Real.cos 1*L)^2=Real.cos 1^2*L := by field_simp [ne_of_gt hL]; ring
      rw [he] at hh
      exact hh

end
end R367

-- FILE ActualLowerRate
namespace R367
open Real Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

def energyRateFactor : ℝ := Real.sqrt (1-Real.exp (-1))*Real.exp (-1/(2*Real.exp 1))
lemma energyRateFactor_pos : 0<energyRateFactor := by
  unfold energyRateFactor
  have h := Real.exp_lt_one_iff.2 (by norm_num:(-1:ℝ)<0)
  exact mul_pos (Real.sqrt_pos.2 (sub_pos.2 h)) (Real.exp_pos _)

/-- Fully instantiated coefficient-duality witness for the exact finite-N
crossover. This uses the already checked scalar lemma, eliminating its
previous normalised-test assumption by actual discrete Hölder. -/
theorem energy_coeff_witness {β:ℝ} {N:ℕ} (hN:1 ≤ N) (hβlo:3/2 ≤ β) (hβhi:β ≤ 2) :
    ∃ coeff:Fin N→ℝ,(∀ j,0 ≤ coeff j) ∧ finCoeffNorm β coeff=1 ∧
      energyRateFactor*growthRate β N ≤ ∑ j,coeff j*((j.1:ℝ)+1)^(-(1/2:ℝ)) := by
  let q := β/(β-1)
  obtain ⟨lam,hlam,hNorm,hEq⟩ := dual_seq_attainment (β:=β) (by linarith) hN
  let a := Real.cos 1/Real.sqrt (8*Real.pi)
  have ha : 0<a := by
    dsimp [a]
    have hcos := Real.cos_pos_of_mem_Ioo (show (1:ℝ)∈Set.Ioo (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [Real.pi_gt_three],by linarith [Real.pi_gt_three]⟩)
    positivity
  let S := ∑ j∈range N,lam j*((j:ℝ)+1)^(-(1/2:ℝ))
  have htest (w:ℕ→ℝ) (hw:∀ j,0 ≤ w j)
      (hwNorm:(∑ j∈range N,w j^β)^(1/β)=1) :
      a*(∑ j∈range N,w j*((j:ℝ)+1)^(-(1/2:ℝ))) ≤ a*S := by
    apply mul_le_mul_of_nonneg_left _ ha.le
    have hnn (j:ℕ):0 ≤ ((j:ℝ)+1)^(-(1/2:ℝ)) := by positivity
    have h := Real.inner_le_Lp_mul_Lq_of_nonneg (range N) (holder_conj_beta (by linarith : 1<β))
      (fun j _=>hw j) (fun j _=>hnn j)
    have hterm (j:ℕ) : (((j:ℝ)+1)^(-(1/2:ℝ)))^(β/(β-1)) = ((j:ℝ)+1)^(-(β/(β-1))/2) := by
      rw [← Real.rpow_mul (by positivity)]
      congr 1; ring
    simp_rw [hterm] at h
    rw [hwNorm,one_mul] at h
    dsimp [S]
    rw [hEq]
    exact h
  have hlow := main_theorem_lower (β:=β) (N:=N) (C_val:=a*S) hN hβlo hβhi htest
  have h : energyRateFactor*growthRate β N ≤ S := by
    apply le_of_mul_le_mul_left _ ha
    calc a*(energyRateFactor*growthRate β N)=lowerConst*growthRate β N := by
          dsimp [a,energyRateFactor,lowerConst];ring
      _ ≤ _:=hlow
  refine ⟨fun j=>lam j.1,fun j=>hlam j,?_,?_⟩
  · unfold finCoeffNorm
    change (∑ j:Fin N,|lam j.1|^β)^(1/β)=1
    rw [Fin.sum_univ_eq_sum_range (f:=fun j:ℕ=>|lam j|^β)]
    simpa [abs_of_nonneg (hlam _)] using hNorm
  · change _ ≤ ∑ j:Fin N,lam j.1*((j.1:ℝ)+1)^(-(1/2:ℝ))
    rw [Fin.sum_univ_eq_sum_range (f:=fun j:ℕ=>lam j*((j:ℝ)+1)^(-(1/2:ℝ)))]
    exact h

end
end R367

-- FILE ActualPacketDensity
namespace R367
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1200000

def lowerPacketConst : ℝ := (Real.cos 1)^2/4*Real.sqrt packetTime
lemma lowerPacketConst_pos : 0<lowerPacketConst := by
  unfold lowerPacketConst
  have hp := Real.cos_pos_of_mem_Ioo (show (1:ℝ)∈Set.Ioo (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [Real.pi_gt_three],by linarith [Real.pi_gt_three]⟩)
  have := packetTime_pos; positivity

lemma continuous_esssup_point {g:ℝ→ℝ≥0∞} (hg:Continuous g) (x:ℝ) :
    g x ≤ essSup g volume := by
  by_contra! h
  let S := {y|essSup g volume<g y}
  have hS : IsOpen S := isOpen_lt continuous_const hg
  have hx : x∈S := h
  have hpos := hS.measure_pos (μ:=volume) ⟨x,hx⟩
  have hzero : volume S=0 := by
    simp only [S,← not_le,← ae_iff]
    exact ENNReal.ae_le_essSup _
  rw [hzero] at hpos
  exact (lt_irrefl _ hpos)

def packetFamily {N:ℕ} (j:Fin N) : LineL2 := packet (j.1+1)
lemma packetFamily_ON (N:ℕ) : Orthonormal ℂ (packetFamily (N:=N)) :=
  packet_orthonormal.comp (fun j:Fin N=>j.1+1) (by intro i j h; exact Fin.ext (Nat.add_right_cancel h))

/-- Actual orthonormal frequency packets witness the energy-harmonic lower
bound for the true jointly measurable Schrödinger L² evolution. -/
theorem actual_packet_mixed_lower {N:ℕ} (coeff:Fin N→ℝ) (hCoeff:∀ j,0 ≤ coeff j) :
    ENNReal.ofReal (lowerPacketConst*∑ j, coeff j*((j.1:ℝ)+1)^(-(1/2:ℝ))) ≤ mixedNorm (actualDensity packetFamily coeff) := by
  let ρ : SpaceTime→ℝ≥0∞ := fun z=>ENNReal.ofReal (∑ j,coeff j*‖inverseEvolutionIntegral (packetFamily j) z‖^2)
  have hρ : Continuous ρ := ENNReal.continuous_ofReal.comp
    (continuous_finset_sum _ fun j _=>continuous_const.mul
      ((invEvolution_continuous (packet_integrable (j.1+1))).norm.pow 2))
  have hae : actualDensity packetFamily coeff =ᵐ[auxST] ρ := by
    have h : ∀ᵐ z ∂auxST,∀ j:Fin N,actualEvolution (packetFamily j) z=inverseEvolutionIntegral (packetFamily j) z :=
      ae_all_iff.2 fun j=>actualEvolution_integrable_freq _ (packet_integrable (j.1+1))
    filter_upwards [h] with z hz
    simp [actualDensity,ρ,hz]
  have hplanar : actualDensity packetFamily coeff =ᵐ[planarVol] ρ := planar_ac_auxST.ae_le hae
  have hsup : spatialSup (actualDensity packetFamily coeff) =ᵐ[volume] spatialSup ρ := by
    have hh := Measure.ae_ae_eq_curry_of_prod hplanar
    filter_upwards [hh] with t ht
    exact essSup_congr_ae ht
  unfold mixedNorm
  have heq : (fun t:ℝ=>spatialSup (actualDensity packetFamily coeff) t^2) =ᵐ[volume] (fun t=>spatialSup ρ t^2) := hsup.mono fun t ht=>by dsimp at ht ⊢; rw [ht]
  rw [lintegral_congr_ae heq]
  let S := ∑ j:Fin N,coeff j*((j.1:ℝ)+1)^(-(1/2:ℝ))
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _=>mul_nonneg (hCoeff j) (by positivity)
  let a := (Real.cos 1)^2/4*S
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hpoint (t:ℝ) (ht:t∈Icc 0 packetTime) :
      ENNReal.ofReal a ≤ spatialSup ρ t := by
    apply le_trans _ (continuous_esssup_point ((hρ).comp (continuous_const.prodMk continuous_id)) 0)
    apply ENNReal.ofReal_le_ofReal
    dsimp [a,S,ρ]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hp := packet_evolution_lower (j:=j.1+1) (by omega) ht
    have he : (Real.cos 1)^2/4*(coeff j*((j.1:ℝ)+1)^(-(1/2:ℝ))) =
        coeff j*((Real.cos 1)^2/(4*Real.sqrt (j.1+1))) := by
      rw [Real.rpow_neg (by positivity),← Real.sqrt_eq_rpow]
      push_cast
      field_simp [ne_of_gt (Real.sqrt_pos.2 (by positivity : (0:ℝ)<(j.1:ℝ)+1))]
      ring
    rw [he]
    apply mul_le_mul_of_nonneg_left _ (hCoeff j)
    simpa [packetFamily,Nat.cast_add,Nat.cast_one] using hp
  have hInt : ENNReal.ofReal (a^2) * ENNReal.ofReal packetTime ≤ ∫⁻ t:ℝ,spatialSup ρ t^2 := by
    have hevol : volume (Icc (0:ℝ) packetTime)=ENNReal.ofReal packetTime := by rw [Real.volume_Icc,sub_zero]
    rw [← hevol,← lintegral_indicator_const measurableSet_Icc]
    apply lintegral_mono
    intro t
    by_cases ht:t∈Icc 0 packetTime
    · rw [indicator_of_mem ht,ENNReal.ofReal_pow ha]
      exact pow_le_pow_left' (hpoint t ht) 2
    · simp [ht]
  have hroot := ENNReal.rpow_le_rpow hInt (by norm_num : (0:ℝ) ≤ 1/2)
  have hE : (ENNReal.ofReal (a^2)*ENNReal.ofReal packetTime)^(1/2:ℝ) =
      ENNReal.ofReal (lowerPacketConst*S) := by
    rw [← ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_rpow_of_nonneg (by have := packetTime_pos; positivity) (by norm_num),
      ← Real.sqrt_eq_rpow,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ha]
    congr 1
    dsimp [a,lowerPacketConst];ring
  rwa [hE] at hroot

end
end R367

-- FILE ActualMain
namespace R367
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1600000

def complexCoeffNorm {N:ℕ} (β:ℝ) (coeff:Fin N→ℂ) : ℝ :=
  (∑ j,‖coeff j‖^β)^(1/β)

/-- Actual mixed-density quantity for arbitrary complex scalar coefficients
and the true jointly measurable Fourier realization. -/
def complexDensity {N:ℕ} (f:Fin N→LineL2) (coeff:Fin N→ℂ) (z:SpaceTime) : ℝ≥0∞ :=
  ‖∑ j, coeff j*(‖actualEvolution (f j) z‖^2:ℝ)‖ₑ

lemma mixedNorm_mono {ρ σ:SpaceTime→ℝ≥0∞} (h:ρ ≤ σ) : mixedNorm ρ ≤ mixedNorm σ := by
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  exact lintegral_mono fun t=>pow_le_pow_left' (spatialSup_mono h t) _

lemma complexDensity_dom {N:ℕ} (f:Fin N→LineL2) (coeff:Fin N→ℂ) :
    complexDensity f coeff ≤ actualDensity f (fun j=>‖coeff j‖) := by
  intro z
  unfold complexDensity actualDensity
  rw [← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  refine (norm_sum_le _ _).trans_eq ?_
  apply Finset.sum_congr rfl
  intro j _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]

lemma positiveDensity_eq_complex {N:ℕ} (f:Fin N→LineL2) (coeff:Fin N→ℝ) (hCoeff:∀ j,0 ≤ coeff j) :
    complexDensity f (fun j=>(coeff j:ℂ))=actualDensity f coeff := by
  funext z
  unfold complexDensity actualDensity
  rw [← ofReal_norm,show (∑ j, (coeff j:ℂ)*(‖actualEvolution (f j) z‖^2:ℝ)) =
      ((∑ j,coeff j*‖actualEvolution (f j) z‖^2:ℝ):ℂ) from by push_cast; rfl,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg fun j _=>mul_nonneg (hCoeff j) (sq_nonneg _))]

lemma coeff_positive_eq_complex {N:ℕ} (β:ℝ) (coeff:Fin N→ℝ) :
    complexCoeffNorm β (fun j=>(coeff j:ℂ))=finCoeffNorm β coeff := by
  unfold complexCoeffNorm finCoeffNorm
  simp [Complex.norm_real,Real.norm_eq_abs]

def upperFinal : ℝ := 2*actualUpperConst
def lowerFinal : ℝ := lowerPacketConst*energyRateFactor
lemma upperFinal_pos : 0<upperFinal := by unfold upperFinal; have := actualUpperConst_pos; positivity
lemma lowerFinal_pos : 0<lowerFinal := mul_pos lowerPacketConst_pos energyRateFactor_pos

/-- Exact actual estimate for all orthonormal inputs and arbitrary coefficients. -/
theorem actual_density_upper {N:ℕ} (hN:1 ≤ N) {β:ℝ} (hβlo:3/2 ≤ β) (hβhi:β ≤ 2)
    (f:Fin N→LineL2) (hf:Orthonormal ℂ f) (coeff:Fin N→ℂ) :
    mixedNorm (complexDensity f coeff) ≤ ENNReal.ofReal (upperFinal*growthRate β N) * ENNReal.ofReal (complexCoeffNorm β coeff) := by
  apply (mixedNorm_mono (complexDensity_dom f coeff)).trans
  let A := ENNReal.ofReal (actualUpperConst*growthRate β N*complexCoeffNorm β coeff)
  have h := mixedNorm_of_dual_upper (actualDensity_measurable f (fun j=>‖coeff j‖)) A ENNReal.ofReal_ne_top
    (fun V=>by
      have hh := actual_density_weighted_upper hN V f hf (fun j=>‖coeff j‖) (fun j=>norm_nonneg _) hβlo hβhi
      simpa [A,complexCoeffNorm,finCoeffNorm,abs_of_nonneg (norm_nonneg _)] using hh)
  refine h.trans_eq ?_
  dsimp [A,upperFinal]
  rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ← ENNReal.ofReal_mul (by have := actualUpperConst_pos; have := growthRate_pos hβhi hN; positivity)]
  congr 1
  ring

/-- The least valid constant, with the precise quantifiers of the paper:
all orthonormal families of length N in true complex L²(R), and all
complex coefficients. -/
def admissibleStrichartz (β:ℝ) (N:ℕ) (A:ℝ≥0∞) : Prop :=
  ∀ f:Fin N→LineL2, Orthonormal ℂ f → ∀ coeff:Fin N→ℂ,
    mixedNorm (complexDensity f coeff) ≤ A*ENNReal.ofReal (complexCoeffNorm β coeff)

def CβN (β:ℝ) (N:ℕ) : ℝ≥0∞ := sInf {A|admissibleStrichartz β N A}

def Cβ (β:ℝ) : ℝ≥0∞ := ⨆ N:ℕ,CβN β (N+1)

/-- Main Theorem 1.1, uniform in the original N and β and with the exact
critical profile including β=2. Both bounds are proved from actual
operators, kernels, orthonormal families and true constructed packets. -/
theorem theorem_1_1 {N:ℕ} (hN:1 ≤ N) {β:ℝ} (hβlo:3/2 ≤ β) (hβhi:β ≤ 2) :
    ENNReal.ofReal (lowerFinal*growthRate β N) ≤ CβN β N ∧
      CβN β N ≤ ENNReal.ofReal (upperFinal*growthRate β N) := by
  constructor
  · apply le_sInf
    intro A hA
    obtain ⟨coeff,hCoeff,hCoeffnorm,hCoeffrate⟩ := energy_coeff_witness hN hβlo hβhi
    have hlower := actual_packet_mixed_lower coeff hCoeff
    have hpos : 0 ≤ lowerPacketConst := lowerPacketConst_pos.le
    have hbase : ENNReal.ofReal (lowerFinal*growthRate β N) ≤ mixedNorm (actualDensity packetFamily coeff) := by
      apply le_trans _ hlower
      exact ENNReal.ofReal_le_ofReal (by
        unfold lowerFinal
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hCoeffrate hpos)
    have hAdm := hA packetFamily (packetFamily_ON N) (fun j=>(coeff j:ℂ))
    rw [positiveDensity_eq_complex packetFamily coeff hCoeff,coeff_positive_eq_complex,hCoeffnorm,ENNReal.ofReal_one,mul_one] at hAdm
    exact hbase.trans hAdm
  · apply sInf_le
    exact fun f hf coeff=>actual_density_upper hN hβlo hβhi f hf coeff

/-- Uniform positive constants independent of dimension N or endpoint
distance. -/
theorem main_crossover :
    ∃ c C:ℝ,0<c ∧ 0<C ∧ ∀ N:ℕ,1 ≤ N→∀ β:ℝ,3/2 ≤ β→β ≤ 2→
       ENNReal.ofReal (c*growthRate β N) ≤ CβN β N ∧
       CβN β N ≤ ENNReal.ofReal (C*growthRate β N) :=
  ⟨lowerFinal,upperFinal,lowerFinal_pos,upperFinal_pos,
    fun N hN β hlo hhi=>theorem_1_1 hN hlo hhi⟩

/-- Infinite-cardinality assertion in the original strict range. -/
theorem theorem_1_1_asymptotic {β:ℝ} (hβlo:3/2 ≤ β) (hβhi:β<2) :
    ENNReal.ofReal (lowerFinal*(2-β)^(-(1/2:ℝ))) ≤ Cβ β ∧
      Cβ β ≤ ENNReal.ofReal (upperFinal*(2-β)^(-(1/2:ℝ))) := by
  constructor
  · obtain ⟨N,hN⟩ := exists_nat_ge (Real.exp ((2-β)⁻¹))
    have hlog : (2-β)⁻¹ ≤ Real.log (1+((N+1:ℕ):ℝ)) := by
      rw [← Real.log_exp ((2-β)⁻¹)]
      exact Real.log_le_log (Real.exp_pos _) (by push_cast; linarith)
    have hr : growthRate β (N+1)=(2-β)^(-(1/2:ℝ)) := by
      rw [growthRate,if_neg (ne_of_lt hβhi),min_eq_right]
      rw [Real.rpow_neg (by linarith),← Real.inv_rpow (by linarith),← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_sqrt hlog
    have h := (theorem_1_1 (N:=N+1) (by omega) hβlo hβhi.le).1
    rw [hr] at h
    exact h.trans (le_iSup (fun M=>CβN β (M+1)) N)
  · apply iSup_le
    intro N
    have h := (theorem_1_1 (N:=N+1) (by omega) hβlo hβhi.le).2
    apply h.trans
    apply ENNReal.ofReal_le_ofReal
    rw [growthRate,if_neg (ne_of_lt hβhi)]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) upperFinal_pos.le

end
end R367

-- FILE ActualPhysical
namespace R367
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal NNReal Topology Classical FourierTransform
noncomputable section
set_option maxHeartbeats 1600000

lemma frequencyTime_sub (δ t:ℝ) (hδ:0 ≤ δ) (f g:LineL2) :
    frequencyTime δ t hδ (f-g)=frequencyTime δ t hδ f-frequencyTime δ t hδ g := by
  apply Lp.ext
  filter_upwards [(multiplier_mem δ t hδ (f-g)).coeFn_toLp,
    (multiplier_mem δ t hδ f).coeFn_toLp,(multiplier_mem δ t hδ g).coeFn_toLp,
    Lp.coeFn_sub f g,Lp.coeFn_sub (frequencyTime δ t hδ f) (frequencyTime δ t hδ g)] with ξ h1 h2 h3 h4 h5
  change frequencyTime δ t hδ (f-g) ξ = _
  rw [show frequencyTime δ t hδ (f-g) ξ = _ from h1,h4,h5]
  change multiplier δ t ξ*(f ξ-g ξ) = frequencyTime δ t hδ f ξ-frequencyTime δ t hδ g ξ
  rw [show frequencyTime δ t hδ f ξ = _ from h2,show frequencyTime δ t hδ g ξ = _ from h3,mul_sub]

lemma actualTimeEvolution_sub (t:ℝ) (f g:LineL2) :
    actualTimeEvolution t (f-g)=actualTimeEvolution t f-actualTimeEvolution t g := by
  unfold actualTimeEvolution
  rw [frequencyTime_sub,map_sub]

lemma actualTimeEvolution_isometry (t:ℝ) : Isometry (actualTimeEvolution t) :=
  Isometry.of_dist_eq fun f g=>by
    simp_rw [dist_eq_norm,← actualTimeEvolution_sub,timeEvolution_norm]

/-- The jointly measurable solution agrees, at almost every time, with
the genuine fixed-time unitary inverse Fourier solution. -/
theorem actualEvolution_ae_fixed_time (f:LineL2) :
    ∀ᵐ t ∂(volume:Measure ℝ), (fun x=>actualEvolution f (t,x)) =ᵐ[volume] actualTimeEvolution t f := by
  let F (n:ℕ) := damp (regularStep n) (regularStep_pos n).le f
  have hF : Tendsto F atTop (𝓝 f) := damp_tendsto f
  have huv : Tendsto (fun n=>actualEvolutionCLM (F n)) atTop (𝓝 (actualEvolutionCLM f)) :=
    (actualEvolutionCLM.continuous.tendsto f).comp hF
  obtain ⟨ns,hns,hae⟩ := (tendstoInMeasure_of_tendsto_Lp huv).exists_seq_tendsto_ae
  have hcore : ∀ᵐ z ∂auxST,∀ n, inverseEvolutionIntegral (F n) z = actualEvolutionCLM (F n) z := by
    apply ae_all_iff.2
    intro n
    exact (actualEvolution_integrable_freq (F n) (damp_integrable (regularStep n) (regularStep_pos n) f)).symm.trans (actualEvolution_rep (F n))
  have hjoint : ∀ᵐ z ∂auxST,
      Tendsto (fun n=>inverseEvolutionIntegral (F (ns n)) z) atTop (𝓝 (actualEvolution f z)) := by
    filter_upwards [hae,hcore,actualEvolution_rep f] with z h1 h2 h3
    simp_rw [h2,h3]
    exact h1
  have ht := Measure.ae_ae_of_ae_prod (planar_ac_auxST.ae_le hjoint)
  filter_upwards [ht] with t ht
  have htime : Tendsto (fun n=>actualTimeEvolution t (F (ns n))) atTop (𝓝 (actualTimeEvolution t f)) :=
    ((actualTimeEvolution_isometry t).continuous.tendsto f).comp (hF.comp hns.tendsto_atTop)
  obtain ⟨ms,hms,hmae⟩ := (tendstoInMeasure_of_tendsto_Lp htime).exists_seq_tendsto_ae
  have hfcore : ∀ᵐ x ∂(volume:Measure ℝ),∀ n, inverseEvolutionIntegral (F n) (t,x)=actualTimeEvolution t (F n) x := by
    exact ae_all_iff.2 fun n=>invEvolution_ae_time (F n) (damp_integrable (regularStep n) (regularStep_pos n) f) t
  filter_upwards [ht,hmae,hfcore] with x h1 h2 h3
  have h1' := h1.comp hms.tendsto_atTop
  simp_rw [h3] at h1'
  exact tendsto_nhds_unique h1' h2

/-- Physical Schrödinger evolution, with the actual unitary Fourier
transform of the original physical-space input. -/
def physicalEvolution (f:LineL2) : SpaceTime→ℂ := actualEvolution (R367F.actualFourierL2 f)

theorem physicalEvolution_ae_fixed_time (f:LineL2) :
    ∀ᵐ t ∂(volume:Measure ℝ), (fun x=>physicalEvolution f (t,x)) =ᵐ[volume]
      R367F.actualFourierL2.symm (frequencyTime 0 t (by norm_num) (R367F.actualFourierL2 f)) :=
  actualEvolution_ae_fixed_time _

def physicalDensity {N:ℕ} (f:Fin N→LineL2) (coeff:Fin N→ℂ) (z:SpaceTime) : ℝ≥0∞ :=
  ‖∑ j,coeff j*(‖physicalEvolution (f j) z‖^2:ℝ)‖ₑ

lemma fourier_ON {N:ℕ} {f:Fin N→LineL2} (hf:Orthonormal ℂ f) :
    Orthonormal ℂ (fun j=>R367F.actualFourierL2 (f j)) :=
  (R367F.actualFourierL2.toLinearIsometry.orthonormal_comp_iff).2 hf

lemma inverse_fourier_ON {N:ℕ} {f:Fin N→LineL2} (hf:Orthonormal ℂ f) :
    Orthonormal ℂ (fun j=>R367F.actualFourierL2.symm (f j)) :=
  (R367F.actualFourierL2.symm.toLinearIsometry.orthonormal_comp_iff).2 hf

def physicalAdmissible (β:ℝ) (N:ℕ) (A:ℝ≥0∞) : Prop :=
  ∀ f:Fin N→LineL2,Orthonormal ℂ f→∀ coeff:Fin N→ℂ,
    mixedNorm (physicalDensity f coeff) ≤ A*ENNReal.ofReal (complexCoeffNorm β coeff)

theorem physicalAdmissible_iff (β:ℝ) (N:ℕ) (A:ℝ≥0∞) :
    physicalAdmissible β N A ↔ admissibleStrichartz β N A := by
  constructor
  · intro h f hf coeff
    have hh := h (fun j=>R367F.actualFourierL2.symm (f j)) (inverse_fourier_ON hf) coeff
    unfold physicalDensity physicalEvolution at hh
    simp only [LinearIsometryEquiv.apply_symm_apply] at hh
    exact hh
  · intro h f hf coeff
    exact h _ (fourier_ON hf) coeff

theorem physical_CβN_eq (β:ℝ) (N:ℕ) :
    sInf {A|physicalAdmissible β N A}=CβN β N := by
  unfold CβN
  congr 1
  ext A
  exact physicalAdmissible_iff β N A

end
end R367

-- FILE ActualSubcritical
namespace R367
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal NNReal Topology Classical
noncomputable section

lemma complexCoeffNorm_le {N:ℕ} (coeff:Fin N→ℂ) {β γ:ℝ}
    (hβ:0<β) (hγ:β≤γ) :
    complexCoeffNorm γ coeff ≤ complexCoeffNorm β coeff := by
  let c : ℕ→ℝ := fun j=>if h:j<N then ‖coeff ⟨j,h⟩‖ else 0
  have hc (j:ℕ):0≤c j := by dsimp [c]; split_ifs <;> positivity
  have h := lp_norm_mono (lam:=c) (N:=N) (p:=β) (r:=γ) hβ hγ hc
  rw [← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range] at h
  have he (j:Fin N):c j.1=‖coeff j‖ := by simp [c,j.isLt]
  simp_rw [he] at h
  exact h

lemma admissible_beta_mono {β γ:ℝ} (hβ:0<β) (hγ:β≤γ) {N:ℕ} {A:ℝ≥0∞}
    (h:admissibleStrichartz γ N A) : admissibleStrichartz β N A := by
  intro f hf coeff
  exact (h f hf coeff).trans (mul_le_mul_left' (ENNReal.ofReal_le_ofReal (complexCoeffNorm_le coeff hβ hγ)) _)

lemma CβN_antitone {β γ:ℝ} (hβ:0<β) (hγ:β≤γ) (N:ℕ) :
    CβN β N ≤ CβN γ N := by
  apply le_sInf
  intro A hA
  exact sInf_le (admissible_beta_mono hβ hγ hA)

theorem subcritical_upper {N:ℕ} (hN:1≤N) {β:ℝ} (hβlo:1≤β) (hβhi:β≤3/2) :
    CβN β N ≤ ENNReal.ofReal (upperFinal*Real.sqrt 2) := by
  apply (CβN_antitone (by linarith) hβhi N).trans
  apply (theorem_1_1 hN (by norm_num : (3/2:ℝ)≤3/2) (by norm_num : (3/2:ℝ)≤2)).2.trans
  apply ENNReal.ofReal_le_ofReal
  unfold growthRate
  rw [if_neg (by norm_num : (3/2:ℝ)≠2)]
  have h : (2-3/2:ℝ)^(-(1/2:ℝ))=Real.sqrt 2 := by
    rw [Real.rpow_neg (by norm_num),← Real.inv_rpow (by norm_num),← Real.sqrt_eq_rpow]
    norm_num
  rw [h]
  exact mul_le_mul_of_nonneg_left (min_le_right _ _) upperFinal_pos.le

/-- Positive lower bound independent of all subcritical parameters; only
one actual orthonormal packet is selected. -/
theorem subcritical_lower {N:ℕ} (hN:1≤N) {β:ℝ} (hβ:0<β) :
    ENNReal.ofReal lowerPacketConst ≤ CβN β N := by
  letI : NeZero N := ⟨by omega⟩
  let c : Fin N→ℝ := fun j=>if j=0 then 1 else 0
  have hc (j:Fin N):0≤c j := by dsimp [c]; split_ifs <;> norm_num
  have hnorm : finCoeffNorm β c=1 := by
    unfold finCoeffNorm
    have hterm (j:Fin N):|c j|^β=if j=0 then 1 else 0 := by
      by_cases hj:j=0 <;> simp [c,hj,Real.zero_rpow (ne_of_gt hβ)]
    simp_rw [hterm]
    simp
  have hsum : (∑ j:Fin N,c j*((j.1:ℝ)+1)^(-(1/2:ℝ)))=1 := by
    have hterm (j:Fin N) : c j*((j.1:ℝ)+1)^(-(1/2:ℝ))=if j=0 then 1 else 0 := by
      by_cases hj:j=0
      · subst j; simp [c]
      · simp [c,hj]
    simp_rw [hterm]; simp
  apply le_sInf
  intro A hA
  have h := hA packetFamily (packetFamily_ON N) (fun j=>(c j:ℂ))
  rw [positiveDensity_eq_complex packetFamily c hc,coeff_positive_eq_complex,hnorm,ENNReal.ofReal_one,mul_one] at h
  have hl := actual_packet_mixed_lower c hc
  rw [hsum,mul_one] at hl
  exact hl.trans h

theorem all_subcritical_constants {N:ℕ} (hN:1≤N) {β:ℝ} (hβlo:1≤β) (hβhi:β≤3/2) :
    ENNReal.ofReal lowerPacketConst ≤ CβN β N ∧
      CβN β N ≤ ENNReal.ofReal (upperFinal*Real.sqrt 2) :=
  ⟨subcritical_lower hN (by linarith),subcritical_upper hN hβlo hβhi⟩

end
end R367

namespace R367
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal NNReal Topology Classical
noncomputable section

lemma complexCoeffNorm_nonneg {N:ℕ} (β:ℝ) (coeff:Fin N→ℂ) :
    0 ≤ complexCoeffNorm β coeff :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _=>Real.rpow_nonneg (norm_nonneg _) _) _

lemma complexCoeffNorm_zero {N:ℕ} {β:ℝ} (hβ:0<β) (coeff:Fin N→ℂ)
    (hz:complexCoeffNorm β coeff=0) : ∀ j,coeff j=0 := by
  unfold complexCoeffNorm at hz
  have hsum : ∑ j,‖coeff j‖^β=0 :=
    (Real.rpow_eq_zero (Finset.sum_nonneg fun _ _=>Real.rpow_nonneg (norm_nonneg _) _)
      (ne_of_gt (one_div_pos.2 hβ))).1 hz
  intro j
  have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun i _=>Real.rpow_nonneg (norm_nonneg (coeff i)) β)).1 hsum j (Finset.mem_univ j)
  exact norm_eq_zero.1 ((Real.rpow_eq_zero (norm_nonneg _) (ne_of_gt hβ)).1 hj)

lemma mixedNorm_zero : mixedNorm (fun _=>0)=0 := by
  unfold mixedNorm spatialSup
  simp

theorem top_admissible {β:ℝ} (hβ:0<β) (N:ℕ) : admissibleStrichartz β N ⊤ := by
  intro f hf coeff
  by_cases hz:complexCoeffNorm β coeff=0
  · have he := complexCoeffNorm_zero hβ coeff hz
    have hden : complexDensity f coeff=fun _=>0 := by funext z; simp [complexDensity,he]
    simp [hden,hz,mixedNorm_zero]
  · have hp : 0<complexCoeffNorm β coeff := lt_of_le_of_ne (complexCoeffNorm_nonneg β coeff) (Ne.symm hz)
    rw [ENNReal.top_mul (ne_of_gt (ENNReal.ofReal_pos.2 hp))]
    exact le_top

/-- The infimum of the actual admissible constants is itself admissible. -/
theorem least_CβN_admissible {β:ℝ} (hβ:0<β) (N:ℕ) :
    admissibleStrichartz β N (CβN β N) := by
  let S := {A:ℝ≥0∞|admissibleStrichartz β N A}
  haveI : Nonempty S := ⟨⟨⊤,top_admissible hβ N⟩⟩
  intro f hf coeff
  change mixedNorm (complexDensity f coeff) ≤ sInf S * ENNReal.ofReal (complexCoeffNorm β coeff)
  rw [sInf_eq_iInf',ENNReal.iInf_mul (by simp)]
  exact le_iInf fun A=>A.property f hf coeff

theorem Cβ_endpoint_unbounded : Cβ 2=⊤ := by
  by_contra hfin
  let C := (Cβ 2).toReal
  let R := C/lowerFinal+1
  have hR : 0<R := by dsimp [R,C]; have := lowerFinal_pos; positivity
  obtain ⟨N,hN⟩ := exists_nat_ge (Real.exp (R^2))
  have hlog : R^2 ≤ Real.log (1+((N+1:ℕ):ℝ)) := by
    rw [← Real.log_exp (R^2)]
    exact Real.log_le_log (Real.exp_pos _) (by push_cast; linarith)
  have h := (theorem_1_1 (N:=N+1) (by omega) (by norm_num:(3/2:ℝ)≤2) (by norm_num:(2:ℝ)≤2)).1
  have h' := h.trans (le_iSup (fun n=>CβN 2 (n+1)) N)
  rw [growthRate,if_pos rfl] at h'
  have hr := ENNReal.toReal_mono hfin h'
  rw [ENNReal.toReal_ofReal (by have := lowerFinal_pos; positivity)] at hr
  have hs := Real.sqrt_le_sqrt hlog
  rw [Real.sqrt_sq hR.le] at hs
  have hmul := mul_le_mul_of_nonneg_left hs lowerFinal_pos.le
  change _ ≤ C at hr
  have he : lowerFinal*R=C+lowerFinal := by dsimp [R]; field_simp [ne_of_gt lowerFinal_pos]
  rw [he] at hmul
  linarith [lowerFinal_pos]

end
end R367

#print axioms R367.theorem_1_1
#print axioms R367.main_crossover
#print axioms R367.theorem_1_1_asymptotic
#print axioms R367.all_subcritical_constants
#print axioms R367.Cβ_endpoint_unbounded
#print axioms R367.least_CβN_admissible
#print axioms R367.physical_CβN_eq
#print axioms R367.physicalEvolution_ae_fixed_time
#print axioms R367.actual_density_upper
#print axioms R367.actual_packet_mixed_lower
#print axioms R367.actual_regular_weighted_upper
#print axioms R367.mixedNorm_of_dual_upper
#print axioms R367.actualEvolution_ae_fixed_time
#print axioms R367.actual_eval_adjoint
#print axioms R367.eval_adjoint_square
#print axioms R367.packet_orthonormal
#print axioms R367.energy_coeff_witness
