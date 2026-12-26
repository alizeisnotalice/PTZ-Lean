import R339.CSWZArrayEntropyClose
namespace R339.CSWZ
open MeasureTheory ProbabilityTheory Finset Set
open scoped Classical BigOperators ENNReal NNReal RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

lemma gaussian_real_tail (v:ℝ≥0){T:ℝ}(hT:0<T):
    (gaussianReal 0 v).real {x:ℝ | T≤|x|}≤(v:ℝ)/T^2:=by
  let μ:=gaussianReal 0 v
  let S: Set ℝ:= {x | T≤|x|}
  have hS:MeasurableSet S:=by exact measurableSet_le measurable_const measurable_abs
  have hI:Integrable (fun x:ℝ=>x^2) μ:=by
    have H:MemLp (fun x:ℝ=>x) 2 μ:=memLp_id_gaussianReal 2
    simpa [Real.norm_eq_abs,sq_abs] using H.integrable_norm_pow' (p:=2)
  have h1:μ.real S*T^2≤∫x in S,x^2 ∂μ:=by
    have he:(∫x:ℝ in S,T^2 ∂μ)=μ.real S*T^2:=by rw [setIntegral_const,smul_eq_mul]
    rw [←he]
    exact setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hI.restrict hS
      (fun x hx=>by simpa [sq_abs] using pow_le_pow_left₀ hT.le hx 2)
  have h2:(∫x in S,x^2 ∂μ)≤v:=(setIntegral_le_integral hI (Filter.Eventually.of_forall fun _=>sq_nonneg _)).trans_eq (gaussian_real_center_second v)
  exact (le_div_iff₀ (by positivity)).mpr (h1.trans h2)

variable {E I:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [CompleteSpace E]

/-- Actual bounded-box Gaussian mass, with common coordinate
variance envelope. No zero-variance exceptions. -/
theorem gaussian_gridBox_mass_lower {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(v:Fin d→ℝ)(hv:∀i,0≤v i)
    (V T a h:ℝ)(hT:0<T)(N:ℕ)(ha:a≤ -T)(hb:T<a+N*h)(hV:∀i,v i≤V):
    1-(d:ℝ)*V/T^2≤(gaussianProduct b v).real (rectGridBox b a h N):=by
  let μ:=gaussianProduct b v
  let B:=rectGridBox b a h N
  have hM:MeasurableSet B:=by
    have he:B=⋂i,(basisCoord b i)⁻¹' Ico a (a+N*h):=by ext x;simp [B,rectGridBox]
    rw [he]
    exact MeasurableSet.iInter fun i=>measurableSet_Ico.preimage (basisCoord b i).continuous.measurable
  have hSub:Bᶜ⊆⋃i:Fin d,(basisCoord b i)⁻¹' {z:ℝ|T≤|z|}:=by
    intro x hx
    have H:∃i:Fin d,basisCoord b i x∉Ico a (a+N*h):=by by_contra! H;exact hx H
    obtain ⟨i,hi⟩:=H
    refine Set.mem_iUnion.mpr ⟨i,?_⟩
    change T≤|basisCoord b i x|
    by_contra! H
    rw [abs_lt] at H
    exact hi ⟨by linarith [H.1],by linarith [H.2]⟩
  have hTail:μ.real Bᶜ≤(d:ℝ)*V/T^2:=by
    calc
      _≤μ.real (⋃i:Fin d,(basisCoord b i)⁻¹' {z:ℝ|T≤|z|}):=measureReal_mono hSub
      _≤∑i:Fin d,μ.real ((basisCoord b i)⁻¹' {z:ℝ|T≤|z|}):=measureReal_iUnion_fintype_le _
      _≤∑_i:Fin d,V/T^2:=by
        apply Finset.sum_le_sum
        intro i _
        unfold μ Measure.real
        rw [gaussianProduct_coord_set b v i _ (measurableSet_le measurable_const measurable_abs)]
        exact (gaussian_real_tail (v i).toNNReal hT).trans (div_le_div_of_nonneg_right (by simpa [Real.coe_toNNReal _ (hv i)] using hV i) (by positivity))
      _=_:=by simp;ring
  have he:=measureReal_add_measureReal_compl (μ:=μ) hM
  simp only [measureReal_univ_eq_one] at he
  linarith

variable [FiniteDimensional ℝ E]

lemma FiniteArrayItem.variance_inner_bound (A:FiniteArrayItem I E)(x:E)(hx:‖x‖≤1):
    A.var (innerSL ℝ x)≤A.radius^2:=by
  unfold FiniteArrayItem.var
  calc
    _≤∑i∈A.support,A.weights i*A.radius^2:=by
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (A.weights_nonneg i hi)
      have H:|inner ℝ x (A.centered i)|≤A.radius:=(abs_real_inner_le_norm _ _).trans
        ((mul_le_mul hx (A.centered_bound i hi) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _))
      rw [innerSL_apply]
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) H 2
    _=_:=by rw [←Finset.sum_mul,A.mass_one,one_mul]

lemma covEigen_radius_bound {d:ℕ}(hd:Module.finrank ℝ E=d)(l:List (FiniteArrayItem I E))(i:Fin d):
    covEigen hd l i≤(l.map fun A=>A.radius^2).sum:=by
  have he:arrayCovOp l (covBasis hd l i)=covEigen hd l i • covBasis hd l i:=(arrayCovOp_symm l).apply_eigenvectorBasis hd i
  have hQ:=arrayCovOp_quadratic l (covBasis hd l i)
  rw [he,real_inner_smul_right,real_inner_self_eq_norm_sq,(covBasis hd l).orthonormal.1 i,one_pow,mul_one] at hQ
  rw [hQ]
  have hB:∀(l':List (FiniteArrayItem I E))(x:E),‖x‖≤1→(l'.map fun A=>A.var (innerSL ℝ x)).sum≤(l'.map fun A=>A.radius^2).sum:=by
    intro l' x hx
    induction l' with
    |nil=>simp
    |cons A l' ih=>simp only [List.map_cons,List.sum_cons];exact add_le_add (A.variance_inner_bound x hx) ih
  exact hB l _ (by rw [(covBasis hd l).orthonormal.1 i])

end
end R339.CSWZ
