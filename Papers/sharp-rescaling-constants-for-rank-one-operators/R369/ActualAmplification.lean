import R369.ActualDual
namespace R369.Actual
open Set Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2800000
variable {ι:Type*} [Fintype ι] {J:Type} [Fintype J]
variable {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

def ampCoord (f:E) (X:J→E):EuclideanSpace ℂ J:=
  (WithLp.equiv 2 (J→ℂ)).symm (fun j=>inner ℂ f (X j))

lemma ampCoord_norm (f:E) (X:J→E):‖ampCoord f X‖=Real.sqrt (∑ j,‖inner ℂ f (X j)‖^2):=by
  rw [EuclideanSpace.norm_eq]
  rfl

lemma ampCoord_sq (f:E) (X:J→E):‖ampCoord f X‖^2=∑ j,‖inner ℂ f (X j)‖^2:=by
  rw [ampCoord_norm,Real.sq_sqrt (sum_nonneg (fun _ _=>sq_nonneg _))]

def ampMoment (f:ι→E) (X:J→E):ι→ℝ:=fun i=>∑ j,‖inner ℂ (f i) (X j)‖^2

def ampPair (m:ι→ℂ) (ψ:ι→E) (φ:ι→F)
    (A:ι→EuclideanSpace ℂ J→L[ℂ] EuclideanSpace ℂ J) (X:J→E) (Y:J→F):ℂ:=
  ∑ i,m i*inner ℂ (ampCoord (φ i) Y) (A i (ampCoord (ψ i) X))

/-- The norm of an actual finite matrix-level amplification is tested on
arbitrary finite Hilbert tuples, with their genuine sum-of-squares norm,
and all component Euclidean operator contractions. -/
def ampValues (m:ι→ℂ) (ψ:ι→E) (φ:ι→F):Set ℝ:=
  {r|∃ (J:Type) (_:Fintype J) (A:ι→EuclideanSpace ℂ J→L[ℂ] EuclideanSpace ℂ J)
    (X:J→E) (Y:J→F), (∀ i,‖A i‖≤1) ∧ (∑ j,‖X j‖^2)≤1 ∧
     (∑ j,‖Y j‖^2)≤1 ∧ r=‖ampPair m ψ φ A X Y‖}

def finiteCB (m:ι→ℂ) (ψ:ι→E) (φ:ι→F):ℝ:=sSup (ampValues m ψ φ)

lemma ampValues_nonempty (m:ι→ℂ) (ψ:ι→E) (φ:ι→F):(ampValues m ψ φ).Nonempty:=by
  refine ⟨0,Unit,inferInstance,(fun _=>0),(fun _=>0),(fun _=>0),?_,?_,?_,?_⟩
  · simp
  · simp
  · simp
  · simp [ampPair]

lemma amp_pair_bound (m:ι→ℂ) (ψ:ι→E) (φ:ι→F)
    (A:ι→EuclideanSpace ℂ J→L[ℂ] EuclideanSpace ℂ J) (hA:∀ i,‖A i‖≤1)
    (X:J→E) (Y:J→F):
    ‖ampPair m ψ φ A X Y‖≤dualMass m (ampMoment φ Y) (ampMoment ψ X):=by
  unfold ampPair dualMass geoMass
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  rw [norm_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have H:(‖A i (ampCoord (ψ i) X)‖)≤‖ampCoord (ψ i) X‖:=
    ((A i).le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right (hA i) (norm_nonneg (ampCoord (ψ i) X)))
  calc
    _≤‖ampCoord (φ i) Y‖*‖A i (ampCoord (ψ i) X)‖:=norm_inner_le_norm _ _
    _≤‖ampCoord (φ i) Y‖*‖ampCoord (ψ i) X‖:=mul_le_mul_of_nonneg_left H (norm_nonneg _)
    _=Real.sqrt (ampMoment φ Y i)*Real.sqrt (ampMoment ψ X i):=by rw [ampCoord_norm,ampCoord_norm];rfl

lemma ampMoment_mem_hull (f:ι→E) (X:J→E) (hX:∑ j,‖X j‖^2≤1):
    ampMoment f X∈momentHull (𝕜:=ℂ) f:=by
  classical
  let w:=fun j:Option J=>j.elim (1-∑ j:J,‖X j‖^2) (fun j=>‖X j‖^2)
  let z:=fun j:Option J=>j.elim (0:E) (fun j=>(‖X j‖:ℂ)⁻¹ • X j)
  have hW (j:Option J):0≤w j:=by cases j with | none=>exact sub_nonneg.mpr hX | some j=>exact sq_nonneg _
  have hW1:∑ j,w j=1:=by rw [Fintype.sum_option];simp [w]
  have hz (j:Option J):‖z j‖≤1:=by
    cases j with
    | none => simp [z]
    | some j =>
      by_cases h:X j=0
      · simp [z,h]
      · simp only [z,Option.elim_some,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr h),le_refl]
  apply subset_closure
  apply mem_convexHull_of_exists_fintype w (fun j=>momentVector (𝕜:=ℂ) f (z j)) hW hW1
    (s:=momentVector (𝕜:=ℂ) f '' closedBall 0 1) (fun j=>⟨z j,by rw [mem_closedBall,dist_zero_right];exact hz j,rfl⟩)
  funext i
  simp only [sum_apply,Pi.smul_apply,smul_eq_mul,Fintype.sum_option,w,z,Option.elim_none,Option.elim_some,momentVector,inner_zero_right,norm_zero,zero_pow (by norm_num:2≠0),mul_zero,zero_add,ampMoment]
  apply sum_congr rfl;intro j _
  by_cases h:X j=0
  · simp [h]
  · rw [inner_smul_right,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),mul_pow]
    field_simp [norm_ne_zero_iff.mpr h]

lemma ampValues_bound (m:ι→ℂ) (ψ:ι→E) (φ:ι→F):
    ∀ r∈ampValues m ψ φ,r≤rescalingCost m ψ φ:=by
  intro r hr
  obtain ⟨J,hJ,A,X,Y,hA,hX,hY,rfl⟩:=hr
  exact (amp_pair_bound m ψ φ A hA X Y).trans
    (dual_le_cost m ψ φ (ampMoment_mem_hull φ Y hY) (ampMoment_mem_hull ψ X hX))

lemma ampValues_bddAbove (m:ι→ℂ) (ψ:ι→E) (φ:ι→F):BddAbove (ampValues m ψ φ):=
  ⟨rescalingCost m ψ φ,ampValues_bound m ψ φ⟩

lemma finiteCB_upper (m:ι→ℂ) (ψ:ι→E) (φ:ι→F):finiteCB m ψ φ≤rescalingCost m ψ φ:=
  csSup_le (ampValues_nonempty m ψ φ) (ampValues_bound m ψ φ)

/-- Exact rank-one contraction aligning both actual coordinate vectors. -/
lemma align_contraction (m:ℂ) (ξ η:EuclideanSpace ℂ J):
    ∃ A:EuclideanSpace ℂ J→L[ℂ] EuclideanSpace ℂ J,
      ‖A‖≤1 ∧ m*inner ℂ η (A ξ)=(‖m‖*‖ξ‖*‖η‖:ℝ):=by
  by_cases hm:m=0
  · exact ⟨0,by simp,by simp [hm]⟩
  by_cases hξ:ξ=0
  · exact ⟨0,by simp,by simp [hξ]⟩
  by_cases hη:η=0
  · exact ⟨0,by simp,by simp [hη]⟩
  let ξ':=(‖ξ‖:ℂ)⁻¹ • ξ
  let η':=(‖η‖:ℂ)⁻¹ • η
  let z:=star m/(‖m‖:ℂ)
  let A:=rankOne z ξ' η'
  have hξ':‖ξ'‖=1:=by unfold ξ';rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ)]
  have hη':‖η'‖=1:=by unfold η';rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hη)]
  have hz:‖z‖=1:=by unfold z;rw [norm_div,norm_star,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr hm)]
  refine ⟨A,?_,?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro x
    unfold A
    rw [rankOne_apply,norm_smul,norm_mul,hz,hη',one_mul,mul_one,one_mul]
    exact (norm_inner_le_norm _ _).trans_eq (by rw [hξ',one_mul])
  · have hInnerξ:inner ℂ ξ' ξ=(‖ξ‖:ℂ):=by
      unfold ξ'
      rw [inner_smul_left,map_inv₀,Complex.conj_ofReal,inner_self_eq_norm_sq_to_K]
      field_simp [show (‖ξ‖:ℂ)≠0 by exact_mod_cast norm_ne_zero_iff.mpr hξ]
      push_cast;ring
    have hInnerη:inner ℂ η η'=(‖η‖:ℂ):=by
      unfold η'
      rw [inner_smul_right,inner_self_eq_norm_sq_to_K]
      field_simp [show (‖η‖:ℂ)≠0 by exact_mod_cast norm_ne_zero_iff.mpr hη]
      push_cast;ring
    unfold A
    rw [rankOne_apply,inner_smul_right,hInnerξ,hInnerη]
    have hzm:m*z=(‖m‖:ℂ):=by
      unfold z
      rw [←mul_div_assoc]
      change (m*(starRingEnd ℂ) m)/(‖m‖:ℂ)=_
      rw [Complex.mul_conj]
      have he:Complex.normSq m=‖m‖^2:=(Complex.sq_norm m).symm
      rw [he]
      push_cast
      field_simp [show (‖m‖:ℂ)≠0 by exact_mod_cast norm_ne_zero_iff.mpr hm]
      ring
    push_cast
    calc
      _=(m*z)*(‖ξ‖:ℂ)*(‖η‖:ℂ):=by ring
      _=_:=by rw [hzm]

lemma amp_pair_attained (m:ι→ℂ) (ψ:ι→E) (φ:ι→F) (X:J→E) (Y:J→F):
    ∃ A:ι→EuclideanSpace ℂ J→L[ℂ] EuclideanSpace ℂ J,
      (∀ i,‖A i‖≤1) ∧ ‖ampPair m ψ φ A X Y‖=dualMass m (ampMoment φ Y) (ampMoment ψ X):=by
  choose A hA hEq using (fun i:ι=>align_contraction (m i) (ampCoord (ψ i) X) (ampCoord (φ i) Y))
  refine ⟨A,hA,?_⟩
  unfold ampPair
  simp_rw [hEq]
  rw [←Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sum_nonneg (fun _ _=>by positivity))]
  unfold dualMass geoMass ampMoment
  apply sum_congr rfl;intro i _
  rw [ampCoord_norm,ampCoord_norm]
  ring

end
end R369.Actual
