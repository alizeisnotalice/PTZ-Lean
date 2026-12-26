import R427.OperatorMoment

/-! Positive operator kernel from actual moments and true Gram factorization. -/
namespace R427
open Set Filter Complex Finset Metric Topology
open scoped BigOperators ComplexInnerProductSpace
noncomputable section
local notation "conj" => starRingEnd ℂ
set_option maxHeartbeats 1500000

variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

def operatorMomentKernel (τ : ℂ→(E→L[ℂ] W)) (D : ℕ→(W→L[ℂ] W)) (C : ℝ)
    (i j : unitDisk×W) : ℂ :=
  ∑' n,((C:ℂ)*⟪D n i.2,D n j.2⟫-
    ⟪(τ i.1.1).adjoint i.2,(τ j.1.1).adjoint j.2⟫)*diskCross i.1 j.1^n

lemma operatorMomentKernel_summable (τ : ℂ→(E→L[ℂ] W)) (D : ℕ→(W→L[ℂ] W)) (C : ℝ)
    (hD : ∀ n,‖D n‖≤1) (i j : unitDisk×W) :
    Summable (fun n=>((C:ℂ)*⟪D n i.2,D n j.2⟫-
      ⟪(τ i.1.1).adjoint i.2,(τ j.1.1).adjoint j.2⟫)*diskCross i.1 j.1^n) := by
  let A := |C| *‖i.2‖*‖j.2‖+‖⟪(τ i.1.1).adjoint i.2,(τ j.1.1).adjoint j.2⟫‖
  let x := diskCross i.1 j.1
  have hx := diskCross_norm_lt i.1 j.1
  apply Summable.of_norm_bounded (fun n=>A*‖x‖^n)
    ((summable_geometric_of_norm_lt_one (show ‖‖x‖‖<1 by rwa [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)])).mul_left _)
  intro n
  rw [norm_mul,norm_pow]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (norm_nonneg _) _)
  refine (norm_sub_le _ _).trans ?_
  unfold A
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,show |C| *‖i.2‖*‖j.2‖=|C| *(‖i.2‖*‖j.2‖) by ring]
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ (abs_nonneg C)) _
  exact (norm_inner_le_norm (𝕜:=ℂ) _ _).trans (mul_le_mul
    (by simpa only [one_mul] using (D n).le_of_opNorm_le (hD n) i.2)
    (by simpa only [one_mul] using (D n).le_of_opNorm_le (hD n) j.2) (norm_nonneg _) (norm_nonneg _))

lemma operatorMomentKernel_hermitian (τ : ℂ→(E→L[ℂ] W)) (D : ℕ→(W→L[ℂ] W)) (C : ℝ)
    (i j : unitDisk×W) :
    conj (operatorMomentKernel τ D C j i)=operatorMomentKernel τ D C i j := by
  unfold operatorMomentKernel
  rw [Complex.conj_tsum]
  apply tsum_congr
  intro n
  simp [diskCross,map_mul,map_sub,map_pow,inner_conj_symm,mul_comm]

lemma moment_cross_expansion {l : ℕ} (z : Fin l→unitDisk) (c : Fin l→ℂ) (v : Fin l→W) (n : ℕ) :
    (∑ i,∑ j,conj (c i)*⟪v i,v j⟫*diskCross (z i) (z j)^n*c j) =
      ((‖vectorMoment z c v n‖^2:ℝ):ℂ) := by
  have hn : ⟪vectorMoment z c v n,vectorMoment z c v n⟫ = ((‖vectorMoment z c v n‖^2:ℝ):ℂ) := by
    rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]; rfl
  rw [← hn]
  unfold vectorMoment
  simp only [sum_inner,inner_sum,inner_smul_left,inner_smul_right,map_mul,map_pow,starRingEnd_self_apply]
  rw [sum_comm]
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [diskCross,mul_pow]
  ring

lemma scaled_vectorMoment {l : ℕ} (D : W→L[ℂ] W) (z : Fin l→unitDisk) (c : Fin l→ℂ)
    (v : Fin l→W) (n : ℕ) :
    D (vectorMoment z c v n)=vectorMoment z c (fun i=>D (v i)) n := by
  simp [vectorMoment,map_sum,map_smul]

lemma operatorMomentKernel_term_energy (τ : ℂ→(E→L[ℂ] W)) (D : ℕ→(W→L[ℂ] W)) (C : ℝ)
    {l : ℕ} (z : Fin l→unitDisk) (c : Fin l→ℂ) (v : Fin l→W) (n : ℕ) :
    (∑ i,∑ j,conj (c i)*(((C:ℂ)*⟪D n (v i),D n (v j)⟫-
      ⟪(τ (z i).1).adjoint (v i),(τ (z j).1).adjoint (v j)⟫)*diskCross (z i) (z j)^n)*c j) =
    ((C*‖D n (vectorMoment z c v n)‖^2-
          ‖vectorMoment z c (fun i=>(τ (z i).1).adjoint (v i)) n‖^2:ℝ):ℂ) := by
  rw [Complex.ofReal_sub,Complex.ofReal_mul,scaled_vectorMoment,
    ← moment_cross_expansion z c (fun i=>D n (v i)) n,
    ← moment_cross_expansion z c (fun i=>(τ (z i).1).adjoint (v i)) n]
  simp_rw [mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

lemma operatorMomentKernel_finite_positive (τ : ℂ→(E→L[ℂ] W)) (D : ℕ→(W→L[ℂ] W)) (C : ℝ)
    (hD : ∀ n,‖D n‖≤1) {l : ℕ} (z : Fin l→unitDisk) (c : Fin l→ℂ) (v : Fin l→W)
    (hPos : (∑' n,‖vectorMoment z c (fun i=>(τ (z i).1).adjoint (v i)) n‖^2) ≤
      C*(∑' n,‖D n (vectorMoment z c v n)‖^2)) :
    0≤(∑ i,∑ j,conj (c i)*operatorMomentKernel τ D C (z i,v i) (z j,v j)*c j).re := by
  let a := fun n=>‖D n (vectorMoment z c v n)‖^2
  let b := fun n=>‖vectorMoment z c (fun i=>(τ (z i).1).adjoint (v i)) n‖^2
  have ha : Summable a := Summable.of_nonneg_of_le (fun n=>sq_nonneg _) (fun n=>by
    have h := (D n).le_of_opNorm_le (hD n) (vectorMoment z c v n)
    simp only [one_mul] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2) (vectorMoment_energy_summable z c v)
  have hb : Summable b := vectorMoment_energy_summable z c _
  let q := fun i j : Fin l=>fun n=>conj (c i)*(((C:ℂ)*⟪D n (v i),D n (v j)⟫-
      ⟪(τ (z i).1).adjoint (v i),(τ (z j).1).adjoint (v j)⟫)*diskCross (z i) (z j)^n)*c j
  have hq : ∀ i j,Summable (q i j) := fun i j=>
    ((operatorMomentKernel_summable τ D C hD (z i,v i) (z j,v j)).mul_left (conj (c i))).mul_right (c j)
  have he : ∑ i,∑ j,conj (c i)*operatorMomentKernel τ D C (z i,v i) (z j,v j)*c j =
      ∑' n,∑ i,∑ j,q i j n := by
    rw [Summable.tsum_finsetSum (fun i _=>summable_sum (fun j _=>hq i j))]
    apply sum_congr rfl
    intro i _
    rw [Summable.tsum_finsetSum (fun j _=>hq i j)]
    apply sum_congr rfl
    intro j _
    simp [q,operatorMomentKernel,tsum_mul_left,tsum_mul_right]
  rw [he,show (fun n=>∑ i,∑ j,q i j n)=(fun n=>((C*a n-b n:ℝ):ℂ)) from
    funext (operatorMomentKernel_term_energy τ D C z c v),← Complex.ofReal_tsum,Complex.ofReal_re,
    Summable.tsum_sub (ha.mul_left C) hb,tsum_mul_left]
  exact sub_nonneg.mpr hPos

theorem operatorMomentKernel_gram_positive (τ : ℂ→(E→L[ℂ] W)) (D : ℕ→(W→L[ℂ] W)) (C : ℝ)
    (hD : ∀ n,‖D n‖≤1)
    (hPos : ∀ l (z : Fin l→unitDisk) (c : Fin l→ℂ) (v : Fin l→W),
      (∑' n,‖vectorMoment z c (fun i=>(τ (z i).1).adjoint (v i)) n‖^2) ≤
        C*(∑' n,‖D n (vectorMoment z c v n)‖^2))
    (u : (unitDisk×W)→₀ ℂ) :
    0≤(gramForm (operatorMomentKernel τ D C) u u).re := by
  classical
  let e := u.support.equivFin
  let k : Fin u.support.card→(unitDisk×W) := fun i=>(e.symm i).1
  let c : Fin u.support.card→ℂ := fun i=>u (k i)
  let z := fun i=>(k i).1
  let v := fun i=>(k i).2
  let K := operatorMomentKernel τ D C
  have H := operatorMomentKernel_finite_positive τ D C hD z c v (hPos _ z c v)
  have he : gramForm K u u = ∑ i : Fin u.support.card,∑ j : Fin u.support.card,
      conj (c i)*K (k i) (k j)*c j := by
    unfold gramForm Finsupp.sum
    rw [← Finset.sum_coe_sort]
    apply Fintype.sum_equiv e
    intro i
    have hi : k (e i)=i.1 := by simp [k]
    simp only [c,hi]
    rw [← Finset.sum_coe_sort]
    apply Fintype.sum_equiv e
    intro j
    have hj : k (e j)=j.1 := by simp [k]
    simp [c,hj]
  change 0≤(gramForm K u u).re
  rw [he]
  exact H

/-- Actual profile multiplier factorization from the mass-weighted profile
identity and the already-proved moment inequality. This last common receiver
does not assume existence of any analytic factor. -/
theorem operator_profile_factorization (F : ℂ→(E→L[ℂ] W)) {U : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    (τ : ℂ→(U→L[ℂ] W)) (D : ℕ→(W→L[ℂ] W)) (C : ℝ)
    (hC : 0≤C) (hD : ∀ n,‖D n‖≤1)
    (hPos : ∀ l (z : Fin l→unitDisk) (c : Fin l→ℂ) (v : Fin l→W),
      (∑' n,‖vectorMoment z c (fun i=>(τ (z i).1).adjoint (v i)) n‖^2) ≤
        C*(∑' n,‖D n (vectorMoment z c v n)‖^2))
    (hProfile : ∀ i j : unitDisk×W,
      (1-diskCross i.1 j.1)*(∑' n,⟪D n i.2,D n j.2⟫*diskCross i.1 j.1^n)=
        ⟪(F i.1.1).adjoint i.2,(F j.1.1).adjoint j.2⟫) :
    ∃ G : ℂ→(U→L[ℂ] E),DifferentiableOn ℂ G unitDisk ∧
      (∀ z∈unitDisk,‖G z‖≤Real.sqrt C) ∧ ∀ z∈unitDisk,(F z).comp (G z)=τ z := by
  let K := operatorMomentKernel τ D C
  let k : ℂ := (Real.sqrt C:ℂ)
  let F' := fun z=>k • F z
  have hK : ∀ i j : unitDisk×W,
      (1-diskCross i.1 j.1)*K i j =
        (C:ℂ)*⟪(F i.1.1).adjoint i.2,(F j.1.1).adjoint j.2⟫-
          ⟪(τ i.1.1).adjoint i.2,(τ j.1.1).adjoint j.2⟫ := by
    intro i j
    let x := diskCross i.1 j.1
    let a := fun n=>⟪D n i.2,D n j.2⟫*x^n
    let q := ⟪(τ i.1.1).adjoint i.2,(τ j.1.1).adjoint j.2⟫
    have hx := diskCross_norm_lt i.1 j.1
    have hne : 1-x≠0 := by
      apply sub_ne_zero.mpr
      intro he
      have H : ‖x‖<1 := hx
      rw [← he,norm_one] at H; exact lt_irrefl _ H
    have hs : Summable a := by
      apply Summable.of_norm_bounded (fun n=>‖i.2‖*‖j.2‖*‖x‖^n)
        ((summable_geometric_of_norm_lt_one (show ‖‖x‖‖<1 by rwa [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)])).mul_left _)
      intro n
      dsimp [a]
      rw [norm_mul,norm_pow]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (norm_nonneg _) _)
      exact (norm_inner_le_norm (𝕜:=ℂ) _ _).trans (mul_le_mul
        (by simpa only [one_mul] using (D n).le_of_opNorm_le (hD n) i.2)
        (by simpa only [one_mul] using (D n).le_of_opNorm_le (hD n) j.2) (norm_nonneg _) (norm_nonneg _))
    have he : K i j=(C:ℂ)*(∑' n,a n)-q*(1-x)⁻¹ := by
      unfold K operatorMomentKernel
      change (∑' n,((C:ℂ)*⟪D n i.2,D n j.2⟫-q)*x^n)=_
      simp_rw [sub_mul,mul_assoc]
      change (∑' n,((C:ℂ)*a n-q*x^n))=_
      rw [Summable.tsum_sub (hs.mul_left _) ((summable_geometric_of_norm_lt_one hx).mul_left q),
        tsum_mul_left,tsum_mul_left,tsum_geometric_of_norm_lt_one hx]
    rw [he,mul_sub,← mul_assoc,mul_comm (1-x) (C:ℂ),mul_assoc]
    change (C:ℂ)*((1-x)*∑' n,a n)-(1-x)*(q*(1-x)⁻¹)=_
    rw [hProfile i j]
    field_simp; rfl
  have hId : ∀ i j : unitDisk×W,
      ⟪(F' i.1.1).adjoint i.2,(F' j.1.1).adjoint j.2⟫+diskCross i.1 j.1*K i j =
        ⟪(τ i.1.1).adjoint i.2,(τ j.1.1).adjoint j.2⟫+K i j := by
    intro i j
    have he : (conj k)*k=(C:ℂ) := by
      unfold k; rw [Complex.conj_ofReal,← Complex.ofReal_mul,← sq,Real.sq_sqrt hC]
    simp only [F',LinearIsometryEquiv.map_smulₛₗ,ContinuousLinearMap.smul_apply,inner_smul_left,
      inner_smul_right,starRingEnd_self_apply]
    rw [← mul_assoc,he]
    linear_combination -(hK i j)
  obtain ⟨g,hg,hgn,hEq⟩ := operator_leech_of_positive_kernel F' τ K
    (operatorMomentKernel_hermitian τ D C) (operatorMomentKernel_gram_positive τ D C hD hPos) hId
  refine ⟨fun z=>k • g z,hg.const_smul _,?_,?_⟩
  · intro z hz
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (hgn z hz)
  · intro z hz
    ext u
    have H := DFunLike.congr_fun (hEq z hz) u
    change (F' z) (g z u)=τ z u at H
    change F z ((k • g z) u)=τ z u
    simpa [F',ContinuousLinearMap.smul_apply,map_smul] using H

end
end R427

