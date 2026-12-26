import R427.MatrixHardy

/-! Actual analytic operator evaluation moments and their dual polynomial
optimization. No abstract Hardy operator assumed. -/
namespace R427
open Set Filter Complex Finset Metric Topology
open scoped BigOperators ComplexInnerProductSpace
noncomputable section
local notation "conj" => starRingEnd ℂ
set_option maxHeartbeats 1500000

variable {W E : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def vectorMoment {l : ℕ} (z : Fin l→unitDisk) (c : Fin l→ℂ) (v : Fin l→W) (n : ℕ) : W :=
  ∑ i,(c i * conj (z i).1^n) • v i

lemma vectorMoment_inner {l : ℕ} (z : Fin l→unitDisk) (c : Fin l→ℂ) (v : Fin l→W) (n : ℕ) (a : W) :
    ⟪vectorMoment z c v n,a⟫=∑ i,conj (c i)*(z i).1^n*⟪v i,a⟫ := by
  simp only [vectorMoment,sum_inner,inner_smul_left,map_mul,map_pow,starRingEnd_self_apply]

lemma vectorMoment_energy_summable {l : ℕ} (z : Fin l→unitDisk) (c : Fin l→ℂ) (v : Fin l→W) :
    Summable (fun n=>‖vectorMoment z c v n‖^2) := by
  let a := fun i=>‖c i‖*‖v i‖
  have hgeom : ∀ i : Fin l,Summable (fun n : ℕ=>a i^2*(‖(z i).1‖^2)^n) := by
    intro i
    exact (summable_geometric_of_norm_lt_one (by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      nlinarith [((mem_unitDisk_iff _).mp (z i).prop),norm_nonneg (z i).1])).mul_left _
  have hsum : Summable (fun n : ℕ=>(l:ℝ)*∑ i,a i^2*(‖(z i).1‖^2)^n) :=
    (summable_sum (fun i (_ : i∈(univ:Finset (Fin l)))=>hgeom i)).mul_left _
  apply Summable.of_nonneg_of_le (fun n=>sq_nonneg _) _ hsum
  intro n
  have htri : ‖vectorMoment z c v n‖≤∑ i,a i*‖(z i).1‖^n := by
    unfold vectorMoment
    exact (norm_sum_le _ _).trans (by
      apply sum_le_sum; intro i _; simp [a,norm_smul,norm_mul,norm_pow,Complex.norm_conj,mul_assoc,mul_comm,mul_left_comm])
  have ha : 0≤∑ i,a i*‖(z i).1‖^n := sum_nonneg (fun i _=>mul_nonneg
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (pow_nonneg (norm_nonneg _) _))
  have hc := sum_mul_sq_le_sq_mul_sq (univ:Finset (Fin l)) (fun _=>(1:ℝ)) (fun i=>a i*‖(z i).1‖^n)
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hc
  calc
    _ ≤ (∑ i,a i*‖(z i).1‖^n)^2 := by nlinarith [norm_nonneg (vectorMoment z c v n)]
    _ ≤ _ := by
      have hp : ∀ i : Fin l,(‖(z i).1‖^n)^2=(‖(z i).1‖^2)^n := by
        intro i; rw [← pow_mul,← pow_mul,mul_comm n 2]
      simpa only [mul_pow,hp] using hc

lemma vectorMoment_eval_hasSum {l : ℕ} (z : Fin l→unitDisk) (c : Fin l→ℂ) (v : Fin l→W)
    {f : ℂ→W} (hf : DifferentiableOn ℂ f unitDisk) :
    HasSum (fun n=>⟪vectorMoment z c v n,vectorTaylorCoeff f n⟫)
      (∑ i,conj (c i)*⟪v i,f (z i).1⟫) := by
  have hi : ∀ i : Fin l,HasSum (fun n=>conj (c i)*⟪v i,(z i).1^n • vectorTaylorCoeff f n⟫)
      (conj (c i)*⟪v i,f (z i).1⟫) := fun i=>
    ((innerSL ℂ (v i)).hasSum (vector_taylor_hasSum hf (z i).prop)).mul_left _
  have hh := hasSum_sum (s:=univ) (fun i (_ : i∈(univ:Finset (Fin l)))=>hi i)
  refine hh.congr_fun ?_
  intro n
  simp only [vectorMoment_inner,inner_smul_right,mul_assoc]

lemma targetMoment_polynomial_eval {l : ℕ} (z : Fin l→unitDisk) (c : Fin l→ℂ) (v : Fin l→W)
    (τ : ℂ→(E→L[ℂ] W)) (h : ℕ→E) (m : ℕ) :
    ∑ i,conj (c i)*⟪v i,τ (z i).1 (vectorFiniteHardyPolynomial h m (z i).1)⟫=
      ∑ n∈range (m+1),⟪vectorMoment z c (fun i=>(τ (z i).1).adjoint (v i)) n,h n⟫ := by
  simp only [vectorFiniteHardyPolynomial,map_sum,inner_sum,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  rw [vectorMoment_inner]
  apply sum_congr rfl
  intro i _
  rw [ContinuousLinearMap.adjoint_inner_left,map_smul,inner_smul_right]
  ring

/-- The optimization step common to all output metrics: evaluation estimates
for all polynomials imply the dual all-sample moment-energy bound. -/
theorem vector_moment_dual_optimize {l : ℕ} (z : Fin l→unitDisk) (c : Fin l→ℂ) (v : Fin l→W)
    (τ : ℂ→(E→L[ℂ] W)) (B : ℝ) (hB : 0≤B)
    (hEval : ∀ (h : ℕ→E) (m : ℕ),
      ‖∑ i,conj (c i)*⟪v i,τ (z i).1 (vectorFiniteHardyPolynomial h m (z i).1)⟫‖^2≤B*vectorFiniteHardyEnergy h m) :
    ∑' n,‖vectorMoment z c (fun i=>(τ (z i).1).adjoint (v i)) n‖^2≤B := by
  let T := vectorMoment z c (fun i=>(τ (z i).1).adjoint (v i))
  have hfin : ∀ m,∑ n∈range (m+1),‖T n‖^2≤B := by
    intro m
    have H := hEval T m
    rw [targetMoment_polynomial_eval z c v τ T m] at H
    have hh : ∑ n∈range (m+1),⟪T n,T n⟫ =
        ((∑ n∈range (m+1),‖T n‖^2:ℝ):ℂ) := by
      rw [Complex.ofReal_sum]
      apply sum_congr rfl
      intro n _
      rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]; rfl
    change ‖∑ n∈range (m+1),⟪T n,T n⟫‖^2≤B*vectorFiniteHardyEnergy T m at H
    rw [hh,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sum_nonneg (fun _ _=>sq_nonneg _))] at H
    let V := ∑ n∈range (m+1),‖T n‖^2
    have hV : 0≤V := sum_nonneg (fun _ _=>sq_nonneg _)
    change V^2≤B*V at H
    change V≤B
    by_cases hv : V=0
    · simpa [hv] using hB
    · by_contra! hcontra
      nlinarith [mul_pos (lt_of_le_of_ne hV (Ne.symm hv)) (sub_pos.mpr hcontra)]
  have hs := vectorMoment_energy_summable z c (fun i=>(τ (z i).1).adjoint (v i))
  apply le_of_tendsto hs.hasSum.tendsto_sum_nat
  exact Eventually.of_forall (fun K=>by cases K with | zero => simpa using hB | succ m => exact hfin m)

section WeightedCS
variable {J : Type*}
lemma finite_weighted_inner_CS (S : Finset J) (s : J→ℝ) (y b : J→W)
    (hs : ∀ i,0≤s i) (hy : ∀ i,s i=0→y i=0) :
    ‖∑ i∈S,⟪b i,y i⟫‖^2 ≤
      (∑ i∈S.filter (fun i=>0<s i),‖y i‖^2/s i)*(∑ i∈S,s i*‖b i‖^2) := by
  classical
  let u := fun i=>‖y i‖/Real.sqrt (s i)
  let v := fun i=>‖b i‖*Real.sqrt (s i)
  have huv : ∀ i,u i*v i=‖y i‖*‖b i‖ := by
    intro i
    by_cases hzero : s i=0
    · simp [u,v,hzero,hy i hzero]
    · have hn : Real.sqrt (s i)≠0 := ne_of_gt (Real.sqrt_pos.mpr (lt_of_le_of_ne (hs i) (Ne.symm hzero)))
      dsimp [u,v]; field_simp [hn] <;> ring
  have htri : ‖∑ i∈S,⟪b i,y i⟫‖≤∑ i∈S,u i*v i := by
    rw [show ∑ i∈S,u i*v i=∑ i∈S,‖y i‖*‖b i‖ from sum_congr rfl (fun i _=>huv i)]
    exact (norm_sum_le _ _).trans (sum_le_sum (fun i _=>by simpa [mul_comm] using norm_inner_le_norm (𝕜:=ℂ) (b i) (y i)))
  have hpos : 0≤∑ i∈S,u i*v i := sum_nonneg (fun i _=>mul_nonneg
    (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)))
  have hU : ∑ i∈S,(u i)^2=∑ i∈S.filter (fun i=>0<s i),‖y i‖^2/s i := by
    rw [sum_filter]; apply sum_congr rfl
    intro i _
    by_cases h : 0<s i
    · rw [if_pos h]; dsimp [u]; rw [div_pow,Real.sq_sqrt h.le]
    · have hn : s i=0 := le_antisymm (not_lt.mp h) (hs i)
      rw [if_neg h]; simp [u,hn]
  have hV : ∑ i∈S,(v i)^2=∑ i∈S,s i*‖b i‖^2 := by
    apply sum_congr rfl; intro i _; dsimp [v]; rw [mul_pow,Real.sq_sqrt (hs i),mul_comm]
  exact (show ‖∑ i∈S,⟪b i,y i⟫‖^2≤(∑ i∈S,u i*v i)^2 from by nlinarith [norm_nonneg (∑ i∈S,⟪b i,y i⟫)]).trans
    (by simpa only [hU,hV] using sum_mul_sq_le_sq_mul_sq S u v)
end WeightedCS

section Common
theorem actual_common_profile_moment_inequality {τ : ℂ→(E→L[ℂ] W)}
    (hτ : DifferentiableOn ℂ τ unitDisk)
    (w : ℕ→ℝ) (hw : ∀ i,0≤w i) (hws : Summable w) (htotal : ∑' i,w i≤1)
    (hgate : ∀ z∈unitDisk,‖τ z‖≤radialProfile w ‖z‖)
    {l : ℕ} (z : Fin l→unitDisk) (c : Fin l→ℂ) (v : Fin l→W) :
    (∑' n,‖vectorMoment z c (fun i=>(τ (z i).1).adjoint (v i)) n‖^2) ≤
      289*(∑' n,cumulativeMass w n*‖vectorMoment z c v n‖^2) := by
  let s := cumulativeMass w
  let b := vectorMoment z c v
  let B := ∑' n,s n*‖b n‖^2
  have hs0 := cumulativeMass_nonneg w hw
  have hs1 : ∀ n,s n≤1 := fun n=>(hws.sum_le_tsum _ (fun i _=>hw i)).trans htotal
  have hBs : Summable (fun n=>s n*‖b n‖^2) := Summable.of_nonneg_of_le
    (fun n=>mul_nonneg (hs0 n) (sq_nonneg _))
    (fun n=>mul_le_of_le_one_left (sq_nonneg _) (hs1 n)) (vectorMoment_energy_summable z c v)
  have hB : 0≤B := tsum_nonneg (fun n=>mul_nonneg (hs0 n) (sq_nonneg _))
  apply vector_moment_dual_optimize z c v τ (289*B) (by positivity)
  intro h m
  let f := fun z=>τ z (vectorFiniteHardyPolynomial h m z)
  let y := vectorTaylorCoeff f
  have hy : ∀ n,s n=0→y n=0 := fun n hn=>
    vector_zero_mass_outputs hτ w hw hws htotal (p:=2) (by norm_num)
      (fun z hz=>by simpa using hgate z hz) h m n hn
  have hf : DifferentiableOn ℂ f unitDisk := fun z hz=>(hτ z hz).clm_apply
    ((vectorFiniteHardyPolynomial_diff h m).differentiableOn z hz)
  have hlim := (vectorMoment_eval_hasSum z c v hf).tendsto_sum_nat.norm.pow 2
  have hpoint : ∀ K : ℕ,‖∑ n∈range K,⟪b n,y n⟫‖^2≤289*B*vectorFiniteHardyEnergy h m := by
    intro K
    refine (finite_weighted_inner_CS (range K) s y b hs0 hy).trans ?_
    have H := vector_common_profile_energy hτ w hw hws htotal hgate h m K
    change (∑ i∈(range K).filter (fun i=>0<s i),‖y i‖^2/s i)≤_ at H
    have H' := mul_le_mul H (hBs.sum_le_tsum (range K) (fun n _=>mul_nonneg (hs0 _) (sq_nonneg _)))
      (sum_nonneg (s:=range K) (fun n _=>mul_nonneg (hs0 n) (sq_nonneg ‖b n‖))) (mul_nonneg (by norm_num) (sum_nonneg (fun _ _=>sq_nonneg _)))
    exact H'.trans_eq (by ring)
  exact le_of_tendsto hlim (Eventually.of_forall hpoint)
end Common

section Matrix
theorem actual_matrix_moment_inequality {d : ℕ} {τ : ℂ→(E→L[ℂ] EuclideanSpace ℂ (Fin d))}
    (hτ : DifferentiableOn ℂ τ unitDisk)
    (w : Fin d→ℕ→ℝ) (hw : ∀ i j,0≤w i j) (hws : ∀ i,Summable (w i))
    (htotal : ∀ i,∑' j,w i j≤1) {p θ : ℝ} (hp : 2≤p) (hθ : 0<θ)
    (hτnorm : ∀ z∈unitDisk,‖τ z‖≤1)
    (hrow : ∀ i z,z∈unitDisk → ‖outputRow τ i z‖≤(radialProfile (w i) ‖z‖)^(p/2))
    {l : ℕ} (z : Fin l→unitDisk) (c : Fin l→ℂ) (v : Fin l→EuclideanSpace ℂ (Fin d)) :
    (∑' n,‖vectorMoment z c (fun i=>(τ (z i).1).adjoint (v i)) n‖^2) ≤
      (θ⁻¹+289*(d:ℝ)*(3*θ)^(p-2))*(∑' n,∑ i,cumulativeMass (w i) n*‖vectorMoment z c v n i‖^2) := by
  classical
  let s := fun i=>cumulativeMass (w i)
  let b := vectorMoment z c v
  let B := ∑' n,∑ i,s i n*‖b n i‖^2
  let C := θ⁻¹+289*(d:ℝ)*(3*θ)^(p-2)
  have hs0 : ∀ i n,0≤s i n := fun i=>cumulativeMass_nonneg (w i) (hw i)
  have hs1 : ∀ i n,s i n≤1 := fun i n=>(hws i |>.sum_le_tsum _ (fun j _=>hw i j)).trans (htotal i)
  have hBs : Summable (fun n=>∑ i,s i n*‖b n i‖^2) := Summable.of_nonneg_of_le
    (fun n=>sum_nonneg (fun i _=>mul_nonneg (hs0 i n) (sq_nonneg _)))
    (fun n=>by rw [matrix_norm_sq]; exact sum_le_sum (fun i _=>mul_le_of_le_one_left (sq_nonneg _) (hs1 i n)))
    (vectorMoment_energy_summable z c v)
  have hB : 0≤B := tsum_nonneg (fun n=>sum_nonneg (fun i _=>mul_nonneg (hs0 i n) (sq_nonneg _)))
  have hC : 0≤C := by
    unfold C
    exact add_nonneg (inv_nonneg.mpr hθ.le) (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _))
  change (∑' n,‖vectorMoment z c (fun i=>(τ (z i).1).adjoint (v i)) n‖^2) ≤ C*B
  apply vector_moment_dual_optimize z c v τ (C*B) (mul_nonneg hC hB)
  intro h m
  let f := fun z=>τ z (vectorFiniteHardyPolynomial h m z)
  let y := vectorTaylorCoeff f
  have hy : ∀ i n,s i n=0→y n i=0 := fun i n hn=>
    actual_matrix_zero_outputs hτ w hw hws htotal hp hrow h m n i hn
  have hf : DifferentiableOn ℂ f unitDisk := fun z hz=>(hτ z hz).clm_apply
    ((vectorFiniteHardyPolynomial_diff h m).differentiableOn z hz)
  have hlim := (vectorMoment_eval_hasSum z c v hf).tendsto_sum_nat.norm.pow 2
  have hpoint : ∀ K : ℕ,‖∑ n∈range K,⟪b n,y n⟫‖^2≤C*B*vectorFiniteHardyEnergy h m := by
    intro K
    let S := (univ:Finset (Fin d)) ×ˢ range K
    let s' := fun q : Fin d × ℕ=>s q.1 q.2
    let b' := fun q : Fin d × ℕ=>b q.2 q.1
    let y' := fun q : Fin d × ℕ=>y q.2 q.1
    have hh := finite_weighted_inner_CS S s' y' b' (fun q=>hs0 q.1 q.2)
      (fun q=>hy q.1 q.2)
    have hL : ∑ q∈S,⟪b' q,y' q⟫ = ∑ n∈range K,⟪b n,y n⟫ := by
      rw [Finset.sum_product_right]
      simp only [PiLp.inner_apply,S,b',y']
    have hY : ∑ q∈S.filter (fun q=>0<s' q),‖y' q‖^2/s' q =
        ∑ i,weightedPrefixEnergy (s i) (fun j=>‖y j i‖^2) K := by
      rw [sum_filter,Finset.sum_product]
      simp only [weightedPrefixEnergy]
      apply sum_congr rfl
      intro i _
      rw [sum_filter]
    have hM : ∑ q∈S,s' q*‖b' q‖^2 = ∑ n∈range K,∑ i,s i n*‖b n i‖^2 := by
      rw [Finset.sum_product_right]
    rw [hL,hY,hM] at hh
    refine hh.trans ?_
    have H := actual_matrix_weighted_energy hτ w hw hws htotal hp hθ hτnorm hrow h m K
    change ∑ i,weightedPrefixEnergy (s i) (fun j=>‖y j i‖^2) K ≤ C*vectorFiniteHardyEnergy h m at H
    have H' := mul_le_mul H (hBs.sum_le_tsum (range K) (fun n _=>sum_nonneg (fun i _=>mul_nonneg (hs0 i n) (sq_nonneg _))))
      (sum_nonneg (s:=range K) (fun n _=>sum_nonneg (fun i _=>mul_nonneg (hs0 i n) (sq_nonneg ‖b n i‖))))
      (mul_nonneg hC (sum_nonneg (fun _ _=>sq_nonneg _)))
    exact H'.trans_eq (by ring)
  exact le_of_tendsto hlim (Eventually.of_forall hpoint)
end Matrix

end
end R427
