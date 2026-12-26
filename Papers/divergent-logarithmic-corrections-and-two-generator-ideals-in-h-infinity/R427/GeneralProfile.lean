import R427.HardyMultiplier
namespace R427
open Set Filter Complex Finset Metric Topology
open scoped BigOperators ComplexInnerProductSpace ENNReal
noncomputable section
open Classical
set_option maxHeartbeats 3000000
local notation "conj" => starRingEnd ℂ
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {J : Type*}

lemma gramForm_add_kernel (K L : J→J→ℂ) (u v : J→₀ℂ) :
    gramForm (fun i j=>K i j+L i j) u v=gramForm K u v+gramForm L u v := by
  unfold gramForm
  simp_rw [mul_add,add_mul,Finsupp.sum_add]
lemma gramForm_mul_kernel (a : ℂ) (K : J→J→ℂ) (u v : J→₀ℂ) :
    gramForm (fun i j=>a*K i j) u v=a*gramForm K u v := by
  unfold gramForm
  rw [Finsupp.mul_sum]
  apply Finsupp.sum_congr
  intro i hi
  rw [Finsupp.mul_sum]
  apply Finsupp.sum_congr
  intro j hj
  ring
lemma gramForm_sub_kernel (K L : J→J→ℂ) (u v : J→₀ℂ) :
    gramForm (fun i j=>K i j-L i j) u v=gramForm K u v-gramForm L u v := by
  unfold gramForm
  simp_rw [mul_sub,sub_mul,Finsupp.sum_sub]
lemma gramForm_linear_images {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    (T : A→L[ℂ] B) (x : J→A) (u : J→₀ℂ) :
    (gramForm (fun i j=>inner ℂ (T (x i)) (T (x j))) u u).re=‖T (Finsupp.linearCombination ℂ x u)‖^2 := by
  rw [← inner_combination_eq,inner_self_eq_norm_sq_to_K]
  have he : Finsupp.linearCombination ℂ (fun i=>T (x i)) u=T (Finsupp.linearCombination ℂ x u) := by
    simp [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul]
  rw [he]
  simp [pow_two,Complex.mul_re]

def actualToeplitzKernel (F : ℂ→(E→L[ℂ] ℂ)) (i j : unitDisk) : ℂ :=
  inner ℂ ((F i.1).adjoint (1:ℂ)) ((F j.1).adjoint (1:ℂ))*(1-diskCross i j)⁻¹

def referenceToeplitzKernel (s : ℕ→ℝ) (i j : unitDisk) : ℂ := ∑' n,(s n:ℂ)*diskCross i j^n

lemma actualToeplitz_herm (F : ℂ→(E→L[ℂ] ℂ)) (i j : unitDisk) :
    conj (actualToeplitzKernel F j i)=actualToeplitzKernel F i j := by
  unfold actualToeplitzKernel
  rw [map_mul,inner_conj_symm,map_inv₀,map_sub]
  simp [diskCross,mul_comm]
lemma referenceToeplitz_herm (s : ℕ→ℝ) (i j : unitDisk) :
    conj (referenceToeplitzKernel s j i)=referenceToeplitzKernel s i j := by
  unfold referenceToeplitzKernel
  rw [Complex.conj_tsum]
  apply tsum_congr
  intro n
  simp [diskCross,map_mul,map_pow,mul_comm]
lemma actualToeplitz_gram {F : ℂ→(E→L[ℂ] ℂ)} {M : L2Seq E→L[ℂ] L2Seq ℂ}
    (hM : IsHardyRowMultiplier F M) (u : unitDisk→₀ℂ) :
    (gramForm (actualToeplitzKernel F) u u).re=
      ‖M.adjoint (Finsupp.linearCombination ℂ (fun i=>hardyKernel i (1:ℂ)) u)‖^2 := by
  have hK : actualToeplitzKernel F=fun i j=>inner ℂ (M.adjoint (hardyKernel i (1:ℂ))) (M.adjoint (hardyKernel j (1:ℂ))) := by
    funext i j
    rw [hardyRow_adjoint_kernel hM,hardyRow_adjoint_kernel hM,hardyKernel_pair]
    rfl
  rw [hK]
  exact gramForm_linear_images _ _ _
lemma referenceToeplitz_gram (s : ℕ→ℝ) (hs0 : ∀ n,0≤s n) (hs1 : ∀ n,s n≤1) (u : unitDisk→₀ℂ) :
    (gramForm (referenceToeplitzKernel s) u u).re=
      ‖hardyDiagRoot s hs0 hs1 (Finsupp.linearCombination ℂ (fun i=>hardyKernel i (1:ℂ)) u)‖^2 := by
  have hK : referenceToeplitzKernel s=fun i j=>inner ℂ (hardyDiagRoot s hs0 hs1 (hardyKernel i (1:ℂ)))
      (hardyDiagRoot s hs0 hs1 (hardyKernel j (1:ℂ))) := by
    funext i j
    exact (hardyDiagRoot_kernel_pair s hs0 hs1 i j).symm
  rw [hK]
  exact gramForm_linear_images _ _ _

/-- The common-profile Toeplitz-order extension, exactly for the actual
Hardy multiplier. The assumption is the manuscript's conditional
M_F M_F* ≥ c D_s (not an additional hypothesis in an unconditional theorem).
The underlying Hilbert spaces are genuine H² Taylor spaces. -/
theorem paper_general_toeplitz_profile {F : ℂ→(E→L[ℂ] ℂ)} {τ : ℂ→ℂ}
    (hτ : DifferentiableOn ℂ τ unitDisk)
    (M : L2Seq E→L[ℂ] L2Seq ℂ) (hM : IsHardyRowMultiplier F M)
    (w : ℕ→ℝ) (hw : ∀ n,0≤w n) (hws : Summable w) (htotal : ∑' n,w n≤1)
    {c K : ℝ} (hc : 0<c) (hK : 0<K)
    (horder : ∀ u : L2Seq ℂ,c*(∑' n,cumulativeMass w n*‖u n‖^2)≤‖M.adjoint u‖^2)
    (hFprofile : ∀ z∈unitDisk,‖F z‖^2≤K*radialProfile w ‖z‖)
    (hgate : ∀ z∈unitDisk,‖τ z‖≤‖F z‖^2) :
    ∃ G : ℂ→E,DifferentiableOn ℂ G unitDisk ∧
      (∀ z∈unitDisk,‖G z‖≤17*K/Real.sqrt c) ∧ ∀ z∈unitDisk,F z (G z)=τ z := by
  let s := cumulativeMass w
  have hs0 := cumulativeMass_nonneg w hw
  have hs1 : ∀ n,s n≤1 := fun n=>(hws.sum_le_tsum _ (fun i _=>hw i)).trans htotal
  let τ0 := fun z=>(K:ℂ)⁻¹*τ z
  have hτ0 : DifferentiableOn ℂ τ0 unitDisk := (differentiableOn_const _).mul hτ
  have hgate0 : ∀ z∈unitDisk,‖τ0 z‖≤radialProfile w ‖z‖ := by
    intro z hz
    rw [show ‖τ0 z‖=‖τ z‖/K by simp [τ0,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hK]; ring]
    exact (div_le_iff₀ hK).2 (by rw [mul_comm]; exact (hgate z hz).trans (hFprofile z hz))
  let D := referenceToeplitzKernel s
  let A := actualToeplitzKernel F
  let L := fun i j=> (c:ℂ)⁻¹*A i j-D i j
  let P := fun i j=>scalarLeechKernel τ0 s i j+289*L i j
  have hLpos (u : unitDisk→₀ℂ) : 0≤(gramForm L u u).re := by
    unfold L A D
    rw [gramForm_sub_kernel,gramForm_mul_kernel,Complex.sub_re,← Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,actualToeplitz_gram hM,referenceToeplitz_gram s hs0 hs1,hardyDiagRoot_energy]
    exact sub_nonneg.mpr (by
      rw [← div_eq_inv_mul]
      exact (le_div_iff₀ hc).2 (by rw [mul_comm]; exact horder _))
  have hPpos (u : unitDisk→₀ℂ) : 0≤(gramForm P u u).re := by
    unfold P
    rw [gramForm_add_kernel,gramForm_mul_kernel,Complex.add_re,Complex.mul_re]
    norm_num
    exact add_nonneg (actual_scalar_Leech_gram_positive hτ0 w hw hws htotal hgate0 u)
      (mul_nonneg (by norm_num) (hLpos u))
  have hPh : ∀ i j,conj (P j i)=P i j := by
    intro i j
    unfold P L D A
    rw [map_add,map_mul,scalarLeech_hermitian,map_sub,map_mul,map_inv₀,Complex.conj_ofReal,actualToeplitz_herm,referenceToeplitz_herm]
    rw [show conj (289:ℂ)=289 from map_natCast (starRingEnd ℂ) 289]
  let a := fun z=>((17/Real.sqrt c:ℝ):ℂ) • (F z).adjoint 1
  have hsc : ((17/Real.sqrt c:ℝ):ℂ)*((17/Real.sqrt c:ℝ):ℂ)=289*(c:ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul,← sq,div_pow,Real.sq_sqrt hc.le,Complex.ofReal_div]
    norm_num
    ring
  have hPval (i j : unitDisk) : P i j=
      (289*(c:ℂ)⁻¹*inner ℂ ((F i.1).adjoint (1:ℂ)) ((F j.1).adjoint (1:ℂ))-τ0 i.1*conj (τ0 j.1))*(1-diskCross i j)⁻¹ := by
    unfold P L A D
    rw [scalarLeech_kernel_value τ0 s hs0 hs1,actualToeplitzKernel,referenceToeplitzKernel]
    ring
  have hId : ∀ i j : unitDisk,inner ℂ (a i.1) (a j.1)+diskCross i j*P i j=
      τ0 i.1*conj (τ0 j.1)+P i j := by
    intro i j
    have hx : 1-diskCross i j≠0 := sub_ne_zero.mpr (by intro h; have H := diskCross_norm_lt i j; rw [← h,norm_one] at H; linarith)
    have hsc' : inner ℂ (a i.1) (a j.1)=289*(c:ℂ)⁻¹*inner ℂ ((F i.1).adjoint (1:ℂ)) ((F j.1).adjoint (1:ℂ)) := by
      simp only [a,inner_smul_left,inner_smul_right,Complex.conj_ofReal]
      rw [← mul_assoc,hsc]
    rw [hsc',hPval]
    field_simp
    ring
  obtain ⟨g,hg,hgn,hEq⟩ := leech_of_positive_kernel a τ0 P hPh hPpos hId
  refine ⟨fun z=>((K*(17/Real.sqrt c):ℝ):ℂ) • g z,hg.const_smul _,?_,?_⟩
  · intro z hz
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right (by positivity) (hgn z hz)).trans_eq (by ring)
  · intro z hz
    have H := hEq z hz
    simp only [a,inner_smul_left,Complex.conj_ofReal,ContinuousLinearMap.adjoint_inner_left,RCLike.inner_apply,map_one,mul_one] at H
    rw [map_smul,smul_eq_mul,Complex.ofReal_mul,mul_assoc,H]
    unfold τ0
    rw [← mul_assoc,mul_inv_cancel₀ (by exact_mod_cast ne_of_gt hK),one_mul]
end
end R427
