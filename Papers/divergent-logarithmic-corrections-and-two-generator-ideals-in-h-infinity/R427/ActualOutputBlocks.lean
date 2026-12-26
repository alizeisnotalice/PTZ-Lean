import R427.MatrixFactorization
import R427.OutputBlocks

/-! Actual finite independent Hilbert row blocks and genuine matrix order.
All gates used by MatrixFactorization are derived from the manuscript data. -/
namespace R427
open Set Filter Complex Finset Metric Topology
open scoped BigOperators ComplexInnerProductSpace
noncomputable section
local notation "conj" => starRingEnd ℂ
set_option maxHeartbeats 1800000

section Rows
variable {d : ℕ} {B : Fin d→Type*}
  [∀ i,NormedAddCommGroup (B i)] [∀ i,InnerProductSpace ℂ (B i)] [∀ i,CompleteSpace (B i)]
abbrev BlockSpace := PiLp 2 B
local instance : CompleteSpace (BlockSpace (B:=B)) :=
  ((PiLp.continuousLinearEquiv 2 ℂ B).isUniformEmbedding.isUniformInducing.completeSpace_congr
    (PiLp.continuousLinearEquiv 2 ℂ B).surjective).2 inferInstance

def blockRowOperator (F : (i : Fin d)→ℂ→(B i→L[ℂ] ℂ)) (z : ℂ) :
    BlockSpace (B:=B) →L[ℂ] Output (d:=d) :=
  (EuclideanSpace.equiv (Fin d) ℂ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i=>(F i z).comp (PiLp.proj 2 B i)))

@[simp] lemma blockRowOperator_apply (F : (i : Fin d)→ℂ→(B i→L[ℂ] ℂ)) (z : ℂ)
    (u : BlockSpace (B:=B)) (i : Fin d) : blockRowOperator F z u i=F i z (u i) := rfl

lemma blockRowOperator_adjoint_apply (F : (i : Fin d)→ℂ→(B i→L[ℂ] ℂ)) (z : ℂ)
    (v : Output (d:=d)) (i : Fin d) : ((blockRowOperator F z).adjoint v) i=(F i z).adjoint (v i) := by
  let a : BlockSpace (B:=B) := (PiLp.continuousLinearEquiv 2 ℂ B).symm (fun i=>(F i z).adjoint (v i))
  have ha : (blockRowOperator F z).adjoint v=a := by
    apply ext_inner_right ℂ
    intro x
    rw [ContinuousLinearMap.adjoint_inner_left,PiLp.inner_apply,PiLp.inner_apply]
    apply sum_congr rfl
    intro j _
    rw [blockRowOperator_apply]
    change ⟪v j,F j z (x j)⟫=⟪(F j z).adjoint (v j),x j⟫
    rw [ContinuousLinearMap.adjoint_inner_left]
  rw [ha]
  rfl

lemma row_adjoint_pair (F : ℂ→(B i→L[ℂ] ℂ)) (z t u v : ℂ) :
    ⟪(F z).adjoint u,(F t).adjoint v⟫ =
      (F z ((F t).adjoint 1))*conj u*v := by
  have hz : (F z).adjoint u = u • (F z).adjoint 1 := by rw [← map_smul]; simp
  have ht : (F t).adjoint v = v • (F t).adjoint 1 := by rw [← map_smul]; simp
  have he : ⟪(F z).adjoint (1:ℂ),(F t).adjoint 1⟫=F z ((F t).adjoint 1) := by
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp [RCLike.inner_apply]
  rw [hz,ht,inner_smul_left,inner_smul_right,he]
  ring

lemma block_gram_profile (F : (i : Fin d)→ℂ→(B i→L[ℂ] ℂ))
    (hF : ∀ i,DifferentiableOn ℂ (F i) unitDisk) (hrad : ∀ i,IsRadialNorm (F i)) :
    ∀ i j : unitDisk×Output (d:=d),
      ⟪(blockRowOperator F i.1.1).adjoint i.2,(blockRowOperator F j.1.1).adjoint j.2⟫ =
      ∑ k,(∑' n,(radialWeights (F k) n:ℂ)*diskCross i.1 j.1^n)*conj (i.2 k)*(j.2 k) := by
  intro i j
  rw [PiLp.inner_apply]
  apply sum_congr rfl
  intro k _
  rw [blockRowOperator_adjoint_apply,blockRowOperator_adjoint_apply,row_adjoint_pair]
  have ht : conj j.1.1∈unitDisk := (mem_unitDisk_iff _).2
    (by rw [Complex.norm_conj]; exact (mem_unitDisk_iff _).mp j.1.prop)
  have H := (actual_radial_kernel_hasSum (hF k) (hrad k) i.1.prop ht).tsum_eq
  have he : F k i.1.1 ((F k j.1.1).adjoint 1)=∑' n,(radialWeights (F k) n:ℂ)*diskCross i.1 j.1^n := by
    simpa [actualRowKernel,analyticReverseRiesz,diskCross] using H.symm
  rw [he]

/-- Equality of radial diagonal profiles gives equality of true off-diagonal
row kernels, by holomorphic polarization, even for different row spaces. -/
lemma same_radial_kernel {E1 E2 : Type*} [NormedAddCommGroup E1] [InnerProductSpace ℂ E1] [CompleteSpace E1]
    [NormedAddCommGroup E2] [InnerProductSpace ℂ E2] [CompleteSpace E2]
    {F : ℂ→(E1→L[ℂ] ℂ)} {G : ℂ→(E2→L[ℂ] ℂ)}
    (hF : DifferentiableOn ℂ F unitDisk) (hG : DifferentiableOn ℂ G unitDisk)
    (he : ∀ z∈unitDisk,‖F z‖=‖G z‖) :
    ∀ z∈unitDisk,∀ t∈unitDisk,actualRowKernel F z t=actualRowKernel G z t := by
  let K := fun z t=>actualRowKernel F z t-actualRowKernel G z t
  have hpath : ∀ a b c d : ℂ,∀ R : ℝ,
      (∀ x∈Metric.ball (0:ℂ) R,a*x+b∈unitDisk ∧ c*x+d∈unitDisk) →
      DifferentiableOn ℂ (fun x=>K (a*x+b) (c*x+d)) (Metric.ball 0 R) := by
    intro a b c d R h
    exact (actualRowKernel_path hF a b c d R h).sub (actualRowKernel_path hG a b c d R h)
  have hdiag : ∀ z∈unitDisk,K z (conj z)=0 := by intro z hz; simp [K,actualRowKernel_diag,he z hz]
  exact fun z hz t ht=> sub_eq_zero.mp (two_variable_polarization_zero K hpath hdiag z hz t ht)
end Rows

section Order
variable {d : ℕ} {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]

/-- Genuine diagonal matrix order ττ*≤A^p, tested against every output vector. -/
def DiagonalOrder (τ : ℂ→(U→L[ℂ] Output (d:=d))) (A : Fin d→ℂ→ℝ) (p : ℝ) : Prop :=
  ∀ z∈unitDisk,∀ v : Output (d:=d),‖(τ z).adjoint v‖^2≤∑ i,(A i z)^p*‖v i‖^2

lemma outputRow_adjoint_basis (τ : ℂ→(U→L[ℂ] Output (d:=d))) (z : ℂ) (i : Fin d) :
    (outputRow τ i z).adjoint 1=(τ z).adjoint (EuclideanSpace.single i 1) := by
  apply ext_inner_right ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_left,PiLp.inner_apply]
  rw [sum_eq_single i]
  · simp [outputRow,RCLike.inner_apply,EuclideanSpace.single_apply]
  · intro j _ hj; simp [EuclideanSpace.single_apply,hj]
  · simp

lemma diagonal_order_gates {τ : ℂ→(U→L[ℂ] Output (d:=d))} {A : Fin d→ℂ→ℝ} {p : ℝ}
    (hp : 2≤p) (hA0 : ∀ i z,z∈unitDisk → 0≤A i z)
    (hA1 : ∀ i z,z∈unitDisk → A i z≤1)
    (horder : DiagonalOrder τ A p) :
    (∀ z∈unitDisk,‖τ z‖≤1) ∧ (∀ i z,z∈unitDisk → ‖outputRow τ i z‖≤(A i z)^(p/2)) := by
  constructor
  · intro z hz
    have H : ‖(τ z).adjoint‖≤1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
      intro v
      have hh := horder z hz v
      have hl : ∑ i,(A i z)^p*‖v i‖^2≤‖v‖^2 := by
        rw [matrix_norm_sq]
        exact sum_le_sum (fun i _=>mul_le_of_le_one_left (sq_nonneg _)
          (Real.rpow_le_one (hA0 i z hz) (hA1 i z hz) (by linarith)))
      have h := hh.trans hl
      rw [one_mul]
      nlinarith [norm_nonneg ((τ z).adjoint v),norm_nonneg v]
    simpa using H
  · intro i z hz
    have H := horder z hz (EuclideanSpace.single i 1)
    rw [sum_eq_single i] at H
    · simp [EuclideanSpace.single_apply] at H
      have he : ‖outputRow τ i z‖ = ‖(τ z).adjoint (EuclideanSpace.single i 1)‖ := by
        rw [← outputRow_adjoint_basis,← rowRieszMap_apply,rowRiesz_norm]
      rw [← he] at H
      have hsq : ((A i z)^(p/2))^2=(A i z)^p := by
        rw [← Real.rpow_natCast,← Real.rpow_mul (hA0 i z hz)]
        congr 1; push_cast; ring
      rw [← hsq] at H
      nlinarith [norm_nonneg (outputRow τ i z),Real.rpow_nonneg (hA0 i z hz) (p/2)]
    · intro j _ hj; simp [EuclideanSpace.single_apply,hj]
    · simp
end Order
section MainUpper
variable {d : ℕ} {B : Fin d→Type*}
  [∀ i,NormedAddCommGroup (B i)] [∀ i,InnerProductSpace ℂ (B i)] [∀ i,CompleteSpace (B i)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
local instance : CompleteSpace (BlockSpace (B:=B)) :=
  ((PiLp.continuousLinearEquiv 2 ℂ B).isUniformEmbedding.isUniformInducing.completeSpace_congr
    (PiLp.continuousLinearEquiv 2 ℂ B).surjective).2 inferInstance

/-- Actual finite independent-output matrix theorem upper bound, every real
p≥2 and every positive number of blocks. Pointwise matrix order is the all
output-vector quadratic inequality, not merely diagonal bounds. -/
theorem paper_matrix_upper {p : ℝ} (hp : 2≤p) (hd : 1≤d)
    (F : (i : Fin d)→ℂ→(B i→L[ℂ] ℂ))
    (hF : ∀ i,DifferentiableOn ℂ (F i) unitDisk)
    (hrad : ∀ i,IsRadialNorm (F i))
    (hFbound : ∀ i z,z∈unitDisk→‖F i z‖≤1)
    (τ : ℂ→(U→L[ℂ] Output (d:=d))) (hτ : DifferentiableOn ℂ τ unitDisk)
    (horder : DiagonalOrder τ (fun i z=>‖F i z‖^2) p) :
    ∃ G : ℂ→(U→L[ℂ] BlockSpace (B:=B)),DifferentiableOn ℂ G unitDisk ∧
      (∀ z∈unitDisk,‖G z‖≤Real.sqrt (1+289*3^(p-2))*(d:ℝ)^(1/(2*(p-1)))) ∧
        ∀ z∈unitDisk,(blockRowOperator F z).comp (G z)=τ z := by
  let w := fun i=>radialWeights (F i)
  have hw : ∀ i n,0≤w i n := fun i n=>sq_nonneg _
  have hW : ∀ i,Summable (w i) ∧ ∑' n,w i n≤1 := fun i=>radial_weight_sum (hF i) (hrad i) (hFbound i)
  have hA0 : ∀ i z,z∈unitDisk → 0≤‖F i z‖^2 := fun _ _ _=>sq_nonneg _
  have hA1 : ∀ i z,z∈unitDisk → ‖F i z‖^2≤1 := fun i z hz=>by
    nlinarith [norm_nonneg (F i z),hFbound i z hz]
  obtain ⟨hτnorm,hrow0⟩ := diagonal_order_gates hp hA0 hA1 horder
  have hrow : ∀ i z,z∈unitDisk → ‖outputRow τ i z‖≤(radialProfile (w i) ‖z‖)^(p/2) := by
    intro i z hz
    have he := (actual_radial_profile_hasSum (hF i) (hrad i) hz).tsum_eq
    change radialProfile (w i) ‖z‖=‖F i z‖^2 at he
    rw [he]
    exact hrow0 i z hz
  let θ := (d:ℝ)^(-(1/(p-1)))
  have hd' : (1:ℝ)≤d := by exact_mod_cast hd
  have hθ : 0<θ := Real.rpow_pos_of_pos (by linarith) _
  have hprof := block_gram_profile F hF hrad
  obtain ⟨G,hG,hn,heq⟩ := actual_separate_profile_factorization (blockRowOperator F) τ hτ w hw
    (fun i=>(hW i).1) (fun i=>(hW i).2) hp hθ hτnorm hrow hprof
  refine ⟨G,hG,?_,heq⟩
  intro z hz
  have H := hn z hz
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤3) hθ.le] at H
  have HH : ‖G z‖≤Real.sqrt (θ⁻¹+(289*3^(p-2))*(d:ℝ)*θ^(p-2)) := H.trans_eq (by congr 1; ring)
  exact theorem_7_1_upper_bound hp hd' (mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _)) HH

/-- The common radial profile assertion for actual independent finite row
blocks follows without any multiplicity factor. The underlying
operator theorem is Hilbert-output general, not dimension-dependent. -/
theorem paper_common_profiles_upper (hd : 1≤d)
    (F : (i : Fin d)→ℂ→(B i→L[ℂ] ℂ))
    (hF : ∀ i,DifferentiableOn ℂ (F i) unitDisk)
    (hrad : ∀ i,IsRadialNorm (F i))
    (hFbound : ∀ i z,z∈unitDisk→‖F i z‖≤1)
    (hcommon : ∀ i j z,z∈unitDisk→‖F i z‖=‖F j z‖)
    (τ : ℂ→(U→L[ℂ] Output (d:=d))) (hτ : DifferentiableOn ℂ τ unitDisk)
    {p : ℝ} (hp : 2≤p) (horder : DiagonalOrder τ (fun i z=>‖F i z‖^2) p) :
    ∃ G : ℂ→(U→L[ℂ] BlockSpace (B:=B)),DifferentiableOn ℂ G unitDisk ∧
      (∀ z∈unitDisk,‖G z‖≤17) ∧ ∀ z∈unitDisk,(blockRowOperator F z).comp (G z)=τ z := by
  let o : Fin d := ⟨0,by omega⟩
  let w := radialWeights (F o)
  have hw : ∀ n,0≤w n := fun n=>sq_nonneg _
  obtain ⟨hws,htotal⟩ := radial_weight_sum (hF o) (hrad o) (hFbound o)
  have hgate : ∀ z∈unitDisk,‖τ z‖≤radialProfile w ‖z‖ := by
    intro z hz
    let a := ‖F o z‖^2
    have ha0 : 0≤a := sq_nonneg _
    have ha1 : a≤1 := by dsimp [a]; nlinarith [norm_nonneg (F o z),hFbound o z hz]
    have ha : a^p≤a^2 := by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge' ha0 ha1 (by norm_num) (by exact_mod_cast hp)
    have H : ‖(τ z).adjoint‖≤a := by
      apply ContinuousLinearMap.opNorm_le_bound _ ha0
      intro v
      have hh := horder z hz v
      have hl : ∑ i,(‖F i z‖^2)^p*‖v i‖^2 ≤ a^2*‖v‖^2 := by
        rw [matrix_norm_sq,mul_sum]
        apply sum_le_sum
        intro i _
        rw [hcommon i o z hz]
        exact mul_le_mul_of_nonneg_right ha (sq_nonneg _)
      have hb := hh.trans hl
      rw [← mul_pow] at hb
      nlinarith [norm_nonneg ((τ z).adjoint v),mul_nonneg ha0 (norm_nonneg v)]
    have he := (actual_radial_profile_hasSum (hF o) (hrad o) hz).tsum_eq
    change radialProfile w ‖z‖=a at he
    rw [he]
    simpa only [ContinuousLinearMap.adjoint.norm_map] using H
  have hprofile : ∀ i j : unitDisk×Output (d:=d),
      ⟪(blockRowOperator F i.1.1).adjoint i.2,(blockRowOperator F j.1.1).adjoint j.2⟫=
        (∑' n,(w n:ℂ)*diskCross i.1 j.1^n)*⟪i.2,j.2⟫ := by
    intro i j
    rw [PiLp.inner_apply,PiLp.inner_apply,mul_sum]
    apply sum_congr rfl
    intro k _
    rw [blockRowOperator_adjoint_apply,blockRowOperator_adjoint_apply,row_adjoint_pair]
    have ht : conj j.1.1∈unitDisk := (mem_unitDisk_iff _).2
      (by rw [Complex.norm_conj]; exact (mem_unitDisk_iff _).mp j.1.prop)
    have Hk := same_radial_kernel (hF k) (hF o) (hcommon k o) i.1.1 i.1.prop (conj j.1.1) ht
    have H := (actual_radial_kernel_hasSum (hF o) (hrad o) i.1.prop ht).tsum_eq
    have he : F k i.1.1 ((F k j.1.1).adjoint 1)=∑' n,(w n:ℂ)*diskCross i.1 j.1^n := by
      simpa [actualRowKernel,analyticReverseRiesz,diskCross,w] using Hk.trans H.symm
    rw [he,RCLike.inner_apply]; ring
  exact actual_common_profile_factorization (blockRowOperator F) τ hτ w hw hws htotal hgate hprofile
end MainUpper

end
end R427
