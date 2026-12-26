import R427.OperatorPositiveKernel

/-! Actual common and separate diagonal radial profile factorization. -/
namespace R427
open Set Filter Complex Finset Metric Topology
open scoped BigOperators ComplexInnerProductSpace
noncomputable section
local notation "conj" => starRingEnd ℂ
set_option maxHeartbeats 1500000

variable {E W U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]

def commonScale (s : ℝ) : W→L[ℂ] W := (Real.sqrt s:ℂ) • 1

lemma commonScale_norm_le {s : ℝ} (hs : s≤1) : ‖(commonScale s : W→L[ℂ] W)‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  rw [commonScale,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,norm_smul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),one_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) ((Real.sqrt_le_one).2 hs)

lemma commonScale_inner {s : ℝ} (hs : 0≤s) (u v : W) :
    ⟪commonScale s u,commonScale s v⟫=(s:ℂ)*⟪u,v⟫ := by
  simp only [commonScale,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal]
  rw [← mul_assoc,← Complex.ofReal_mul,← sq,Real.sq_sqrt hs]

lemma commonScale_norm_sq {s : ℝ} (hs : 0≤s) (v : W) :
    ‖commonScale s v‖^2=s*‖v‖^2 := by
  rw [commonScale,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,norm_smul,mul_pow,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hs]

/-- Common profile: arbitrary Hilbert input, output multiplicity, actual
operator-norm analytic factor with universal 17 (manuscript 20). -/
theorem actual_common_profile_factorization (F : ℂ→(E→L[ℂ] W)) (τ : ℂ→(U→L[ℂ] W))
    (hτ : DifferentiableOn ℂ τ unitDisk)
    (w : ℕ→ℝ) (hw : ∀ n,0≤w n) (hws : Summable w) (htotal : ∑' n,w n≤1)
    (hgate : ∀ z∈unitDisk,‖τ z‖≤radialProfile w ‖z‖)
    (hprofile : ∀ i j : unitDisk×W,
      ⟪(F i.1.1).adjoint i.2,(F j.1.1).adjoint j.2⟫ =
        (∑' n,(w n:ℂ)*diskCross i.1 j.1^n)*⟪i.2,j.2⟫) :
    ∃ G : ℂ→(U→L[ℂ] E),DifferentiableOn ℂ G unitDisk ∧
      (∀ z∈unitDisk,‖G z‖≤17) ∧ ∀ z∈unitDisk,(F z).comp (G z)=τ z := by
  let s := cumulativeMass w
  let D : ℕ→(W→L[ℂ] W) := fun n=>commonScale (s n)
  have hs0 := cumulativeMass_nonneg w hw
  have hs1 : ∀ n,s n≤1 := fun n=>(hws.sum_le_tsum _ (fun i _=>hw i)).trans htotal
  have hD : ∀ n,‖D n‖≤1 := fun n=>commonScale_norm_le (hs1 n)
  have hPos : ∀ l (z : Fin l→unitDisk) (c : Fin l→ℂ) (v : Fin l→W),
      (∑' n,‖vectorMoment z c (fun i=>(τ (z i).1).adjoint (v i)) n‖^2) ≤
        289*(∑' n,‖D n (vectorMoment z c v n)‖^2) := by
    intro l z c v
    have he : ∀ n,‖D n (vectorMoment z c v n)‖^2=s n*‖vectorMoment z c v n‖^2 :=
      fun n=>commonScale_norm_sq (hs0 n) _
    simp_rw [he]
    exact actual_common_profile_moment_inequality hτ w hw hws htotal hgate z c v
  have hP : ∀ i j : unitDisk×W,
      (1-diskCross i.1 j.1)*(∑' n,⟪D n i.2,D n j.2⟫*diskCross i.1 j.1^n)=
        ⟪(F i.1.1).adjoint i.2,(F j.1.1).adjoint j.2⟫ := by
    intro i j
    rw [hprofile]
    have hh : ∀ n,⟪D n i.2,D n j.2⟫=(s n:ℂ)*⟪i.2,j.2⟫ :=
      fun n=>commonScale_inner (hs0 n) _ _
    simp_rw [hh]
    have he : ∀ n, (s n:ℂ)*⟪i.2,j.2⟫*diskCross i.1 j.1^n=
        ((s n:ℂ)*diskCross i.1 j.1^n)*⟪i.2,j.2⟫ := by intro n; ring
    simp_rw [he]
    rw [tsum_mul_right,← mul_assoc,cumulative_mass_geom w hw hs1 _ (diskCross_norm_lt i.1 j.1)]
  obtain ⟨G,hG,hn,hEq⟩ := operator_profile_factorization F τ D 289 (by norm_num) hD hPos hP
  exact ⟨G,hG,(fun z hz=>by simpa [show Real.sqrt 289=17 by rw [← show (17:ℝ)^2=289 by norm_num,Real.sqrt_sq (by norm_num)]] using hn z hz),hEq⟩

section Matrix
variable {d : ℕ}
abbrev Output := EuclideanSpace ℂ (Fin d)

def separateScale (s : Fin d→ℝ) : (Output (d:=d))→L[ℂ] Output (d:=d) :=
  (EuclideanSpace.equiv (Fin d) ℂ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i=>(Real.sqrt (s i):ℂ) • EuclideanSpace.proj i))

@[simp] lemma separateScale_apply (s : Fin d→ℝ) (u : Output (d:=d)) (i : Fin d) :
    separateScale s u i=(Real.sqrt (s i):ℂ)*u i := rfl

lemma separateScale_norm_le (s : Fin d→ℝ) (hs : ∀ i,s i≤1) : ‖separateScale s‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro u
  rw [one_mul]
  have h : ‖separateScale s u‖^2≤‖u‖^2 := by
    rw [matrix_norm_sq,matrix_norm_sq]
    apply sum_le_sum
    intro i _
    rw [separateScale_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _)
      (by nlinarith [Real.sqrt_nonneg (s i),(Real.sqrt_le_one).2 (hs i)])
  nlinarith [norm_nonneg (separateScale s u),norm_nonneg u]

lemma separateScale_norm_sq (s : Fin d→ℝ) (hs : ∀ i,0≤s i) (u : Output (d:=d)) :
    ‖separateScale s u‖^2=∑ i,s i*‖u i‖^2 := by
  rw [matrix_norm_sq]
  apply sum_congr rfl
  intro i _
  rw [separateScale_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (hs i)]

lemma separateScale_inner (s : Fin d→ℝ) (hs : ∀ i,0≤s i) (u v : Output (d:=d)) :
    ⟪separateScale s u,separateScale s v⟫=∑ i,(s i:ℂ)*conj (u i)*v i := by
  rw [PiLp.inner_apply]
  apply sum_congr rfl
  intro i _
  simp only [RCLike.inner_apply,separateScale_apply,map_mul,Complex.conj_ofReal]
  calc
    _ = ((Real.sqrt (s i):ℂ)*(Real.sqrt (s i):ℂ))*conj (u i)*v i := by ring
    _ = _ := by rw [← Complex.ofReal_mul,← sq,Real.sq_sqrt (hs i)]

/-- Separate profiles all-input factorization at a free threshold θ. -/
theorem actual_separate_profile_factorization
    (F : ℂ→(E→L[ℂ] Output (d:=d))) (τ : ℂ→(U→L[ℂ] Output (d:=d)))
    (hτ : DifferentiableOn ℂ τ unitDisk)
    (w : Fin d→ℕ→ℝ) (hw : ∀ i n,0≤w i n) (hws : ∀ i,Summable (w i))
    (htotal : ∀ i,∑' n,w i n≤1)
    {p θ : ℝ} (hp : 2≤p) (hθ : 0<θ)
    (hτnorm : ∀ z∈unitDisk,‖τ z‖≤1)
    (hrow : ∀ i z,z∈unitDisk → ‖outputRow τ i z‖≤(radialProfile (w i) ‖z‖)^(p/2))
    (hprofile : ∀ i j : unitDisk×Output (d:=d),
      ⟪(F i.1.1).adjoint i.2,(F j.1.1).adjoint j.2⟫ =
        ∑ k,(∑' n,(w k n:ℂ)*diskCross i.1 j.1^n)*conj (i.2 k)*(j.2 k)) :
    ∃ G : ℂ→(U→L[ℂ] E),DifferentiableOn ℂ G unitDisk ∧
      (∀ z∈unitDisk,‖G z‖≤Real.sqrt (θ⁻¹+289*(d:ℝ)*(3*θ)^(p-2))) ∧
        ∀ z∈unitDisk,(F z).comp (G z)=τ z := by
  let s := fun i=>cumulativeMass (w i)
  let D : ℕ→(Output (d:=d)→L[ℂ] Output (d:=d)) := fun n=>separateScale (fun i=>s i n)
  let C := θ⁻¹+289*(d:ℝ)*(3*θ)^(p-2)
  have hs0 : ∀ i n,0≤s i n := fun i=>cumulativeMass_nonneg (w i) (hw i)
  have hs1 : ∀ i n,s i n≤1 := fun i n=>(hws i |>.sum_le_tsum _ (fun j _=>hw i j)).trans (htotal i)
  have hD : ∀ n,‖D n‖≤1 := fun n=>separateScale_norm_le _ (fun i=>hs1 i n)
  have hC : 0≤C := add_nonneg (inv_nonneg.mpr hθ.le)
    (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _))
  have hPos : ∀ l (z : Fin l→unitDisk) (c : Fin l→ℂ) (v : Fin l→Output (d:=d)),
      (∑' n,‖vectorMoment z c (fun i=>(τ (z i).1).adjoint (v i)) n‖^2) ≤
        C*(∑' n,‖D n (vectorMoment z c v n)‖^2) := by
    intro l z c v
    simp only [D,separateScale_norm_sq _ (fun i=>hs0 i _)]
    exact actual_matrix_moment_inequality hτ w hw hws htotal hp hθ hτnorm hrow z c v
  have hP : ∀ i j : unitDisk×Output (d:=d),
      (1-diskCross i.1 j.1)*(∑' n,⟪D n i.2,D n j.2⟫*diskCross i.1 j.1^n)=
        ⟪(F i.1.1).adjoint i.2,(F j.1.1).adjoint j.2⟫ := by
    intro i j
    let x := diskCross i.1 j.1
    rw [hprofile]
    simp only [D,separateScale_inner _ (fun i=>hs0 i _)]
    simp_rw [sum_mul]
    rw [Summable.tsum_finsetSum (fun k _=>by
      have H := ((summable_mass_geom (s k) (hs0 k) (hs1 k) x (diskCross_norm_lt i.1 j.1)).mul_right (conj (i.2 k))).mul_right (j.2 k)
      apply H.congr; intro n; ring),mul_sum]
    apply sum_congr rfl
    intro k _
    have he : ∀ n,(s k n:ℂ)*conj (i.2 k)*(j.2 k)*x^n =
      ((s k n:ℂ)*x^n)*conj (i.2 k)*(j.2 k) := by intro n; ring
    change (1-x)*(∑' n,(s k n:ℂ)*conj (i.2 k)*(j.2 k)*x^n)=_
    simp_rw [he]
    rw [tsum_mul_right,tsum_mul_right,← mul_assoc,← mul_assoc,cumulative_mass_geom (w k) (hw k) (hs1 k) x (diskCross_norm_lt i.1 j.1)]
  exact operator_profile_factorization F τ D C hC hD hPos hP
end Matrix
end
end R427
