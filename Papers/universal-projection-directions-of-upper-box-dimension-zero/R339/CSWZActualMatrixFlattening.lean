import R339.CSWZMatrixProjectionSpread
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

lemma normalL1_ge_euclidean {m:ℕ}(b:Param m):euclideanDist b 0 ≤ normalL1 b := by
  unfold euclideanDist normalL1
  apply (Real.sqrt_le_iff).mpr
  refine ⟨Finset.sum_nonneg fun _ _=>abs_nonneg _,?_⟩
  simpa [sq_abs] using (Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i:Fin m=>|b i|) (fun _ _=>abs_nonneg _))

lemma normalL1_bound {m:ℕ}(b:Param m)(hb:∀i,|b i| ≤ 2):
    normalL1 b ≤ 2*(m:ℝ) := by
  unfold normalL1
  calc
    _ ≤ ∑i:Fin m,(2:ℝ) := Finset.sum_le_sum fun i _=>hb i
    _=_ := by simp;ring

lemma directionOutput_box {k m B N:ℕ}(F:Finset (Fin (k*m)→ℕ))(hFC:cellUnion (2^B) N F⊆unitCube (k*m))
    (b:Param m)(hb:∀i,|b i| ≤ 2):
    ∀z∈F.image (directionOutput B N b),∀i,|z i| ≤ ((2*m+1:ℕ):ℝ) := by
  intro z hz i
  obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hz
  let θ := directionCenter B N g
  have hθ:θ∈unitCube (k*m) := directionCenter_unit hFC hg
  have hS:|slopeApply θ b i| ≤ 2*(m:ℝ) := by
    unfold slopeApply
    calc
      _ ≤ ∑j:Fin m,|paramEntry θ i j*b j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑j:Fin m,(2:ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        have hT:0 ≤ paramEntry θ i j∧paramEntry θ i j ≤ 1 := hθ (finProdFinEquiv (i,j))
        rw [abs_mul,abs_of_nonneg hT.1]
        exact (mul_le_mul hT.2 (hb j) (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
      _=_ := by simp;ring
  have hS':dist (directionOutput B N b g) (slopeApply θ b) ≤ baseScale B N := by
    unfold directionOutput θ
    rw [dist_comm]
    exact snap_dist (baseScale_pos _ _) _
  have hI := dist_le_pi_dist (directionOutput B N b g) (slopeApply θ b) i
  rw [Real.dist_eq] at hI
  have HH := abs_add_le (directionOutput B N b g i-slopeApply θ b i) (slopeApply θ b i)
  rw [sub_add_cancel] at HH
  have hδ:baseScale B N ≤ 1 := dyScale_le_one _
  push_cast
  linarith only [hS',hI,HH,hS,hδ]

lemma exists_multiplier_M (m:ℕ):∃M:ℕ,2*(m:ℝ) ≤ (2:ℝ)^M := by
  have H:∀ᶠ M:ℕ in atTop,(2*(m:ℝ))*dyScale M < 1 := by
    simpa only [Real.rpow_one,mul_zero] using ((dyScale_pos_power_zero (show 0 < (1:ℝ) by norm_num)).const_mul (2*(m:ℝ))).eventually (gt_mem_nhds (by norm_num:(2*(m:ℝ))*0 < 1))
  obtain ⟨M,hM⟩ := eventually_atTop.mp H
  refine ⟨M,?_⟩
  apply (mul_le_mul_right (dyScale_pos M)).mp
  rw [dyScale_pow_two_cancel]
  exact (hM M le_rfl).le

/-- Actual CSWZ I Theorem 3.2 in the nonnegative unit
direction chart needed by R339: the literal model-hyperplane
spread condition of direction cells, actual rounded matrix
projection of their uniform mass, and true finite
convolution L². All dyadic scales, actual b with Euclidean
norm at least delta^epsilon, no assumed flattening. -/
theorem actual_matrix_flattening {k m:ℕ}(hd:Module.finrank ℝ E=k)(hk:0 < k)(hm:0 < m)
    (frame:OrthonormalBasis (Fin k) ℝ E)(α γ:ℝ)(hα:0 ≤ α)(hαk:α < k)(hγ:0 < γ)(hγ1:γ ≤ 1):
    ∃ε:ℝ,0 < ε∧∃J:ℕ,∀B N:ℕ,J ≤ B*N→
      ∀A:Finset (Param k),A.Nonempty→GridPoints (baseScale B N) A→
      (∀x∈A,∀i,|x i| ≤ 1)→(A.card:ℝ) ≤ (baseScale B N)^(-α)→
      ∀F:Finset (Fin (k*m)→ℕ),F.Nonempty→cellUnion (2^B) N F⊆unitCube (k*m)→
      LiteralSpread B N F γ ((baseScale B N)^(-ε))→
      ∀b:Param m,(∀i,|b i| ≤ 2)→(baseScale B N)^ε ≤ euclideanDist b 0→
      let P := F.image (directionOutput B N b)
      let v := pushWeight F (uniformFiniteWeight F) (directionOutput B N b)
      finiteL2 (A+P) (finiteConv A P (uniformFiniteWeight A) v)  < 
        (baseScale B N)^ε*finiteL2 A (uniformFiniteWeight A) := by
  obtain ⟨M,hM⟩ := exists_multiplier_M m
  obtain ⟨C,K,β,hβ,hβγ,hKC,hScale⟩ := matrix_scale_parameters k m M γ hγ
  obtain ⟨ε0,hε0,J0,H⟩ := actual_all_dyadic_flattening hd hk frame (2*m+1) α β hα hαk hβ
  let ε := ε0/4
  have hε:0 < ε := by unfold ε;positivity
  let D:ℝ := (2:ℝ)^(γ*((M+K:ℕ):ℝ))
  have hTail:∀ᶠ j:ℕ in atTop,D*(dyScale j)^ε0 < 1 := 
    ((dyScale_pos_power_zero hε0).const_mul D).eventually (gt_mem_nhds (by simp:D*0 < 1))
  obtain ⟨J1,hJ1⟩ := eventually_atTop.mp hTail
  refine ⟨ε,hε,max J0 J1+1,?_⟩
  intro B N hj A hA hAg hAb hAc F hF hFC hSpread b hb hbn
  let j := B*N
  let δ := baseScale B N
  let lam := normalL1 b
  have hδ:0 < δ := baseScale_pos _ _
  have hδ1:δ ≤ 1 := dyScale_le_one _
  have hlamL:δ^ε ≤ lam := hbn.trans (normalL1_ge_euclidean b)
  have hlam:0 < lam := (Real.rpow_pos_of_pos hδ _).trans_le hlamL
  have hb0:b≠0 := by
    intro he
    change 0<normalL1 b at hlam
    rw [he] at hlam
    simp [normalL1] at hlam
  have hlamM:lam ≤ (2:ℝ)^M := (normalL1_bound b hb).trans hM
  obtain ⟨q,hBinL,hBinU⟩ := dyadic_multiplier_bin M lam hlam hlamM
  have hq: (q:ℝ) ≤ (M:ℝ)+ε*(j:ℝ) := multiplier_bin_log_bound hlamL hBinU
  let P := F.image (directionOutput B N b)
  let v := pushWeight F (uniformFiniteWeight F) (directionOutput B N b)
  have hPn:P.Nonempty := hF.image _
  have hPg := directionOutput_grid (B := B) (N := N) b F
  have hPbox := directionOutput_box F hFC b hb
  have hAbox:∀x∈A,∀i,|x i| ≤ ((2*m+1:ℕ):ℝ) := fun x hx i=>(hAb x hx i).trans (by push_cast;linarith [Nat.cast_nonneg (α:=ℝ) m])
  have hV:∀p∈P,0 ≤ v p := fun p hp=>pushWeight_nonneg F (uniformFiniteWeight F) (directionOutput B N b) (fun i _=>uniformFiniteWeight_nonneg F i) p
  have hVm:∑p∈P,v p=1 := by
    have hDE : (fun x y:Param k=>Classical.propDecidable (x=y))=(inferInstance:DecidableEq (Param k)):=Subsingleton.elim _ _
    have h:=(pushWeight_sum F (uniformFiniteWeight F) (directionOutput B N b)).trans (uniformFiniteWeight_sum F hF)
    rw [hDE] at h
    exact h
  have hVspread:pointSpread P v j β (δ^(-2*ε0)) := by
    have hS := actual_matrix_projection_spread (M := M) (C := C) (K := K) (q := q) β γ (δ^(-ε))
      hβ hγ hβγ (Real.rpow_nonneg hδ.le _) hKC b hb0 F hF hSpread
      (fun i hqi hiK=>hScale lam hlam hlamM j q i hqi hiK hBinL hBinU)
    apply pointSpread_mono_constant _ hS
    have hBound:(2:ℝ)^(γ*((q+K:ℕ):ℝ)) ≤ D*δ^(-γ*ε) := by
      rw [Nat.cast_add]
      have hExp:γ*((q:ℝ)+K) ≤ γ*((M:ℝ)+K)+γ*ε*(j:ℝ) := by
        nlinarith only [mul_le_mul_of_nonneg_left hq hγ.le]
      refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) hExp).trans_eq ?_
      rw [Real.rpow_add (by norm_num:0 < (2:ℝ))]
      have he:δ^(-γ*ε)=(2:ℝ)^(γ*ε*(j:ℝ)) := by
        change (dyScale j)^(-γ*ε)=(2:ℝ)^(γ*ε*(j:ℝ))
        rw [dyScale_pow_exp,Real.rpow_def_of_pos (by norm_num:0 < (2:ℝ))]
        congr 1
        ring
      unfold D
      rw [Nat.cast_add,he]
    have hD:D ≤ δ^(-ε0) := by
      rw [Real.rpow_neg hδ.le,←one_div,le_div_iff₀ (Real.rpow_pos_of_pos hδ _)]
      exact (hJ1 j (by unfold j;omega)).le
    have hEx:ε0+ε+γ*ε ≤ 2*ε0 := by
      have H := mul_le_mul_of_nonneg_right hγ1 hε.le
      unfold ε at H ⊢
      linarith only [H,hε0]
    calc
      _ ≤ δ^(-ε)*(D*δ^(-γ*ε)) := mul_le_mul_of_nonneg_left hBound (Real.rpow_nonneg hδ.le _)
      _ ≤ δ^(-ε)*(δ^(-ε0)*δ^(-γ*ε)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hD (Real.rpow_nonneg hδ.le _)) (Real.rpow_nonneg hδ.le _)
      _=δ^(-(ε0+ε+γ*ε)) := by rw [←Real.rpow_add hδ,←Real.rpow_add hδ];congr 1;ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith only [hEx])
  have hR := H j (by unfold j;omega) A P hA hPn hAg hPg hAbox hPbox hAc (uniformFiniteWeight A) v
    (fun i _=>uniformFiniteWeight_nonneg A i) hV (uniformFiniteWeight_sum A hA) hVm hVspread
  exact hR.trans_le (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by unfold ε;linarith only [hε0])) (finiteL2_nonneg _ _))
end
end R339.CSWZ
