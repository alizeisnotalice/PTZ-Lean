import R339.CSWZIndexedMatrixSpread
import R339.CSWZActualMatrixFlattening
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

lemma indexedOutput_box {I:Type*}{k m j:ℕ}(center:I→Param (k*m))(F:Finset I)
    (hFC:∀i∈F,∀a,|center i a| ≤ 1)(b:Param m)(hb:∀i,|b i| ≤ 2):
    ∀z∈F.image (indexedOutput (dyScale j) center b),∀i,|z i| ≤ ((2*m+1:ℕ):ℝ) := by
  intro z hz i
  obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hz
  let θ := center g
  have hS:|slopeApply θ b i| ≤ 2*(m:ℝ) := by
    unfold slopeApply
    calc
      _ ≤ ∑l:Fin m,|paramEntry θ i l*b l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑l:Fin m,(2:ℝ) := by
        apply Finset.sum_le_sum
        intro l hl
        rw [abs_mul]
        exact (mul_le_mul (hFC g hg _) (hb l) (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
      _=_ := by simp;ring
  have hS':dist (indexedOutput (dyScale j) center b g) (slopeApply θ b) ≤ dyScale j := by
    unfold indexedOutput θ
    rw [dist_comm]
    exact snap_dist (dyScale_pos j) _
  have hI := dist_le_pi_dist (indexedOutput (dyScale j) center b g) (slopeApply θ b) i
  rw [Real.dist_eq] at hI
  have HH := abs_add_le (indexedOutput (dyScale j) center b g i-slopeApply θ b i) (slopeApply θ b i)
  rw [sub_add_cancel] at HH
  have hδ:dyScale j ≤ 1 := dyScale_le_one _
  push_cast
  linarith only [hS',hI,HH,hS,hδ]

/-- Full signed box version through actual indexed cells.
The cells may be any witnessed fine neighborhoods; in
particular they are the actual signed half-open dyadic
cells of every lattice support Θ in [-1,1]. -/
theorem actual_indexed_matrix_flattening {k m:ℕ}(hd:Module.finrank ℝ E=k)(hk:0 < k)(hm:0 < m)
    (frame:OrthonormalBasis (Fin k) ℝ E)(α γ:ℝ)(hα:0 ≤ α)(hαk:α < k)(hγ:0 < γ)(hγ1:γ ≤ 1):
    ∃ε:ℝ,0 < ε∧∃J:ℕ,∀j ≥ J,
      ∀A:Finset (Param k),A.Nonempty→GridPoints (dyScale j) A→
      (∀x∈A,∀i,|x i| ≤ 1)→(A.card:ℝ) ≤ (dyScale j)^(-α)→
      ∀{I:Type}[DecidableEq I](center:I→Param (k*m))(cells:I→Set (Param (k*m)))(F:Finset I),
      F.Nonempty→(∀i∈F,∀a,|center i a| ≤ 1)→(∀i∈F,∀θ∈cells i,dist θ (center i) ≤ dyScale j)→
      IndexedLiteralSpread j cells F γ ((dyScale j)^(-ε))→
      ∀b:Param m,(∀i,|b i| ≤ 2)→(dyScale j)^ε ≤ euclideanDist b 0→
      let P := F.image (indexedOutput (dyScale j) center b)
      let v := pushWeight F (uniformFiniteWeight F) (indexedOutput (dyScale j) center b)
      finiteL2 (A+P) (finiteConv A P (uniformFiniteWeight A) v)  < 
        (dyScale j)^ε*finiteL2 A (uniformFiniteWeight A) := by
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
  intro j hj A hA hAg hAb hAc I _ center cells F hF hFC hCell hSpread b hb hbn
  let δ := dyScale j
  let lam := normalL1 b
  have hδ:0 < δ := dyScale_pos _
  have hδ1:δ ≤ 1 := dyScale_le_one _
  have hlamL:δ^ε ≤ lam := hbn.trans (normalL1_ge_euclidean b)
  have hlam:0 < lam := (Real.rpow_pos_of_pos hδ _).trans_le hlamL
  have hb0:b≠0 := by
    intro he
    change 0 < normalL1 b at hlam
    rw [he] at hlam
    simp [normalL1] at hlam
  have hlamM:lam ≤ (2:ℝ)^M := (normalL1_bound b hb).trans hM
  obtain ⟨q,hBinL,hBinU⟩ := dyadic_multiplier_bin M lam hlam hlamM
  have hq:(q:ℝ) ≤ (M:ℝ)+ε*(j:ℝ) := multiplier_bin_log_bound hlamL hBinU
  let P := F.image (indexedOutput δ center b)
  let v := pushWeight F (uniformFiniteWeight F) (indexedOutput δ center b)
  have hPn:P.Nonempty := hF.image _
  have hPg := indexedOutput_grid δ center b F
  have hPbox := indexedOutput_box (j := j) center F hFC b hb
  have hAbox:∀x∈A,∀i,|x i| ≤ ((2*m+1:ℕ):ℝ) := fun x hx i=>(hAb x hx i).trans (by push_cast;linarith [Nat.cast_nonneg (α := ℝ) m])
  have hV:∀p∈P,0 ≤ v p := fun p hp=>pushWeight_nonneg F (uniformFiniteWeight F) (indexedOutput δ center b) (fun i _=>uniformFiniteWeight_nonneg F i) p
  have hVm:∑p∈P,v p=1 := by
    have hDE:(fun x y:Param k=>Classical.propDecidable (x=y))=(inferInstance:DecidableEq (Param k)) := Subsingleton.elim _ _
    have h := (pushWeight_sum F (uniformFiniteWeight F) (indexedOutput δ center b)).trans (uniformFiniteWeight_sum F hF)
    rw [hDE] at h
    exact h
  have hVspread:pointSpread P v j β (δ^(-2*ε0)) := by
    have hS := actual_indexed_matrix_spread (M := M) (C := C) (K := K) (q := q) β γ (δ^(-ε))
      hβ hγ hβγ (Real.rpow_nonneg hδ.le _) hKC center cells F hF hCell b hb0 hSpread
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
      exact (hJ1 j (by omega)).le
    have hEx:ε0+ε+γ*ε ≤ 2*ε0 := by
      have HH := mul_le_mul_of_nonneg_right hγ1 hε.le
      unfold ε at HH ⊢
      linarith only [HH,hε0]
    calc
      _ ≤ δ^(-ε)*(D*δ^(-γ*ε)) := mul_le_mul_of_nonneg_left hBound (Real.rpow_nonneg hδ.le _)
      _ ≤ δ^(-ε)*(δ^(-ε0)*δ^(-γ*ε)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hD (Real.rpow_nonneg hδ.le _)) (Real.rpow_nonneg hδ.le _)
      _=δ^(-(ε0+ε+γ*ε)) := by rw [←Real.rpow_add hδ,←Real.rpow_add hδ];congr 1;ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith only [hEx])
  have hR := H j (by omega) A P hA hPn hAg hPg hAbox hPbox hAc (uniformFiniteWeight A) v
    (fun i _=>uniformFiniteWeight_nonneg A i) hV (uniformFiniteWeight_sum A hA) hVm hVspread
  exact hR.trans_le (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by unfold ε;linarith only [hε0])) (finiteL2_nonneg _ _))
end
end R339.CSWZ
