import R210.ActualRotation
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2200000

def angularGate (i:Fin 4) (x:Plane):ℝ:=Real.smoothTransition (4*(rotateIndex i x 1)-1)

def angularPatch (i:Fin 4) (x:Plane):ℝ:=
  if i=0 then angularGate 0 x else if i=1 then (1-angularGate 0 x)*angularGate 1 x
  else if i=2 then (1-angularGate 0 x)*(1-angularGate 1 x)*angularGate 2 x
  else (1-angularGate 0 x)*(1-angularGate 1 x)*(1-angularGate 2 x)*angularGate 3 x

lemma angularGate_smooth (i:Fin 4):ContDiff ℝ (↑(⊤:ℕ∞)) (angularGate i):=by
  unfold angularGate
  apply Real.smoothTransition.contDiff.comp
  have H:ContDiff ℝ (↑(⊤:ℕ∞)) (fun x:Plane=>rotateIndex i x 1):=
    (show ContDiff ℝ (↑(⊤:ℕ∞)) (fun z:Plane=>z 1) from contDiff_piLp_apply (p:=2)).comp (rotateIndex i).toContinuousLinearEquiv.contDiff
  exact (contDiff_const.mul H).sub contDiff_const

lemma angularPatch_smooth (i:Fin 4):ContDiff ℝ (↑(⊤:ℕ∞)) (angularPatch i):=by
  rcases i with ⟨k,hk⟩
  interval_cases k <;> simp [angularPatch] <;> 
    first | exact angularGate_smooth _
          | exact (contDiff_const.sub (angularGate_smooth _)).mul (angularGate_smooth _)
          | exact ((contDiff_const.sub (angularGate_smooth _)).mul (contDiff_const.sub (angularGate_smooth _))).mul (angularGate_smooth _)
          | exact (((contDiff_const.sub (angularGate_smooth _)).mul (contDiff_const.sub (angularGate_smooth _))).mul
              (contDiff_const.sub (angularGate_smooth _))).mul (angularGate_smooth _)

lemma angularGate_bounds (i:Fin 4) (x:Plane):angularGate i x∈Set.Icc (0:ℝ) 1:=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
lemma angularGate_one (i:Fin 4) (x:Plane) (h:1/2≤rotateIndex i x 1):angularGate i x=1:=
  Real.smoothTransition.one_of_one_le (by linarith)
lemma angularGate_support (i:Fin 4) (x:Plane) (h:angularGate i x≠0):1/4<rotateIndex i x 1:=by
  by_contra! H; exact h (Real.smoothTransition.zero_of_nonpos (by linarith))
lemma angularPatch_bounds (i:Fin 4) (x:Plane):angularPatch i x∈Set.Icc (0:ℝ) 1:=by
  have h (i:Fin 4):angularGate i x∈Set.Icc (0:ℝ) 1:=angularGate_bounds i x
  have h1 (i:Fin 4):1-angularGate i x∈Set.Icc (0:ℝ) 1:=⟨by linarith [(h i).2],by linarith [(h i).1]⟩
  have hm {a b:ℝ} (ha:a∈Set.Icc (0:ℝ) 1) (hb:b∈Set.Icc (0:ℝ) 1):a*b∈Set.Icc (0:ℝ) 1:=
    ⟨mul_nonneg ha.1 hb.1,(mul_le_mul ha.2 hb.2 hb.1 (by norm_num:0≤(1:ℝ))).trans_eq (by ring)⟩
  fin_cases i <;> simp [angularPatch] <;>
    first | exact h _ | exact hm (h1 _) (h _) | exact hm (hm (h1 _) (h1 _)) (h _) | exact hm (hm (hm (h1 _) (h1 _)) (h1 _)) (h _)

lemma angularPatch_support (i:Fin 4) (x:Plane) (h:angularPatch i x≠0):1/4<rotateIndex i x 1:=by
  apply angularGate_support i x
  intro H
  apply h
  rcases i with ⟨k,hk⟩
  interval_cases k <;> simp [angularPatch] at * <;> aesop

lemma angularPatch_sum (x:Plane) (h:3/4≤‖x‖^2):∑ i:Fin 4,angularPatch i x=1:=by
  have hNorm:‖x‖^2=(x 0)^2+(x 1)^2:=by
    rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two];simp [Real.norm_eq_abs,sq_abs]
  have H:|x 0|≥1/2∨|x 1|≥1/2:=by
    by_contra! hbad
    have hA:|x 0|^2<(1/2:ℝ)^2:=pow_lt_pow_left₀ hbad.1 (abs_nonneg _) (by norm_num:2≠0)
    have hB:|x 1|^2<(1/2:ℝ)^2:=pow_lt_pow_left₀ hbad.2 (abs_nonneg _) (by norm_num:2≠0)
    rw [sq_abs] at hA hB
    nlinarith
  have Hg:angularGate 0 x=1∨angularGate 1 x=1∨angularGate 2 x=1∨angularGate 3 x=1:=by
    rcases H with H|H
    · rcases le_total (x 0) 0 with hn|hp
      · right;right;right;apply angularGate_one
        rw [rotateIndex_second_3,←abs_of_nonpos hn];exact H
      · right;left;apply angularGate_one
        rw [rotateIndex_second_1,←abs_of_nonneg hp];exact H
    · rcases le_total (x 1) 0 with hn|hp
      · right;right;left;apply angularGate_one
        rw [rotateIndex_second_2,←abs_of_nonpos hn];exact H
      · left;apply angularGate_one
        rw [rotateIndex_second_0,←abs_of_nonneg hp];exact H
  simp [Fin.sum_univ_succ,angularPatch]
  rcases Hg with H|H|H|H <;> rw [H] <;> ring

lemma band_norm_lower {j:ℕ} (hj:7 ≤ j) {ξ:Plane} (h:bandFn j ξ≠0):3/4≤‖ξ‖^2:=by
  have H:=band_actual_support h
  rw [radialDeficit_norm] at H
  have H2:=pow_le_pow_left₀ (coarseH_pos j).le (coarseH_small hj) 2
  nlinarith [H.2.2]

lemma boundary_norm_lower {j:ℕ} (hj:7 ≤ j) {ξ:Plane} (h:boundaryFn j ξ≠0):3/4≤‖ξ‖^2:=by
  have H:=(div_lt_iff₀ (sq_pos_of_pos (coarseH_pos j))).mp (boundaryProfile_support h).2
  rw [radialDeficit_norm] at H
  have H2:=pow_le_pow_left₀ (coarseH_pos j).le (coarseH_small hj) 2
  nlinarith

def upperPatch (i:Fin 4):Plane→ℝ:=angularPatch i ∘ (rotateIndex i).symm
lemma upperPatch_smooth (i:Fin 4):ContDiff ℝ (↑(⊤:ℕ∞)) (upperPatch i):=
  (angularPatch_smooth i).comp (rotateIndex i).symm.toContinuousLinearEquiv.contDiff
lemma upperPatch_bound (i:Fin 4) (x:Plane):|upperPatch i x|≤1:=by
  change |angularPatch i ((rotateIndex i).symm x)|≤1
  rw [abs_of_nonneg (angularPatch_bounds _ _).1]
  exact (angularPatch_bounds _ _).2
lemma upperPatch_support (i:Fin 4) (x:Plane) (h:upperPatch i x≠0):1/4<x 1:=by
  have H:=angularPatch_support i ((rotateIndex i).symm x) h
  rwa [LinearIsometryEquiv.apply_symm_apply] at H

end
end R210.Actual
