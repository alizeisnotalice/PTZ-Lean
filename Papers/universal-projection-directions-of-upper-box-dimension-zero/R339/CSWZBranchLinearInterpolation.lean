import Mathlib
namespace R339.CSWZ
open Set MeasureTheory Filter Metric Finset
open scoped Topology Classical BigOperators ENNReal NNReal
noncomputable section
set_option maxHeartbeats 4000000

def clampBranch (n:ℕ)(b:ℕ→ℝ):ℕ→ℝ:=fun i=>b (min i n)

lemma clampBranch_increment {n:ℕ}{b:ℕ→ℝ}{D:ℝ}(hD:0 ≤ D)
    (h:∀i<n,0 ≤ b (i+1)-b i∧b (i+1)-b i ≤ D):
    ∀i,0 ≤ clampBranch n b (i+1)-clampBranch n b i∧clampBranch n b (i+1)-clampBranch n b i ≤ D:=by
  intro i
  by_cases hi:i<n
  · unfold clampBranch
    rw [min_eq_left (by omega:i+1 ≤ n),min_eq_left hi.le]
    exact h i hi
  · unfold clampBranch
    rw [min_eq_right (by omega:n ≤ i+1),min_eq_right (le_of_not_gt hi),sub_self]
    exact ⟨le_rfl,hD⟩

lemma branch_discrete_diff {b:ℕ→ℝ}{D:ℝ}
    (h:∀i,0 ≤ b (i+1)-b i∧b (i+1)-b i ≤ D){i j:ℕ}(hij:i ≤ j):
    0 ≤ b j-b i∧b j-b i ≤ D*((j:ℝ)-(i:ℝ)):=by
  obtain ⟨l,rfl⟩:=Nat.exists_eq_add_of_le hij
  induction l with
  |zero=>simp
  |succ l ih=>
    have ih':=ih (by omega)
    obtain ⟨h0,h1⟩:=h (i+l)
    rw [←Nat.add_assoc]
    refine ⟨by linarith only [ih'.1,h0],?_⟩
    push_cast
    push_cast at ih'
    nlinarith only [ih'.2,h1]

def branchLineNonneg (b:ℕ→ℝ)(x:ℝ):ℝ:=
  b ⌊x⌋₊+(x-(⌊x⌋₊:ℝ))*(b (⌊x⌋₊+1)-b ⌊x⌋₊)

def branchLine (b:ℕ→ℝ)(x:ℝ):ℝ:=branchLineNonneg b (max x 0)

lemma branchLineNonneg_left {b:ℕ→ℝ}{D x:ℝ}(hx:0 ≤ x)
    (h:∀i,0 ≤ b (i+1)-b i∧b (i+1)-b i ≤ D):
    0 ≤ branchLineNonneg b x-b ⌊x⌋₊∧branchLineNonneg b x-b ⌊x⌋₊ ≤ D*(x-(⌊x⌋₊:ℝ)):=by
  have H:0 ≤ x-(⌊x⌋₊:ℝ):=sub_nonneg.mpr (Nat.floor_le hx)
  have hInc:=h ⌊x⌋₊
  unfold branchLineNonneg
  rw [add_sub_cancel_left]
  exact ⟨mul_nonneg H hInc.1,(mul_le_mul_of_nonneg_left hInc.2 H).trans_eq (by ring)⟩

lemma branchLineNonneg_right {b:ℕ→ℝ}{D x:ℝ}(hx:0 ≤ x)
    (h:∀i,0 ≤ b (i+1)-b i∧b (i+1)-b i ≤ D):
    0 ≤ b (⌊x⌋₊+1)-branchLineNonneg b x∧b (⌊x⌋₊+1)-branchLineNonneg b x ≤ D*((⌊x⌋₊:ℝ)+1-x):=by
  have H:0 ≤ (⌊x⌋₊:ℝ)+1-x:=sub_nonneg.mpr (Nat.lt_floor_add_one x).le
  have hInc:=h ⌊x⌋₊
  unfold branchLineNonneg
  rw [show b (⌊x⌋₊+1)-(b ⌊x⌋₊+(x-(⌊x⌋₊:ℝ))*(b (⌊x⌋₊+1)-b ⌊x⌋₊))=((⌊x⌋₊:ℝ)+1-x)*(b (⌊x⌋₊+1)-b ⌊x⌋₊) by ring]
  exact ⟨mul_nonneg H hInc.1,(mul_le_mul_of_nonneg_left hInc.2 H).trans_eq (by ring)⟩

lemma branchLineNonneg_diff {b:ℕ→ℝ}{D x y:ℝ}(hx:0 ≤ x)(hxy:x ≤ y)
    (h:∀i,0 ≤ b (i+1)-b i∧b (i+1)-b i ≤ D):
    0 ≤ branchLineNonneg b y-branchLineNonneg b x∧branchLineNonneg b y-branchLineNonneg b x ≤ D*(y-x):=by
  have hF:⌊x⌋₊ ≤ ⌊y⌋₊:=Nat.floor_mono hxy
  by_cases he:⌊x⌋₊=⌊y⌋₊
  · unfold branchLineNonneg
    rw [he,show b ⌊y⌋₊+(y-(⌊y⌋₊:ℝ))*(b (⌊y⌋₊+1)-b ⌊y⌋₊)-
      (b ⌊y⌋₊+(x-(⌊y⌋₊:ℝ))*(b (⌊y⌋₊+1)-b ⌊y⌋₊))=(y-x)*(b (⌊y⌋₊+1)-b ⌊y⌋₊) by ring]
    exact ⟨mul_nonneg (sub_nonneg.mpr hxy) (h _).1,(mul_le_mul_of_nonneg_left (h _).2 (sub_nonneg.mpr hxy)).trans_eq (by ring)⟩
  · have hI:⌊x⌋₊+1 ≤ ⌊y⌋₊:=by omega
    have hX:=branchLineNonneg_right hx h
    have hY:=branchLineNonneg_left (hx.trans hxy) h
    have hMid:=branch_discrete_diff h hI
    push_cast at hMid
    exact ⟨by linarith only [hX.1,hMid.1,hY.1],by nlinarith only [hX.2,hMid.2,hY.2]⟩

/-- Actual global piecewise-linear interpolation of a nondecreasing
finite branching sequence, constant outside the nonnegative
range, with preserved Lipschitz bound and exact integer values. -/
theorem branchLine_actual {b:ℕ→ℝ}{D:ℝ≥0}
    (h:∀i,0 ≤ b (i+1)-b i∧b (i+1)-b i ≤ (D:ℝ)):
    Monotone (branchLine b)∧LipschitzWith D (branchLine b)∧∀i:ℕ,branchLine b (i:ℝ)=b i:=by
  have hMon:Monotone (branchLine b):=by
    intro x y hxy
    unfold branchLine
    exact sub_nonneg.mp (branchLineNonneg_diff (le_max_right _ _) (max_le_max_right 0 hxy) h).1
  refine ⟨hMon,?_,?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    have H:dist (max x 0) (max y 0) ≤ dist x y:=by
      simpa using (LipschitzWith.id.max_const (0:ℝ)).dist_le_mul x y
    by_cases hxy:x ≤ y
    · rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (hMon hxy))]
      have hD:=branchLineNonneg_diff (le_max_right _ _) (max_le_max_right 0 hxy) h
      unfold branchLine
      rw [neg_sub]
      refine hD.2.trans ?_
      rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (max_le_max_right 0 hxy)),neg_sub] at H
      exact mul_le_mul_of_nonneg_left H D.coe_nonneg
    · have hyx:y ≤ x:=le_of_lt (lt_of_not_ge hxy)
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (hMon hyx))]
      have hD:=branchLineNonneg_diff (le_max_right _ _) (max_le_max_right 0 hyx) h
      unfold branchLine
      refine hD.2.trans ?_
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (max_le_max_right 0 hyx))] at H
      exact mul_le_mul_of_nonneg_left H D.coe_nonneg
  · intro i
    simp [branchLine,branchLineNonneg,max_eq_left (Nat.cast_nonneg i)]

theorem finite_branchLine_actual (n:ℕ)(b:ℕ→ℝ)(D:ℝ≥0)
    (h:∀i<n,0 ≤ b (i+1)-b i∧b (i+1)-b i ≤ (D:ℝ)):
    Monotone (branchLine (clampBranch n b))∧LipschitzWith D (branchLine (clampBranch n b))∧
      ∀i ≤ n,branchLine (clampBranch n b) (i:ℝ)=b i:=by
  obtain ⟨hm,hLip,hInt⟩:=branchLine_actual (D:=D) (clampBranch_increment D.coe_nonneg h)
  exact ⟨hm,hLip,fun i hi=>by rw [hInt,clampBranch,min_eq_left hi]⟩

end
end R339.CSWZ
