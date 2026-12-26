import R339.CSWZBranchLinearInterpolation
namespace R339.CSWZ
open Set MeasureTheory Filter Metric Finset
open scoped Topology Classical BigOperators ENNReal NNReal
noncomputable section
set_option maxHeartbeats 2000000

/-- Interpolation of an actual affine lower bound, with no extra
grid rounding loss. It uses both adjacent integer endpoint values. -/
lemma finite_branchLine_affine_lower (n:ℕ)(b:ℕ→ℝ)(A B:ℝ)
    (h:∀i≤n,A*(i:ℝ)+B≤b i):
    ∀x∈Icc (0:ℝ) (n:ℝ),A*x+B≤branchLine (clampBranch n b) x:=by
  intro x hx
  have hx0:0≤x:=hx.1
  have hi:⌊x⌋₊≤n:=by
    exact_mod_cast ((Nat.floor_le hx0).trans hx.2)
  by_cases he:⌊x⌋₊=n
  · have hEq:x=(n:ℝ):=le_antisymm hx.2 (by simpa only [he] using Nat.floor_le hx0)
    rw [hEq]
    simpa [branchLine,branchLineNonneg,clampBranch] using h n le_rfl
  · have hi1:⌊x⌋₊+1≤n:=by omega
    let w:ℝ:=x-(⌊x⌋₊:ℝ)
    have hw0:0≤w:=sub_nonneg.mpr (Nat.floor_le hx0)
    have hw1:w≤1:=by unfold w;linarith only [Nat.lt_floor_add_one x]
    have H0:=mul_le_mul_of_nonneg_left (h ⌊x⌋₊ hi) (sub_nonneg.mpr hw1)
    have H1:=mul_le_mul_of_nonneg_left (h (⌊x⌋₊+1) hi1) hw0
    unfold branchLine branchLineNonneg
    simp only [max_eq_left hx0,clampBranch,min_eq_left hi,min_eq_left hi1]
    push_cast at H1
    have Hx:A*x+B=(1-w)*(A*(⌊x⌋₊:ℝ)+B)+w*(A*((⌊x⌋₊:ℝ)+1)+B):=by unfold w;ring
    change A*x+B ≤ b ⌊x⌋₊+w*(b (⌊x⌋₊+1)-b ⌊x⌋₊)
    rw [Hx]
    nlinarith only [H0,H1]

lemma finite_branchLine_affine_upper (n:ℕ)(b:ℕ→ℝ)(A B:ℝ)
    (h:∀i≤n,b i≤A*(i:ℝ)+B):
    ∀x∈Icc (0:ℝ) (n:ℝ),branchLine (clampBranch n b) x≤A*x+B:=by
  intro x hx
  have hx0:0≤x:=hx.1
  have hi:⌊x⌋₊≤n:=by exact_mod_cast ((Nat.floor_le hx0).trans hx.2)
  by_cases he:⌊x⌋₊=n
  · have hEq:x=(n:ℝ):=le_antisymm hx.2 (by simpa only [he] using Nat.floor_le hx0)
    rw [hEq]
    simpa [branchLine,branchLineNonneg,clampBranch] using h n le_rfl
  · have hi1:⌊x⌋₊+1≤n:=by omega
    let w:ℝ:=x-(⌊x⌋₊:ℝ)
    have hw0:0≤w:=sub_nonneg.mpr (Nat.floor_le hx0)
    have hw1:w≤1:=by unfold w;linarith only [Nat.lt_floor_add_one x]
    have H0:=mul_le_mul_of_nonneg_left (h ⌊x⌋₊ hi) (sub_nonneg.mpr hw1)
    have H1:=mul_le_mul_of_nonneg_left (h (⌊x⌋₊+1) hi1) hw0
    unfold branchLine branchLineNonneg
    simp only [max_eq_left hx0,clampBranch,min_eq_left hi,min_eq_left hi1]
    push_cast at H1
    have Hx:A*x+B=(1-w)*(A*(⌊x⌋₊:ℝ)+B)+w*(A*((⌊x⌋₊:ℝ)+1)+B):=by unfold w;ring
    change b ⌊x⌋₊+w*(b (⌊x⌋₊+1)-b ⌊x⌋₊)≤A*x+B
    rw [Hx]
    nlinarith only [H0,H1]

/-- Terminal lower-tail bound at every real scale follows from the
actual discrete inequalities on a finite integer profile. -/
lemma finite_branchLine_terminal_upper {n:ℕ}{b:ℕ→ℝ}{D:ℝ≥0}
    (hb:∀i<n,0≤b (i+1)-b i∧b (i+1)-b i≤(D:ℝ))
    (k e:ℝ)(hTail:∀i≤n,b n-b i≤k*((n:ℝ)-(i:ℝ))+e):
    ∀x∈Icc (0:ℝ) (n:ℝ),
      branchLine (clampBranch n b) n-branchLine (clampBranch n b) x≤k*((n:ℝ)-x)+e:=by
  have hL:=finite_branchLine_affine_lower n b k (b n-k*(n:ℝ)-e)
    (fun i hi=>by have H:=hTail i hi;nlinarith only [H])
  intro x hx
  rw [(finite_branchLine_actual n b D hb).2.2 n le_rfl]
  have H:=hL x hx
  nlinarith only [H]
end
end R339.CSWZ
