import R210.ActualIntervalProjections
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2200000

def gridLeft (h:ℝ) (i:ℕ):ℝ:= -1+(i:ℝ)*h
def gridRight (h:ℝ) (i:ℕ):ℝ:= -1+((i:ℝ)+1)*h
def gridCell (h:ℝ) (i:ℕ):Set ℝ:=Ioc (gridLeft h i) (gridRight h i)
def gridSymbol (h:ℝ) (i:ℕ):Symbol:=horizontalInterval (gridLeft h i) (gridRight h i)

lemma gridCell_disjoint {h:ℝ} (hh:0<h) {i j:ℕ} (hne:i≠j):
    Disjoint (gridCell h i) (gridCell h j):=by
  apply Set.disjoint_left.mpr
  intro x hx hy
  change gridLeft h i<x∧x≤gridRight h i at hx
  change gridLeft h j<x∧x≤gridRight h j at hy
  rcases lt_or_gt_of_ne hne with h|h
  · have H : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast h
    unfold gridLeft gridRight at hx hy
    nlinarith [mul_nonneg (sub_nonneg.mpr H) hh.le]
  · have H : (j:ℝ)+1 ≤ (i:ℝ) := by exact_mod_cast h
    unfold gridLeft gridRight at hx hy
    nlinarith [mul_nonneg (sub_nonneg.mpr H) hh.le]

lemma grid_exists {h:ℝ} (hh:0<h) {x:ℝ} (hx:-1<x) {M:ℕ}
    (hM:x≤ -1+(M:ℝ)*h):
    ∃ i:Fin M,x∈gridCell h i:=by
  let y:ℝ:=(x+1)/h
  let k:ℤ:=⌈y⌉-1
  have hy:0<y:=div_pos (by linarith) hh
  have H1:=Int.le_ceil y
  have H2:=Int.ceil_lt_add_one y
  have hk:0≤k:=by
    have H:0<(⌈y⌉:ℤ):=by exact_mod_cast hy.trans_le H1
    dsimp [k];omega
  have hY:y≤M:=by apply (div_le_iff₀ hh).mpr;linarith
  have hkM:k<(M:ℤ):=by
    have H:((k:ℝ))<(M:ℝ):=by unfold k;push_cast;linarith
    exact_mod_cast H
  let i:Fin M:=⟨k.toNat,(Int.toNat_lt (by omega)).mpr hkM⟩
  have hi:(i.val:ℝ)=(k:ℝ):=by exact_mod_cast Int.toNat_of_nonneg hk
  refine ⟨i,?_⟩
  unfold gridCell gridLeft gridRight
  constructor
  · rw [hi]
    have hK:(k:ℝ)<y:=by unfold k;push_cast;linarith
    have HH:=(lt_div_iff₀ hh).mp hK
    linarith
  · rw [hi]
    have hK:y≤(k:ℝ)+1:=by unfold k;push_cast;linarith
    have HH:=(div_le_iff₀ hh).mp hK
    linarith

lemma grid_symbol_value (h:ℝ) (i:ℕ) (ξ:Plane):
    gridSymbol h i ξ=if ξ 0∈gridCell h i then 1 else 0:=by simp [gridSymbol,horizontalInterval,gridCell]

lemma grid_sum_one {h:ℝ} (hh:0<h) {M:ℕ} {ξ:Plane} (hx:-1<ξ 0)
    (hM:ξ 0≤ -1+(M:ℝ)*h):
    ∑ i:Fin M,gridSymbol h i ξ=1:=by
  obtain ⟨i,hi⟩:=grid_exists hh hx hM
  calc
    _=gridSymbol h i ξ:=sum_eq_single i (by
      intro j hj hne
      rw [grid_symbol_value,if_neg]
      intro H
      have hne':j.val≠i.val:=fun h=>hne (Fin.ext h)
      exact Set.disjoint_left.mp (gridCell_disjoint hh hne') H hi) (by simp)
    _=1:=by rw [grid_symbol_value,if_pos hi]

lemma grid_refine_cell {h:ℝ} (hh:0<h) {D k:ℕ} (hD:0<D) {x:ℝ} (hx:x∈gridCell (h/(D:ℝ)) k):
    x∈gridCell h (k/D):=by
  have hDn:0<(D:ℝ):=by exact_mod_cast hD
  have H1:(k/D)*D≤k:=Nat.div_mul_le_self _ _
  have H2:k<(k/D+1)*D:=by have A:=Nat.mod_lt k hD;have B:=Nat.mod_add_div k D;rw [Nat.add_mul,one_mul,Nat.mul_comm (k/D) D];omega
  have H1':((k/D:ℕ):ℝ)*(D:ℝ)≤k:=by exact_mod_cast H1
  have H2':(k:ℝ)+1≤((k/D:ℕ):ℝ)*D+D:=by
    rw [Nat.add_mul,one_mul] at H2
    exact_mod_cast (show k+1≤k/D*D+D by omega)
  change gridLeft (h/(D:ℝ)) k<x∧x≤gridRight (h/(D:ℝ)) k at hx
  unfold gridCell at ⊢
  change gridLeft h (k/D)<x∧x≤gridRight h (k/D)
  unfold gridLeft gridRight at hx ⊢
  have HA:((k/D:ℕ):ℝ)*h≤(k:ℝ)*(h/(D:ℝ)):=by
    rw [←mul_div_assoc]
    apply (le_div_iff₀ hDn).mpr
    nlinarith [mul_le_mul_of_nonneg_right H1' hh.le]
  have HB:((k:ℝ)+1)*(h/(D:ℝ))≤(((k/D:ℕ):ℝ)+1)*h:=by
    rw [←mul_div_assoc]
    apply (div_le_iff₀ hDn).mpr
    exact (mul_le_mul_of_nonneg_right H2' hh.le).trans_eq (by ring)
  constructor <;> linarith [hx.1,hx.2]

end
end R210.Actual
