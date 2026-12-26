import Directional.AnnularFirstCover
namespace Directional
open Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1300000

def groupSeparated (Δ θ:ℕ→ℝ):Prop:=
  ∀ j k:ℕ,j<k→Δ k/θ k ≤ Δ j/(1000000:ℝ)^2

lemma simpleCover_empty (K:ℕ):SimpleCover K (∅:Set ℝ):=
  ⟨fun _=>∅,fun _=>simplePart_subsingleton subsingleton_empty,empty_subset _⟩

/-- Dyadically separated groups, actual possibly varying within-group
distances. At most one group can contribute to each true annulus. -/
theorem secondPart_from_group_distance {I:Type*} (f:I→ℝ) (g:I→ℕ)
    (Δ θ:ℕ→ℝ) (a L:ℝ) (hL:0<L)
    (hΔ:∀ j,0<Δ j) (hθ:∀ j,0<θ j∧θ j ≤ 1)
    (hsep:groupSeparated Δ θ) (K:ℕ)
    (hGroup:∀ j:ℕ,SimpleCover K (f '' {i|g i=j}))
    (hDist:∀ i, (1/4)*L*Δ (g i) ≤ |f i-a| ∧ |f i-a| ≤ (17/4)*L*(Δ (g i)/θ (g i))):
    SecondPart K (range f):=by
  refine ⟨a,fun m=>?_⟩
  by_cases h:(range f∩annulus a m).Nonempty
  · obtain ⟨x,⟨⟨i,rfl⟩,hi⟩⟩:=h
    apply simpleCover_mono (hGroup (g i))
    rintro y ⟨⟨j,rfl⟩,hj⟩
    refine ⟨j,?_,rfl⟩
    by_contra! Hne
    rcases lt_or_gt_of_ne Hne with hlt|hgt
    · have hS:=hsep (g j) (g i) hlt
      have h1:|f j-a| ≤ (17/4)*L*(Δ (g j)/θ (g j)):=(hDist j).2
      have h2: (1/4)*L*Δ (g j) ≤ |f j-a|:=(hDist j).1
      have h3:|f i-a| ≤ (17/4)*L*(Δ (g i)/θ (g i)):=(hDist i).2
      have h4:=mul_le_mul_of_nonneg_left hS (show 0 ≤ (17/4)*L by positivity)
      have h5:=annulus_upper hj
      have h6:=hi.1
      have h7:=mul_pos hL (hΔ (g j))
      nlinarith
    · have hS:=hsep (g i) (g j) hgt
      have h1: (1/4)*L*Δ (g i) ≤ |f i-a|:=(hDist i).1
      have h2:|f j-a| ≤ (17/4)*L*(Δ (g j)/θ (g j)):=(hDist j).2
      have h3:=mul_le_mul_of_nonneg_left hS (show 0 ≤ (17/4)*L by positivity)
      have h4:=hi.2
      have h5:=hj.1
      have h6:=annulus_upper hi
      nlinarith [mul_pos hL (hΔ (g i))]
  · rw [Set.not_nonempty_iff_eq_empty.mp h]
    exact simpleCover_empty K

/-- The intermediate cancellation window contains at most one group.
This applies uniformly, no matter how close c,d are to degeneracy. -/
theorem simpleCover_intermediate {I:Type*} (f:I→ℝ) (g:I→ℕ)
    (Δ θ:ℕ→ℝ) (B:ℝ) (hΔ:∀ j,0<Δ j)
    (hsep:groupSeparated Δ θ) (K:ℕ)
    (hGroup:∀ j:ℕ,SimpleCover K (f '' {i|g i=j}))
    (hMid:∀ i,Δ (g i)/8 ≤ B ∧ B ≤ 8*Δ (g i)/θ (g i)):
    SimpleCover K (range f):=by
  by_cases h:(range f).Nonempty
  · obtain ⟨x,i,rfl⟩:=h
    apply simpleCover_mono (hGroup (g i))
    rintro y ⟨j,rfl⟩
    refine ⟨j,?_,rfl⟩
    by_contra! hne
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · have H:=mul_le_mul_of_nonneg_left (hsep (g j) (g i) hlt) (show (0:ℝ) ≤ 8 by norm_num)
      have hi: B ≤ 8*(Δ (g i)/θ (g i)):=by simpa [mul_div_assoc] using (hMid i).2
      linarith [(hMid j).1,hΔ (g j)]
    · have H:=mul_le_mul_of_nonneg_left (hsep (g i) (g j) hgt) (show (0:ℝ) ≤ 8 by norm_num)
      have hj: B ≤ 8*(Δ (g j)/θ (g j)):=by simpa [mul_div_assoc] using (hMid j).2
      linarith [(hMid i).1,hΔ (g i)]
  · rw [Set.not_nonempty_iff_eq_empty.mp h]
    exact simpleCover_empty K

lemma abs_add_low_bounds {a b Δ:ℝ}
    (ha:|a| ≤ Δ/8) (hb:Δ/2 ≤ |b|) (hb':|b| ≤ 2*Δ):
    3*Δ/8 ≤ |a+b| ∧ |a+b| ≤ 17*Δ/8:=by
  have h1:=abs_add a b
  have h2:=abs_sub_abs_le_abs_sub b (-a)
  rw [abs_neg,sub_neg_eq_add,add_comm b a] at h2
  constructor <;> linarith

lemma low_ratio_bounds {a b d Δ L:ℝ} (hL:0<L) (hΔ:0<Δ)
    (ha:|a| ≤ Δ/8) (hb:Δ/2 ≤ |b|) (hb':|b| ≤ 2*Δ)
    (hd:L/2 ≤ |d|) (hd':|d| ≤ 3*L/2):
    (1/4)*(1/L)*Δ ≤ |(a+b)/d| ∧ |(a+b)/d| ≤ (17/4)*(1/L)*Δ:=by
  have H:=abs_add_low_bounds ha hb hb'
  rw [abs_div]
  have hDp:0 < |d|:=(half_pos hL).trans_le hd
  constructor
  · have HH:(3*Δ/8)/(3*L/2) ≤ |a+b| /|d|:=
      (div_le_div_of_nonneg_left (by positivity) hDp hd').trans
        (div_le_div_of_nonneg_right H.1 hDp.le)
    have hEq:(1/4)*(1/L)*Δ=(3*Δ/8)/(3*L/2):=by field_simp [hL.ne'];ring
    exact hEq.le.trans HH
  · have HH:|a+b| /|d| ≤ (17*Δ/8)/(L/2):=
      (div_le_div_of_nonneg_right H.2 hDp.le).trans
        (div_le_div_of_nonneg_left (by positivity) (half_pos hL) hd)
    have hEq:(17*Δ/8)/(L/2)=(17/4)*(1/L)*Δ:=by field_simp [hL.ne'];ring
    exact HH.trans hEq.le
end
end Directional
