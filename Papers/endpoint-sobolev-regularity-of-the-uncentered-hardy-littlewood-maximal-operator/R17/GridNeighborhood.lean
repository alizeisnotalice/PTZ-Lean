import R17.GridSpatialGeometry
import R17.GridErrorPackets

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped BigOperators ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {d:ℕ}

def gridNeighborhood {M:ℕ} (L:ℕ) (p:LatticeIndex d M):Finset (LatticeIndex d M) :=
    univ.filter (fun q=>coordNeighbor L p.1 q.1)

lemma gridNeighborhood_self {M:ℕ} (L:ℕ) (p:LatticeIndex d M):p∈gridNeighborhood L p:=by
  simp [gridNeighborhood,coordNeighbor_refl]

lemma gridNeighborhood_symm {M:ℕ} (L:ℕ) (p q:LatticeIndex d M):
    q∈gridNeighborhood L p↔p∈gridNeighborhood L q:=by
  simp only [gridNeighborhood,mem_filter,Finset.mem_univ,true_and]
  exact ⟨coordNeighbor_symm,coordNeighbor_symm⟩

/-- Actual grid-neighbour multiplicity depends only on the coordinate
radius L and the ambient dimension, not on the padded spatial box. -/
theorem gridNeighborhood_card {M:ℕ} (L:ℕ) (p:LatticeIndex d M):
    (gridNeighborhood L p).card≤(2*L+1)^d := by
  let S:=gridNeighborhood L p
  let F:S→Fin d→Fin (2*L+1):=fun q i=>⟨(q.1.1 i-p.1 i+(L:ℤ)).toNat,by
    have H:coordNeighbor L p.1 q.1.1:=(mem_filter.mp q.2).2
    have Hi:=abs_le.mp (H i)
    omega⟩
  have hF:Function.Injective F:=by
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    funext i
    have H1:coordNeighbor L p.1 a.1.1:=(mem_filter.mp a.2).2
    have H2:coordNeighbor L p.1 b.1.1:=(mem_filter.mp b.2).2
    have h1:=abs_le.mp (H1 i)
    have h2:=abs_le.mp (H2 i)
    have HH:=congrArg Fin.val (congrFun h i)
    change (a.1.1 i-p.1 i+(L:ℤ)).toNat=(b.1.1 i-p.1 i+(L:ℤ)).toNat at HH
    omega
  have H:=Fintype.card_le_of_injective F hF
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] using H

/-- Genuine local partition around a finite grid point. If x is in the
interior of the padded cube and within relative distance R of p, every
nonzero hat is from its integer L-neighbourhood for L≥R+1. -/
theorem gridNeighborhood_partition {s R:ℝ} (hs:0<s) {M L:ℕ}
    {p:LatticeIndex d M} {x:X d} (hx:∀i,|x i|<s*(M:ℝ))
    (hR:‖x-gridCenter s p.1‖≤s*R) (hL:R+1≤(L:ℝ)):
    (∑q∈gridNeighborhood L p,tensorHat s q.1 x)=1:=by
  have H : (∑q:LatticeIndex d M,tensorHat s q.1 x)=1:=by
    change (∑q∈(gridBox d M).attach,tensorHat s q.1 x)=1
    rw [sum_attach (gridBox d M) (fun q=>tensorHat s q x)]
    exact gridBox_partition_interior hs hx
  have hactive:∀q:LatticeIndex d M,tensorHat s q.1 x≠0→ q∈gridNeighborhood L p:=by
    intro q hq
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    intro i
    have h1:=tensorHat_support_coordinate hs hq i
    have h2:|x i-s*(p.1 i:ℝ)|≤s*R:=(show |(x-gridCenter s p.1) i|≤‖x-gridCenter s p.1‖ from
      by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (x-gridCenter s p.1) i)).trans hR
    have H:=abs_sub (x i-s*(q.1 i:ℝ)) (x i-s*(p.1 i:ℝ))
    rw [show x i-s*(q.1 i:ℝ)-(x i-s*(p.1 i:ℝ))=s*((p.1 i:ℝ)-(q.1 i:ℝ)) by ring,
      abs_mul,abs_of_pos hs] at H
    have H':s*|(p.1 i:ℝ)-(q.1 i:ℝ)|≤s*(L:ℝ):=by
      nlinarith [mul_le_mul_of_nonneg_left hL hs.le]
    have HH:|(p.1 i:ℝ)-(q.1 i:ℝ)|≤(L:ℝ):=(mul_le_mul_left hs).mp H'
    exact_mod_cast HH
  rw [←H]
  apply sum_subset (subset_univ _)
  intro q _ hq
  exact not_not.mp (fun hh=>hq (hactive q hh))

/-- Choose maximum mass in the exact neighbour set (ties are arbitrary
but fixed). Every candidate within the prescribed radius has no larger
mass than the selected actual grid point. -/
def maxMassNeighbor {M:ℕ} (L:ℕ) (a:LatticeIndex d M→ℝ) (p:LatticeIndex d M):LatticeIndex d M :=
  Classical.choose ((gridNeighborhood L p).exists_max_image a ⟨p,gridNeighborhood_self L p⟩)

lemma maxMassNeighbor_mem {M:ℕ} (L:ℕ) (a:LatticeIndex d M→ℝ) (p:LatticeIndex d M):
    maxMassNeighbor L a p∈gridNeighborhood L p:=
  (Classical.choose_spec ((gridNeighborhood L p).exists_max_image a ⟨p,gridNeighborhood_self L p⟩)).1
lemma maxMassNeighbor_ge {M:ℕ} (L:ℕ) (a:LatticeIndex d M→ℝ) (p q:LatticeIndex d M)
    (hq:q∈gridNeighborhood L p):a q≤a (maxMassNeighbor L a p):=
  (Classical.choose_spec ((gridNeighborhood L p).exists_max_image a ⟨p,gridNeighborhood_self L p⟩)).2 q hq

/-- Source 80+128=208 coarse spatial comparison, with actual maximizing
choice rather than an assumed arbitrary high-mass reference. -/
theorem nearMaxMass_208 {M:ℕ} (a:LatticeIndex d M→ℝ) {q z:LatticeIndex d M}
    (hz:z∈gridNeighborhood 80 q):
    let w:=maxMassNeighbor 128 a z
    coordNeighbor 208 q.1 w.1∧a q≤a w := by
  let w:=maxMassNeighbor 128 a z
  have hqz:coordNeighbor 80 q.1 z.1:=(mem_filter.mp hz).2
  have hzw:coordNeighbor 128 z.1 w.1:=(mem_filter.mp (maxMassNeighbor_mem 128 a z)).2
  refine ⟨coordNeighbor_trans hqz hzw,?_⟩
  apply maxMassNeighbor_ge
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  intro i
  have H:=coordNeighbor_symm hqz i
  exact H.trans (by norm_num)

end
end R17
