import R210.ActualUpperEdges
import R210.ActualArcOverlap
namespace R210.Actual
open MeasureTheory Set Filter Finset Metric Complex
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2400000

lemma apothem_large {N:ℕ} (hN:128≤N):98/100≤apothem N:=by
  unfold apothem
  have H:=halfAngle_small hN
  have H0:0≤Real.pi/(N:ℝ):=by positivity
  have G:=Real.one_sub_sq_div_two_le_cos (x:=Real.pi/(N:ℝ))
  nlinarith [mul_nonneg H0 (show 0≤1/32-Real.pi/(N:ℝ) by linarith)]

lemma apothem_deficit {N:ℕ} (hN:128≤N) {δ:ℝ} (hδ:1/(N:ℝ)≤δ):0≤1-apothem N^2∧1-apothem N^2≤16*δ^2:=by
  have hA:0<apothem N:=apothem_pos (by omega)
  have hA1:=apothem_le_one N
  have hP:0≤Real.pi/(N:ℝ):=by positivity
  have hS:0≤Real.sin (Real.pi/(N:ℝ)):=Real.sin_nonneg_of_nonneg_of_le_pi hP (by linarith [halfAngle_small hN,Real.pi_gt_three])
  have hs:=Real.sin_le hP
  have hn:0<(N:ℝ):=by exact_mod_cast (by omega:0<N)
  have H:Real.pi/(N:ℝ)≤4*δ:=by calc
    _≤4/(N:ℝ):=div_le_div_of_nonneg_right Real.pi_lt_four.le hn.le
    _=4*(1/(N:ℝ)):=by ring
    _≤_:=by linarith
  have H2:=pow_le_pow_left₀ hS (hs.trans H) 2
  constructor
  · nlinarith
  · unfold apothem;nlinarith [Real.sin_sq_add_cos_sq (Real.pi/(N:ℝ))]

lemma boundary_support_geometry {j:ℕ} {ξ:Plane} (hd:coarseH j≤1/128)
    (h:boundaryFn j ξ≠0) (hy:1/4<ξ 1):
    |ξ 0|≤98/100∧0≤ξ 1∧‖ξ‖≤2∧|ξ 1-R210.upperArc (ξ 0)|≤68*(coarseH j)^2:=by
  have hδ:=coarseH_pos j
  have hδsq:=pow_le_pow_left₀ hδ.le hd 2
  obtain ⟨hL,hU⟩:=boundaryProfile_support h
  have hL':-(coarseH j)^2<radialDeficit ξ:=by
    have K: -1*(coarseH j)^2<radialDeficit ξ:=(lt_div_iff₀ (sq_pos_of_pos hδ)).mp hL
    linarith
  have hU':radialDeficit ξ<17*(coarseH j)^2:=(div_lt_iff₀ (sq_pos_of_pos hδ)).mp hU
  have hY:(1/4:ℝ)^2<(ξ 1)^2:=pow_lt_pow_left₀ hy (by norm_num) (by norm_num)
  have hx:|ξ 0|≤98/100:=by
    by_contra! hh
    have hX:=pow_lt_pow_left₀ hh (by norm_num:0≤(98/100:ℝ)) (by norm_num:2≠0)
    unfold radialDeficit at hL'
    nlinarith [sq_abs (ξ 0)]
  have hnorm:‖ξ‖≤2:=by rw [radialDeficit_norm] at hL';nlinarith [norm_nonneg ξ]
  have hRoot:0≤1-(ξ 0)^2:=by
    have HX:=pow_le_pow_left₀ (abs_nonneg (ξ 0)) hx 2
    rw [sq_abs] at HX;linarith
  have hR:=Real.sq_sqrt hRoot
  let t:=R210.upperArc (ξ 0)
  have ht:0≤t:=Real.sqrt_nonneg _
  have E:(ξ 1-t)*(ξ 1+t)= -(radialDeficit ξ):=by
    unfold radialDeficit t R210.upperArc;linear_combination -hR
  have hA:|(ξ 1-t)*(ξ 1+t)|≤17*(coarseH j)^2:=by
    rw [E,abs_neg];exact abs_le.mpr ⟨by linarith [sq_nonneg (coarseH j)],hU'.le⟩
  rw [abs_mul,abs_of_nonneg (by linarith:0≤ξ 1+t)] at hA
  have hA':|ξ 1-t| * (1/4:ℝ)≤17*(coarseH j)^2:=(mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)).trans hA
  exact ⟨hx,by linarith,hnorm,by linarith⟩

lemma upperEdge_width {N:ℕ} (hN:128≤N) {α:ℝ} {j:ℤ} (hj:j∈upperEdges N α)
    {δ:ℝ} (hd1:1/(N:ℝ)≤δ) (hd2:δ≤2/(N:ℝ)):
    2*Real.sin (1/16)*δ≤edgeRight N α j-edgeLeft N α j∧edgeRight N α j-edgeLeft N α j≤8*δ:=by
  have hn:0<(N:ℝ):=by exact_mod_cast (by omega:0<N)
  have hP:0≤Real.pi/(N:ℝ):=by positivity
  have hS:2/(N:ℝ)≤Real.sin (Real.pi/(N:ℝ)):=by
    have H:=Real.mul_le_sin hP (by linarith [halfAngle_small hN,Real.pi_gt_three])
    have E:2/Real.pi*(Real.pi/(N:ℝ))=2/(N:ℝ):=by field_simp [Real.pi_ne_zero]
    rwa [E] at H
  have Hθ:=upperEdge_sin_lower hN hj
  have Hsin:=Real.sin_pos_of_pos_of_lt_pi (by norm_num:0<(1/16:ℝ)) (by linarith [Real.pi_gt_three])
  have hδ:0≤δ:=(div_nonneg (by norm_num) hn.le).trans hd1
  rw [edge_length]
  constructor
  · exact mul_le_mul (mul_le_mul_of_nonneg_left Hθ (by norm_num)) (hd2.trans hS) hδ (by linarith [Hθ])
  · have H:=mul_le_mul (mul_le_mul_of_nonneg_left (Real.sin_le_one (normalAngle N α j)) (by norm_num:0≤(2:ℝ))) (Real.sin_le hP) (by linarith [hS]) (by norm_num)
    have hp:Real.pi/(N:ℝ)≤4*δ:=by calc
      _≤4/(N:ℝ):=div_le_div_of_nonneg_right Real.pi_lt_four.le hn.le
      _=4*(1/(N:ℝ)):=by ring
      _≤_:=by linarith
    linarith

lemma upperEdge_range {N:ℕ} (hN:128≤N) {α:ℝ} {j:ℤ} (hj:j∈upperEdges N α):
    -1<edgeLeft N α j∧edgeRight N α j<1:=by
  have H:=upperEdge_angles hN hj
  have hp:0≤Real.pi/(N:ℝ):=by positivity
  unfold edgeLeft edgeRight
  rw [vertex_previous]
  change -1<Real.cos (normalAngle N α j+Real.pi/(N:ℝ))∧Real.cos (normalAngle N α j-Real.pi/(N:ℝ))<1
  have H1:=Real.strictAntiOn_cos (show normalAngle N α j+Real.pi/(N:ℝ)∈Set.Icc 0 Real.pi from ⟨by linarith [H.1],H.2.le⟩)
      (show Real.pi∈Set.Icc 0 Real.pi from ⟨Real.pi_pos.le,le_rfl⟩) H.2
  have H2:=Real.strictAntiOn_cos (show (0:ℝ)∈Set.Icc 0 Real.pi from ⟨le_rfl,Real.pi_pos.le⟩)
      (show normalAngle N α j-Real.pi/(N:ℝ)∈Set.Icc 0 Real.pi from ⟨H.1.le,by linarith [H.2]⟩) H.1
  simpa using And.intro H1 H2

def edgeArcCell (N:ℕ) (α:ℝ) (J:ℕ) (j:ℤ):Set Plane:=
  {ξ| ξ 0∈Set.Icc (edgeLeft N α j) (edgeRight N α j)∧1/4<ξ 1∧boundaryFn J ξ≠0}

def edgeCount (N:ℕ) (α:ℝ):ℕ:=(upperEdges N α).card-1

lemma edgeCount_eq {N:ℕ} (hN:128≤N) (α:ℝ):edgeCount N α+1=(upperEdges N α).card:=by
  unfold edgeCount
  have H:=Finset.card_pos.mpr (upperEdges_nonempty hN α)
  omega

def edgeNumber {N:ℕ} (hN:128≤N) (α:ℝ) (i:Fin (edgeCount N α+1)):ℤ:=
  ((upperEdges N α).orderIsoOfFin (edgeCount_eq hN α).symm i).val

lemma edgeNumber_mem {N:ℕ} (hN:128≤N) (α:ℝ) (i:Fin (edgeCount N α+1)):
    edgeNumber hN α i∈upperEdges N α:=((upperEdges N α).orderIsoOfFin (edgeCount_eq hN α).symm i).property

lemma edgeNumber_strictMono {N:ℕ} (hN:128≤N) (α:ℝ):StrictMono (edgeNumber hN α):=by
  intro i j hij
  exact ((upperEdges N α).orderIsoOfFin (edgeCount_eq hN α).symm).strictMono hij

lemma edgeNumber_surj {N:ℕ} (hN:128≤N) (α:ℝ) (j:ℤ) (hj:j∈upperEdges N α):
    ∃ i:Fin (edgeCount N α+1),edgeNumber hN α i=j:=by
  obtain ⟨i,hi⟩:=((upperEdges N α).orderIsoOfFin (edgeCount_eq hN α).symm).surjective ⟨j,hj⟩
  exact ⟨i,congrArg Subtype.val hi⟩

def edgeAngle {N:ℕ} (hN:128≤N) (α:ℝ) (i:ℕ):ℝ:=
  normalAngle N α (edgeNumber hN α ⟨min i (edgeCount N α),by omega⟩)

lemma edgeAngle_fin {N:ℕ} (hN:128≤N) (α:ℝ) (i:Fin (edgeCount N α+1)):
    edgeAngle hN α i=normalAngle N α (edgeNumber hN α i):=by
  unfold edgeAngle
  congr 2
  apply Fin.ext
  dsimp
  exact min_eq_left (by omega)

lemma edgeAngle_monotone {N:ℕ} (hN:128≤N) (α:ℝ):Monotone (edgeAngle hN α):=by
  intro i j hij
  have H : min i (edgeCount N α) ≤ min j (edgeCount N α) := min_le_min_right _ hij
  have H':(edgeNumber hN α ⟨min i (edgeCount N α),by omega⟩:ℝ)≤edgeNumber hN α ⟨min j (edgeCount N α),by omega⟩:=by
    exact_mod_cast (edgeNumber_strictMono hN α).monotone (show (⟨min i (edgeCount N α),by omega⟩:Fin (edgeCount N α+1))≤(⟨min j (edgeCount N α),by omega⟩:Fin (edgeCount N α+1)) from H)
  unfold edgeAngle normalAngle
  exact add_le_add_left (mul_le_mul_of_nonneg_left H' (angleStep_pos (by omega:0<N)).le) _

lemma edgeAngle_range {N:ℕ} (hN:128≤N) (α:ℝ) (i:ℕ):edgeAngle hN α i∈Icc (0:ℝ) (2*Real.pi):=by
  have H:=(upperEdges_iff (by omega:0<N) α _).mp (edgeNumber_mem hN α ⟨min i (edgeCount N α),by omega⟩)
  unfold edgeAngle
  exact ⟨by linarith [H.1],by linarith [H.2,Real.pi_pos]⟩

def actualEdgeCells {N:ℕ} (hN:128≤N) (α:ℝ) (J:ℕ) (hδ:coarseH J≤1/128)
    (hd1:1/(N:ℝ)≤coarseH J) (hd2:coarseH J≤2/(N:ℝ)):
    ArcCells (edgeCount N α+1) (coarseH J) (2*Real.sin (1/16)) 8 68 where
  left i:=edgeLeft N α (edgeNumber hN α i)
  right i:=edgeRight N α (edgeNumber hN α i)
  hWidth i:=(upperEdge_width hN (edgeNumber_mem hN α i) hd1 hd2).1
  hWidth' i:=(upperEdge_width hN (edgeNumber_mem hN α i) hd1 hd2).2
  hDisjoint i j hij:=by
    rcases lt_or_gt_of_ne hij with h|h
    · exact Or.inr (upperEdge_disjoint hN (edgeNumber_mem hN α i) (edgeNumber_mem hN α j) ((edgeNumber_strictMono hN α) h))
    · exact Or.inl (upperEdge_disjoint hN (edgeNumber_mem hN α j) (edgeNumber_mem hN α i) ((edgeNumber_strictMono hN α) h))
  hLeft i:=(upperEdge_range hN (edgeNumber_mem hN α i)).1
  hRight i:=(upperEdge_range hN (edgeNumber_mem hN α i)).2
  cell i:=edgeArcCell N α J (edgeNumber hN α i)
  hCell i ξ h:=⟨h.1,(boundary_support_geometry hδ h.2.2 h.2.1).2.2.2⟩

end
end R210.Actual
