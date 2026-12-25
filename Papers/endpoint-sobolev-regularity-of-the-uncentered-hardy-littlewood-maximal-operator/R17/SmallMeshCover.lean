import R17.ActualForwardWeights

namespace R17
open Finset Real Metric Set MeasureTheory
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2600000
variable {d M:ℕ} [Nonempty (Fin d)]

abbrev Subcell (d:ℕ):=Fin d→Fin (d+1)

def subcellCenter (s:ℝ) (p:LatticeIndex d M) (j:Subcell d):X d:=
  fun i=>gridCenter s p.1 i+(s/(d:ℝ))*((j i).val:ℝ)

lemma subcellCenter_near {s:ℝ} (hs:0<s) (hd:0<d) (p:LatticeIndex d M) (j:Subcell d) (i:Fin d):
    |subcellCenter s p j i-gridCenter s p.1 i|≤s:=by
  unfold subcellCenter
  rw [add_sub_cancel_left,abs_of_nonneg (by positivity)]
  have hj:(j i).val≤d:=Nat.le_of_lt_succ (j i).isLt
  have Hd:0<(d:ℝ):=by exact_mod_cast hd
  have Hj:((j i).val:ℝ)≤(d:ℝ):=by exact_mod_cast hj
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ Hd).mpr
  exact mul_le_mul_of_nonneg_left Hj hs.le

/-- Every point in the honest padded interior is covered by a ball of
radius one mesh scale centred at a finite subcell of a coarse cube.
The number of subcells per coarse cell is (d+1)^d; this avoids any
dimension-dependent receiver radius in the angular comparison. -/
theorem smallMeshCover_exists {s:ℝ} (hs:0<s) (hd:0<d) (x:X d)
    (hx:∀i,|x i|<s*(M:ℝ)):
    ∃p:LatticeIndex d M,∃j:Subcell d,
      x∈closedBall (subcellCenter s p j) s∧∀i,|x i-gridCenter s p.1 i|≤s:=by
  let p₀:Fin d→ℤ:=fun i=>⌊x i/s⌋
  have hp:p₀∈gridBox d M:=by
    rw [gridBox_mem]
    intro i
    have H:|x i/s|<(M:ℝ):=by rw [abs_div,abs_of_pos hs,div_lt_iff₀ hs];simpa [mul_comm] using hx i
    have HH:=abs_lt.mp H
    constructor
    · change -(M:ℤ)≤⌊x i/s⌋
      rw [Int.le_floor]
      exact_mod_cast HH.1.le
    · change ⌊x i/s⌋≤(M:ℤ)
      have Hf:=Int.floor_le (x i/s)
      have HH':((⌊x i/s⌋:ℤ):ℝ)≤(M:ℝ):=Hf.trans HH.2.le
      exact_mod_cast HH'
  let p:LatticeIndex d M:=⟨p₀,hp⟩
  let t:=fun i:Fin d=>x i/s-(p₀ i:ℝ)
  have ht:∀i,0≤t i∧t i<1:=fun i=>⟨sub_nonneg.mpr (Int.floor_le _),by unfold t p₀;linarith [Int.lt_floor_add_one (x i/s)]⟩
  have Hd:0<(d:ℝ):=by exact_mod_cast hd
  let J:=fun i:Fin d=>⌊(d:ℝ)*t i⌋
  have hJ:∀i,0≤J i∧J i<(d:ℤ):=by
    intro i
    refine ⟨Int.floor_nonneg.mpr (mul_nonneg Hd.le (ht i).1),?_⟩
    rw [Int.floor_lt]
    simpa using mul_lt_mul_of_pos_left (ht i).2 Hd
  let j:Subcell d:=fun i=>⟨(J i).toNat,by have H:=hJ i;omega⟩
  have hjcast:∀i,((j i).val:ℝ)=(J i:ℝ):=by
    intro i
    exact_mod_cast Int.toNat_of_nonneg (hJ i).1
  have Hc:∀i,|x i-subcellCenter s p j i|≤s/(d:ℝ):=by
    intro i
    have He:x i-subcellCenter s p j i=(s/(d:ℝ))*((d:ℝ)*t i-(J i:ℝ)):=by
      unfold subcellCenter gridCenter t
      change x i-(s*(p₀ i:ℝ)+s/(d:ℝ)*((j i).val:ℝ))=_
      rw [hjcast]
      field_simp [hs.ne',Hd.ne']
      ring
    rw [He,abs_mul,abs_of_pos (div_pos hs Hd)]
    have HH:|(d:ℝ)*t i-(J i:ℝ)|≤1:=by
      have H1:=Int.floor_le ((d:ℝ)*t i)
      have H2:=Int.lt_floor_add_one ((d:ℝ)*t i)
      change (J i:ℝ)≤(d:ℝ)*t i at H1
      change (d:ℝ)*t i<(J i:ℝ)+1 at H2
      exact abs_le.mpr ⟨by linarith [H1],by linarith [H2]⟩
    simpa only [mul_one] using mul_le_mul_of_nonneg_left HH (div_nonneg hs.le Hd.le)
  refine ⟨p,j,?_,?_⟩
  · rw [mem_closedBall,dist_eq_norm]
    refine (euclidean_norm_le_coord_sum _).trans ?_
    have H:=sum_le_sum (s:=univ) (fun i:Fin d=>fun _=>Hc i)
    refine H.trans_eq ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp [Hd.ne']
  · intro i
    have he:x i-gridCenter s p.1 i=s*t i:=by unfold gridCenter t;change x i-s*(p₀ i:ℝ)=s*(x i/s-(p₀ i:ℝ));field_simp [hs.ne'] <;> ring
    rw [he,abs_mul,abs_of_pos hs,abs_of_nonneg (ht i).1]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (ht i).2.le hs.le

/-- The literal finite local hat partition based on a coordinate
neighborhood, so all covering subcells have the same coarse
neighborhood regardless of ambient dimension. -/
theorem gridNeighborhood_partition_coord {s:ℝ} (hs:0<s)
    {p:LatticeIndex d M} {x:X d} {R:ℝ} {L:ℕ}
    (hx:∀i,|x i|<s*(M:ℝ)) (hR:∀i,|x i-gridCenter s p.1 i|≤s*R)
    (hL:R+1≤(L:ℝ)):
    (∑q∈gridNeighborhood L p,tensorHat s q.1 x)=1:=by
  have H:=subtype_hat_partition hs hx
  rw [←H]
  apply sum_subset (subset_univ _)
  intro z hz hnot
  by_contra Hnz
  apply hnot
  apply Finset.mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  intro i
  have H1:=tensorHat_support_coordinate hs Hnz i
  have H2:=abs_sub_le (gridCenter s p.1 i) (x i) (gridCenter s z.1 i)
  rw [abs_sub_comm (gridCenter s p.1 i) (x i)] at H2
  change |x i-gridCenter s z.1 i|<s at H1
  have Hb:|gridCenter s p.1 i-gridCenter s z.1 i|≤s*(L:ℝ):=by
    refine H2.trans ((add_le_add (hR i) H1.le).trans ?_)
    calc
      s*R+s=s*(R+1):=by ring
      _≤s*(L:ℝ):=mul_le_mul_of_nonneg_left hL hs.le
  unfold gridCenter at Hb
  rw [←mul_sub,abs_mul,abs_of_pos hs] at Hb
  have Hb':|(p.1 i:ℝ)-(z.1 i:ℝ)|≤(L:ℝ):=(mul_le_mul_left hs).mp Hb
  exact_mod_cast Hb'

end
end R17
