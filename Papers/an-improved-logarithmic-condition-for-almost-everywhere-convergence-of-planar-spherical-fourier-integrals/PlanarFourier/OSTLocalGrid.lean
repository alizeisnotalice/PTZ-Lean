import PlanarFourier.OSTTreeFinite
namespace PlanarFourier.OST
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 2100000

instance : Countable Dyadic:=Function.Injective.countable (f:=fun I:Dyadic=>(I.scale,I.index)) (fun I J h=>by
  cases I;cases J;simpa using h)

def gridEmpty {ρ:TreeClass}(S:Finset (MultiTile ρ))(J:Dyadic):Prop:=
  ∀P∈S,¬P.time.cell⊆J.dilate 3
def localGridCell {ρ:TreeClass}(S:Finset (MultiTile ρ))(J:Dyadic):Prop:=
  gridEmpty S J∧¬gridEmpty S J.parent

lemma triple_of_subcell {I J:Dyadic}(h:I.cell⊆J.cell):I.dilate 3⊆J.dilate 3:=by
  have hs:=Dyadic.subset_bounds h
  have hL:=Dyadic.len_le_of_subset h
  have H(I:Dyadic):I.dilate 3=Ico (I.lo-I.len) (I.hi+I.len):=by
    unfold Dyadic.dilate Dyadic.center
    rw [I.hi_eq_lo_add]
    congr 1 <;> ring
  rw [H,H]
  intro x hx
  exact ⟨by linarith [hx.1,hs.1],by linarith [hx.2,hs.2]⟩

lemma gridEmpty_mono {ρ:TreeClass}{S:Finset (MultiTile ρ)}{I J:Dyadic}
    (h:I.cell⊆J.cell)(hJ:gridEmpty S J):gridEmpty S I:=
  fun P hP hsub=>hJ P hP (hsub.trans (triple_of_subcell h))
lemma gridEmpty_small {ρ:TreeClass}(S:Finset (MultiTile ρ))(J:Dyadic)
    (h:∀P∈S,3*J.len<P.time.len):gridEmpty S J:=by
  intro P hP hsub
  have h0:P.time.lo∈P.time.cell:=⟨le_rfl,P.time.lo_lt_hi⟩
  have H0:=hsub h0
  have H1:P.time.hi≤J.center+3*J.len/2:=by
    by_contra H
    let x:=max P.time.lo (J.center+3*J.len/2)
    have hx:x∈P.time.cell:=⟨le_max_left _ _,max_lt P.time.lo_lt_hi (lt_of_not_ge H)⟩
    have hx':x∈J.dilate 3:=hsub hx
    exact (not_lt_of_ge (le_max_right ..)) hx'.2
  have H0':J.center-3*J.len/2≤P.time.lo:=H0.1
  rw [P.time.hi_eq_lo_add] at H1
  linarith [h P hP,H0']

lemma exists_small_gridEmpty {ρ:TreeClass}(S:Finset (MultiTile ρ))(x:ℝ):
    ∃J:Dyadic,x∈J.cell∧gridEmpty S J:=by
  by_cases hS:S.Nonempty
  · obtain ⟨P,hP,hmin⟩:=Finset.exists_min_image S (fun P=>P.time.len) hS
    have hp:0<P.time.len/3:=div_pos P.time.len_pos (by norm_num)
    have ht:Tendsto (fun n:ℕ=>(1/2:ℝ)^n) atTop (𝓝 0):=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨n,hn⟩:∃n:ℕ,(1/2:ℝ)^n<P.time.len/3:=(ht.eventually_lt_const hp).exists
    let J:=Dyadic.cellAt (-(n:ℤ)) x
    have hJ:J.len<P.time.len/3:=by simpa [J,Dyadic.cellAt,Dyadic.len,zpow_neg,zpow_natCast,inv_pow] using hn
    exact ⟨J,Dyadic.mem_cellAt _ x,gridEmpty_small S J (fun Q hQ=>
      (by linarith:3*J.len<P.time.len).trans_le (hmin Q hQ))⟩
  · exact ⟨Dyadic.cellAt 0 x,Dyadic.mem_cellAt 0 x,fun P hP=>False.elim (hS ⟨P,hP⟩)⟩

lemma localAncestor_len (I:Dyadic)(n:ℕ):(I.ancestor n).len=I.len*(2:ℝ)^n:=by
  induction n with
  | zero=>simp
  | succ n ih=>rw [Dyadic.ancestor_succ,Dyadic.len_parent,ih,pow_succ];ring
lemma increasing_triple_covers {I:Dyadic}{x:ℝ}(hx:x∈I.cell)(a b:ℝ):
    ∃n:ℕ,Icc a b⊆(I.ancestor n).dilate 3:=by
  let K:=1+|x-a|+|x-b|
  have ht:Tendsto (fun n:ℕ=>I.len*(2:ℝ)^n) atTop atTop:=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num:1<(2:ℝ))).const_mul_atTop I.len_pos
  obtain ⟨n,hn⟩:∃n:ℕ,K<I.len*(2:ℝ)^n:=(ht.eventually_gt_atTop K).exists
  let J:=I.ancestor n
  have hJ:K<J.len:=by rw [localAncestor_len];exact hn
  change 1+|x-a|+|x-b|<J.len at hJ
  have hxJ:x∈J.cell:=I.subset_ancestor n hx
  refine ⟨n,?_⟩
  intro y hy
  have hxy:|x-y|≤|x-a|+|x-b|:=by
    apply abs_le.mpr
    constructor
    · linarith [le_abs_self (x-b),neg_abs_le (x-b),hy.2,abs_nonneg (x-a)]
    · linarith [le_abs_self (x-a),hy.1,abs_nonneg (x-b)]
  change J.center-3*J.len/2≤y∧y<J.center+3*J.len/2
  have H0:=hxJ.1
  have H1:=hxJ.2
  rw [J.hi_eq_lo_add] at H1
  unfold Dyadic.center
  constructor <;> linarith [(abs_le.mp hxy).1,(abs_le.mp hxy).2]

lemma localGrid_cover_point {ρ:TreeClass}{S:Finset (MultiTile ρ)}(hS:S.Nonempty)(x:ℝ):
    ∃J:Dyadic,x∈J.cell∧localGridCell S J:=by
  obtain ⟨I,hxI,hI⟩:=exists_small_gridEmpty S x
  obtain ⟨P,hP⟩:=hS
  obtain ⟨n,hn⟩:=increasing_triple_covers hxI P.time.lo P.time.hi
  have hL:∃n:ℕ,¬gridEmpty S (I.ancestor n):=⟨n,fun h=>h P hP (Ico_subset_Icc_self.trans hn)⟩
  let k:=Nat.find hL
  have hk:¬gridEmpty S (I.ancestor k):=Nat.find_spec hL
  have hk0:0<k:=by
    by_contra hh
    have H:k=0:=by omega
    exact hk (by simpa [H] using hI)
  let J:=I.ancestor (k-1)
  have he:gridEmpty S J:=by
    by_contra H
    have B:=Nat.find_min' hL H
    change k≤k-1 at B
    omega
  have hb:¬gridEmpty S J.parent:=by
    unfold J;rw [←Dyadic.ancestor_succ,Nat.sub_add_cancel hk0];exact hk
  exact ⟨J,I.subset_ancestor (k-1) hxI,he,hb⟩

lemma localGrid_disjoint {ρ:TreeClass}{S:Finset (MultiTile ρ)}{I J:Dyadic}
    (hI:localGridCell S I)(hJ:localGridCell S J)(hne:I≠J):Disjoint I.cell J.cell:=by
  have hparent {U V:Dyadic}(h:U.cell⊆V.cell)(he:U≠V):U.parent.cell⊆V.cell:=by
    have hs:=Dyadic.scale_le_of_subset h
    have hlt:U.scale<V.scale:=lt_of_le_of_ne hs (by
      intro hscale;apply he
      by_contra hneq
      obtain ⟨x,hx⟩:=U.cell_nonempty
      exact Set.disjoint_left.mp (Dyadic.same_scale_disjoint hscale hneq) hx (h hx))
    have hp:U.parent.scale≤V.scale:=by change U.scale+1≤V.scale;omega
    obtain ⟨x,hx⟩:=U.cell_nonempty
    exact Dyadic.subset_of_nondisjoint_scale_le hp ⟨x,U.subset_parent hx,h hx⟩
  rcases Dyadic.nested_or_disjoint I J with h|h|h
  · exact False.elim (hI.2 (gridEmpty_mono (hparent h hne) hJ.1))
  · exact False.elim (hJ.2 (gridEmpty_mono (hparent h (Ne.symm hne)) hI.1))
  · exact h

lemma localGrid_cover {ρ:TreeClass}{S:Finset (MultiTile ρ)}(hS:S.Nonempty):
    (⋃J:{J:Dyadic//localGridCell S J},J.1.cell)=univ:=by
  ext x
  simp only [mem_iUnion,mem_univ,iff_true]
  obtain ⟨J,hx,hJ⟩:=localGrid_cover_point hS x
  exact ⟨⟨J,hJ⟩,hx⟩
lemma localGrid_pairwise {ρ:TreeClass}{S:Finset (MultiTile ρ)}:
    Pairwise (fun I J:{J:Dyadic//localGridCell S J}=>Disjoint I.1.cell J.1.cell):=
  fun I J h=>localGrid_disjoint I.2 J.2 (fun h'=>h (Subtype.ext h'))

lemma localGrid_witness {ρ:TreeClass}{S:Finset (MultiTile ρ)}{J:Dyadic}(hJ:localGridCell S J):
    ∃P∈S,P.time.cell⊆J.parent.dilate 3:=by
  have H:=hJ.2
  unfold gridEmpty at H
  push_neg at H
  exact H

/-- The maximality witness puts every local cell near the actual tree top,
with uniform control at all sizes. -/
lemma localGrid_near_top {ρ:TreeClass}{S:Finset (MultiTile ρ)}{J:Dyadic}{T:TreeTop}
    (hJ:localGridCell S J)(hT:∀P∈S,treeMember P T):
    J.cell⊆T.time.dilate (1+10*J.len/T.len):=by
  obtain ⟨P,hP,hsub⟩:=localGrid_witness hJ
  obtain ⟨z,hz⟩:=P.time.cell_nonempty
  have hzT: z∈T.time.cell:=(hT P hP).1 hz
  have hzJ:z∈J.parent.dilate 3:=hsub hz
  have hP:J.parent.len=2*J.len:=J.len_parent
  intro x hx
  have hxJ:x∈J.parent.cell:=J.subset_parent hx
  change T.time.center-(1+10*J.len/T.len)*T.time.len/2≤x∧
    x<T.time.center+(1+10*J.len/T.len)*T.time.len/2
  have hTlen:T.len=T.time.len:=rfl
  rw [hTlen] at *
  have hJ1:|x-z|≤4*J.len:=by
    rw [abs_le]
    change J.parent.center-3*J.parent.len/2≤z∧z<J.parent.center+3*J.parent.len/2 at hzJ
    change J.parent.lo≤x∧x<J.parent.hi at hxJ
    rw [J.parent.hi_eq_lo_add] at hxJ
    unfold Dyadic.center at hzJ
    constructor <;> linarith [hzJ.1,hzJ.2,hxJ.1,hxJ.2,hP]
  rw [show (1+10*J.len/T.time.len)*T.time.len/2=T.time.len/2+5*J.len from by field_simp [T.time.len_ne_zero];ring]
  change T.time.lo≤z∧z<T.time.hi at hzT
  rw [T.time.hi_eq_lo_add] at hzT
  unfold Dyadic.center
  constructor <;> linarith [(abs_le.mp hJ1).1,(abs_le.mp hJ1).2,hzT.1,hzT.2,J.len_pos]

/-- Small tiles cannot be trapped in a triple local cell.  Consequently
any point of J is sufficiently far from their center. -/
lemma localGrid_small_distance {ρ:TreeClass}{S:Finset (MultiTile ρ)}{J:Dyadic}
    (hJ:localGridCell S J){P:MultiTile ρ}(hP:P∈S)(hL:P.time.len≤J.len)
    {x:ℝ}(hx:x∈J.cell):J.len/2≤|x-P.time.center|:=by
  by_contra hn
  have h:=abs_lt.mp (lt_of_not_ge hn)
  apply hJ.1 P hP
  intro y hy
  have hyc:|y-P.time.center|≤P.time.len/2:=by
    change P.time.lo≤y∧y<P.time.hi at hy
    rw [P.time.hi_eq_lo_add] at hy
    unfold Dyadic.center
    exact abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩
  change J.center-3*J.len/2≤y∧y<J.center+3*J.len/2
  change J.lo≤x∧x<J.hi at hx
  rw [J.hi_eq_lo_add] at hx
  unfold Dyadic.center
  constructor <;> linarith [h.1,h.2,hx.1,hx.2,(abs_le.mp hyc).1,(abs_le.mp hyc).2]

end
end PlanarFourier.OST
