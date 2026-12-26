import R339.CSWZTranslateCollision
import R339.CSWZKatzTaoThinning
namespace R339.CSWZ
open R339.Actual Set Finset MeasureTheory Metric Filter
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4500000

abbrev ShiftGrid (d J:ℕ):=Fin d→Fin (2^J)
def shiftPoint {d J:ℕ}(z:ShiftGrid d J):Param d:=gridCenter (dyScale J) (fun i=>(z i).val)
lemma shiftPoint_injective {d J:ℕ}:Function.Injective (shiftPoint (d:=d) (J:=J)):=by
  intro x y h
  have H:=gridCenter_injective (dyScale_pos J) h
  funext i
  apply Fin.ext
  exact_mod_cast congrFun H i
lemma shiftPoint_half {d J:ℕ}(z:ShiftGrid d J)(i:Fin d):0≤shiftPoint z i∧shiftPoint z i<1:=by
  have h:(z i).val<2^J:=(z i).isLt
  have hR:((z i).val:ℝ)<(2:ℝ)^J:=by exact_mod_cast h
  change 0≤(z i).val*dyScale J∧(z i).val*dyScale J<1
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (dyScale_pos J).le,?_⟩
  have H:=mul_lt_mul_of_pos_right hR (dyScale_pos J)
  have he:(2:ℝ)^J*dyScale J=1:=by unfold dyScale;rw [inv_pow,mul_inv_cancel₀ (by positivity)]
  rwa [he] at H
lemma shiftGrid_card (d J:ℕ):Fintype.card (ShiftGrid d J)=(2^J)^d:=by simp [ShiftGrid,Fintype.card_fun]
lemma translatePoint_dist {d:ℕ}(p w y:Param d):dist w (y-p)=dist (p+w) y:=by
  rw [dist_eq_norm,dist_eq_norm,sub_sub_eq_add_sub,add_comm]
lemma translatePoint_dist_source {d:ℕ}(p w y:Param d):dist p (y-w)=dist (p+w) y:=by
  rw [dist_eq_norm,dist_eq_norm,sub_sub_eq_add_sub]

def occupancy {d J:ℕ}(P:Finset (Param d))(r:ℝ)(u:Lattice d)(z:ShiftGrid d J):ℕ:=
  (P.filter fun p=>p+shiftPoint z∈gridCell r u).card
lemma occupancy_KT_bound {d J i:ℕ}(hi:i≤J){P:Finset (Param d)}(hPg:GridPoints (dyScale J) P)
    {t C:ℝ}(hKT:LiteralGridKatzTao (dyScale J) t C J P)(z:ShiftGrid d J)(u:Lattice d):
    (occupancy P (dyScale i) u z:ℝ)≤(5:ℝ)^d*C*(dyScale i/dyScale J)^t:=by
  let r:=dyScale i
  let δ:=dyScale J
  let v:=gridIndex r (gridCenter r u-shiftPoint z)
  let V:=gridNeighbors 2 v
  have hr:=dyScale_pos i
  have hSub:P.filter (fun p=>p+shiftPoint z∈gridCell r u)⊆V.biUnion (fun q=>P.filter fun p=>p∈gridCell r q):=by
    intro p hp
    obtain ⟨hpP,hpC⟩:=Finset.mem_filter.mp hp
    have H:dist p (gridCenter r u-shiftPoint z)≤(1:ℕ)*r:=by
      rw [translatePoint_dist_source]
      simpa using grid_dist_center hr hpC
    have hN:gridIndex r p∈V:=gridNeighbors_mem (fun l=>by simpa using gridIndex_near hr _ _ 1 H l)
    exact Finset.mem_biUnion.mpr ⟨_,hN,Finset.mem_filter.mpr ⟨hpP,(gridCell_iff hr _ _).mpr rfl⟩⟩
  have hCard:(P.filter fun p=>p+shiftPoint z∈gridCell r u).card≤∑q∈V,(P.filter fun p=>p∈gridCell r q).card:=(Finset.card_le_card hSub).trans Finset.card_biUnion_le
  have hOne:∀q∈V,((P.filter fun p=>p∈gridCell r q).card:ℝ)≤C*(r/δ)^t:=by
    intro q hq
    have H:=hKT i hi q
    rwa [gridPoint_card (dyScale_pos J) (gridPoint_subset hPg (Finset.filter_subset _ _))] at H
  change _≤_
  calc
    _≤∑q∈V,((P.filter fun p=>p∈gridCell r q).card:ℝ):=by exact_mod_cast hCard
    _≤∑q∈V,C*(r/δ)^t:=Finset.sum_le_sum hOne
    _=(V.card:ℝ)*(C*(r/δ)^t):=by simp [nsmul_eq_mul]
    _=_:=by
      rw [show V.card=5^d from gridNeighbors_card (by norm_num:0≤(2:ℤ)) v]
      push_cast
      ring

lemma shift_count_bound {d J i:ℕ}(hi:i≤J)(p:Param d)(u:Lattice d):
    (Finset.univ.filter (fun z:ShiftGrid d J=>p+shiftPoint z∈gridCell (dyScale i) u)).card≤(5:ℕ)^d*(2^(J-i))^d:=by
  let r:=dyScale i
  let δ:=dyScale J
  let L:ℕ:=2^(J-i)
  let v:=gridIndex δ (gridCenter r u-p)
  let F:=Finset.univ.filter (fun z:ShiftGrid d J=>p+shiftPoint z∈gridCell r u)
  let g:=fun z:ShiftGrid d J=>gridIndex δ (shiftPoint z)
  have hδ:=dyScale_pos J
  have hg:Function.Injective g:=fun x y h=>by
    have H: (fun i:Fin d=>((x i).val:ℤ))=(fun i:Fin d=>((y i).val:ℤ)):=by
      unfold g shiftPoint at h
      change gridIndex (dyScale J) (gridCenter (dyScale J) (fun i=>((x i).val:ℤ)))=gridIndex (dyScale J) (gridCenter (dyScale J) (fun i=>((y i).val:ℤ))) at h
      rwa [R339.Frostman.gridIndex_center hδ,R339.Frostman.gridIndex_center hδ] at h
    funext i
    apply Fin.ext
    exact_mod_cast congrFun H i
  have hSub:F.image g⊆gridNeighbors ((L:ℤ)+1) v:=by
    intro w hw
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hw
    have hzC: p+shiftPoint z∈gridCell r u:=(Finset.mem_filter.mp hz).2
    have H:dist (shiftPoint z) (gridCenter r u-p)≤(L:ℝ)*δ:=by
      rw [translatePoint_dist,show (L:ℝ)*δ=r by dsimp [L,δ,r];push_cast;exact (dyScale_ratio hi).symm]
      exact grid_dist_center (dyScale_pos i) hzC
    exact gridNeighbors_mem (gridIndex_near hδ _ _ L H)
  change F.card≤_
  rw [←Finset.card_image_of_injective _ hg]
  refine (Finset.card_le_card hSub).trans ?_
  rw [gridNeighbors_card (by positivity) v]
  have hL:1≤L:=Nat.one_le_iff_ne_zero.mpr (by dsimp [L];positivity)
  have hCard: (2*((L:ℤ)+1)+1).toNat≤5*L:=by omega
  rw [←Nat.mul_pow]
  exact Nat.pow_le_pow_left hCard _

lemma occupancy_mean_bound {d J i:ℕ}(hi:i≤J)(P:Finset (Param d))(u:Lattice d):
    ∑z:ShiftGrid d J,(occupancy P (dyScale i) u z:ℝ)≤
      (Fintype.card (ShiftGrid d J):ℝ)*(5:ℝ)^d*(P.card:ℝ)*(dyScale i)^d:=by
  have H:∀z:ShiftGrid d J,(occupancy P (dyScale i) u z:ℝ)=∑p∈P,if p+shiftPoint z∈gridCell (dyScale i) u then 1 else 0:=by intro z;simp [occupancy,Finset.sum_boole]
  simp_rw [H]
  rw [Finset.sum_comm]
  have hCount:∀p∈P,(∑z:ShiftGrid d J,if p+shiftPoint z∈gridCell (dyScale i) u then (1:ℝ) else 0)≤(5:ℝ)^d*((2:ℝ)^(J-i))^d:=by
    intro p hp
    simpa [Finset.sum_boole] using (show ((Finset.univ.filter (fun z:ShiftGrid d J=>p+shiftPoint z∈gridCell (dyScale i) u)).card:ℝ)≤(5:ℝ)^d*((2:ℝ)^(J-i))^d by exact_mod_cast shift_count_bound hi p u)
  calc
    _≤∑p∈P,(5:ℝ)^d*((2:ℝ)^(J-i))^d:=Finset.sum_le_sum hCount
    _=(P.card:ℝ)*((5:ℝ)^d*((2:ℝ)^(J-i))^d):=by simp [nsmul_eq_mul]
    _=_:=by
      rw [shiftGrid_card];push_cast
      have he:(2:ℝ)^(J-i)=(2:ℝ)^J*dyScale i:=by
        have h: J=(J-i)+i:=by omega
        conv_rhs=>rw [h,pow_add,dyScale,inv_pow,mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]
      rw [he,mul_pow]
      ring

lemma translateUnion_occupancy_le {d J m:ℕ}(P:Finset (Param d))(r:ℝ)(u:Lattice d)(ω:Fin m→ShiftGrid d J):
    ((translateUnion P m shiftPoint ω).filter fun p=>p∈gridCell r u).card≤∑i:Fin m,occupancy P r u (ω i):=by
  let D:=Finset.univ.filter (fun v:TranslateRep P m=>translatePosition P m shiftPoint ω v∈gridCell r u)
  have he:(translateUnion P m shiftPoint ω).filter (fun p=>p∈gridCell r u)=D.image (translatePosition P m shiftPoint ω):=by
    unfold D translateUnion
    ext y
    simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨⟨v,rfl⟩,h⟩;exact ⟨v,h,rfl⟩
    · rintro ⟨v,h,rfl⟩;exact ⟨⟨v,rfl⟩,h⟩
  rw [he]
  apply Finset.card_image_le.trans
  rw [Finset.card_eq_sum_card_fiberwise (f:=fun v:TranslateRep P m=>v.1) (t:=Finset.univ) (fun _ _=>Finset.mem_univ _)]
  apply Finset.sum_le_sum
  intro i hi
  have hSub:(D.filter (fun v=>v.1=i)).image (fun v=>v.2.val) ⊆ P.filter (fun p=>p+shiftPoint (ω i)∈gridCell r u):=by
    intro p hp
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hp
    obtain ⟨hvD,hvi⟩:=Finset.mem_filter.mp hv
    have H:(v.2.val+shiftPoint (ω v.1))∈gridCell r u:=(Finset.mem_filter.mp hvD).2
    rw [hvi] at H
    exact Finset.mem_filter.mpr ⟨v.2.property,H⟩
  have hInj:Set.InjOn (fun v:TranslateRep P m=>v.2.val) ((D.filter fun v=>v.1=i):Set (TranslateRep P m)):=by
    intro x hx y hy hxy
    exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) (Subtype.ext hxy)
  rw [←Finset.card_image_of_injOn hInj]
  exact Finset.card_le_card hSub
end
end R339.CSWZ
