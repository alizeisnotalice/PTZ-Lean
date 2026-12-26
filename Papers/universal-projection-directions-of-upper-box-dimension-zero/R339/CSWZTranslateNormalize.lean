import R339.CSWZTranslateEnrich
namespace R339.CSWZ
open R339.Actual Set Finset MeasureTheory Metric Filter
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4500000

def unitOrigin {d:ℕ}(u:Lattice d):Param d:=fun i=>(u i:ℝ)
def unitShiftCode {d:ℕ}(i:ℕ)(u:Lattice d):Lattice d:=fun l=>u l*(2:ℤ)^i
lemma unitShiftCode_center {d:ℕ}(i:ℕ)(u:Lattice d):
    gridCenter (dyScale i) (unitShiftCode i u)=unitOrigin u:=by
  funext l
  simp only [gridCenter,unitShiftCode,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,unitOrigin]
  have H:(2:ℝ)^i*dyScale i=1:=by unfold dyScale;rw [inv_pow,mul_inv_cancel₀ (by positivity)]
  rw [mul_assoc,H,mul_one]
lemma unitShift_grid_iff {d:ℕ}(i:ℕ)(u v:Lattice d)(x:Param d):
    x-unitOrigin u∈gridCell (dyScale i) v↔x∈gridCell (dyScale i) (v+unitShiftCode i u):=by
  simp only [gridCell,Set.mem_setOf_eq,Pi.sub_apply,Pi.add_apply,Int.cast_add]
  have H:=congrFun (unitShiftCode_center i u)
  constructor <;> intro h l <;>
    have he:=H l <;> change ((unitShiftCode i u l:ℤ):ℝ)*dyScale i=unitOrigin u l at he <;>
    have hl:=h l <;> constructor <;> linarith [hl.1,hl.2]
lemma unitShift_gridPoint {d:ℕ}(J:ℕ)(u:Lattice d){x:Param d}(hx:∃v:Lattice d,x=gridCenter (dyScale J) v):
    ∃w:Lattice d,x-unitOrigin u=gridCenter (dyScale J) w:=by
  obtain ⟨v,rfl⟩:=hx
  refine ⟨v-unitShiftCode J u,?_⟩
  rw [←unitShiftCode_center J u]
  funext l
  simp [gridCenter,sub_mul]
lemma unitShift_half {d:ℕ}(u:Lattice d){x:Param d}(hx:x∈gridCell 1 u):
    ∀i,0≤(x-unitOrigin u) i∧(x-unitOrigin u) i<1:=by
  intro i
  have H:=hx i
  change 0≤x i-(u i:ℝ)∧x i-(u i:ℝ)<1
  constructor <;> linarith [H.1,H.2]

lemma large_unit_cell {d:ℕ}{P:Finset (Param d)}(hP:P.Nonempty)(hBox:∀p∈P,∀i,0≤p i∧p i<2):
    ∃u:Lattice d,P.card≤(5:ℕ)^d*(P.filter fun p=>p∈gridCell 1 u).card:=by
  let A:=latticeBox d 2
  let f:=fun u:Lattice d=>(P.filter fun p=>p∈gridCell 1 u).card
  have hMap:∀p∈P,gridIndex 1 p∈A:=by
    intro p hp
    apply gridIndex_mem_box (by norm_num) (by norm_num)
    intro i
    rw [abs_of_nonneg (hBox p hp i).1]
    norm_num
    exact (hBox p hp i).2.le
  obtain ⟨p,hp⟩:=hP
  have hA:A.Nonempty:=⟨_,hMap p hp⟩
  obtain ⟨u,hu,hMax⟩:=Finset.exists_max_image A f hA
  refine ⟨u,?_⟩
  have H:P.card=∑v∈A,f v:=by
    rw [Finset.card_eq_sum_card_fiberwise hMap]
    apply Finset.sum_congr rfl
    intro v hv
    unfold f
    simp_rw [gridCell_iff (by norm_num:0<(1:ℝ))]
  calc
    _=∑v∈A,f v:=H
    _≤∑v∈A,f u:=Finset.sum_le_sum fun v hv=>hMax v hv
    _=A.card*f u:=by simp
    _=_:=by rw [show A.card=5^d from latticeBox_card (by norm_num:0≤(2:ℤ))]

/-- Actual extraction and integer normalization of a large unit cube
in the enriched translation union. Grid alignment makes every dyadic
Frostman test exact (up to the explicit normalization constant). -/
theorem normalize_enriched_union {d J:ℕ}{P:Finset (Param d)}(hP:P.Nonempty)(hPg:GridPoints (dyScale J) P)
    (hBox:∀p∈P,∀i,0≤p i∧p i<2){t ε:ℝ}
    (hLow:(dyScale J)^(-t)/2≤(P.card:ℝ))
    (hUp:∀i≤J,∀u:Lattice d,((P.filter fun p=>p∈gridCell (dyScale i) u).card:ℝ)≤(5:ℝ)^d*(dyScale J)^(-2*ε)*(dyScale i/dyScale J)^t):
    ∃u:Lattice d,let Q:=(P.filter fun p=>p∈gridCell 1 u).image (fun p=>p-unitOrigin u)
      Q.Nonempty∧(∀p∈Q,∀i,0≤p i∧p i<1)∧GridPoints (dyScale J) Q∧
      (dyScale J)^(-t)/(2*(5:ℝ)^d)≤Q.card∧
      LiteralGridFrostman (dyScale J) t (2*(5:ℝ)^(2*d)*(dyScale J)^(-2*ε)) J Q:=by
  obtain ⟨u,hu⟩:=large_unit_cell hP hBox
  refine ⟨u,?_⟩
  dsimp
  let δ:=dyScale J
  let Y:=P.filter fun p=>p∈gridCell 1 u
  let Q:=Y.image (fun p=>p-unitOrigin u)
  have hCard:Q.card=Y.card:=Finset.card_image_of_injective _ (fun x y h=>by have H:=congrArg (fun z:Param d=>z+unitOrigin u) h;simpa using H)
  have hδ:=dyScale_pos J
  have hQlow:δ^(-t)/(2*(5:ℝ)^d)≤(Q.card:ℝ):=by
    have H:(P.card:ℝ)≤(5:ℝ)^d*(Y.card:ℝ):=by exact_mod_cast hu
    have h1:δ^(-t)/2≤(5:ℝ)^d*(Y.card:ℝ):=hLow.trans H
    rw [hCard]
    rw [div_le_iff₀ (by positivity:0<2*(5:ℝ)^d)]
    linarith
  have hQ:Q.Nonempty:=Finset.card_pos.mp (by exact_mod_cast (div_pos (Real.rpow_pos_of_pos hδ _) (by positivity:0<2*(5:ℝ)^d)).trans_le hQlow)
  have hQh:∀p∈Q,∀i,0≤p i∧p i<1:=by
    intro p hp
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hp
    exact unitShift_half u (Finset.mem_filter.mp hx).2
  have hQg:GridPoints δ Q:=by
    intro p hp
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hp
    exact unitShift_gridPoint J u (hPg x (Finset.mem_filter.mp hx).1)
  refine ⟨hQ,hQh,hQg,hQlow,?_⟩
  intro i hi v
  have hSub:Q.filter (fun x=>x∈gridCell (dyScale i) v)⊆(P.filter fun x=>x∈gridCell (dyScale i) (v+unitShiftCode i u)).image (fun x=>x-unitOrigin u):=by
    intro y hy
    obtain ⟨hyQ,hyC⟩:=Finset.mem_filter.mp hy
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hyQ
    exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,(unitShift_grid_iff i u v x).mp hyC⟩,rfl⟩
  have hCard:((Q.filter fun x=>x∈gridCell (dyScale i) v).card:ℝ)≤((P.filter fun x=>x∈gridCell (dyScale i) (v+unitShiftCode i u)).card:ℝ):=by exact_mod_cast (Finset.card_le_card hSub).trans Finset.card_image_le
  rw [gridPoint_card hδ hQg,gridPoint_card hδ (gridPoint_subset hQg (Finset.filter_subset _ _))]
  have hM:=hUp i hi (v+unitShiftCode i u)
  have hD:δ^(-t)≤(Q.card:ℝ)*(2*(5:ℝ)^d):=(div_le_iff₀ (by positivity)).mp hQlow
  calc
    _≤_:=hCard
    _≤_:=hM
    _=(5:ℝ)^d*δ^(-2*ε)*(dyScale i)^t*δ^(-t):=by
      rw [Real.div_rpow (dyScale_pos i).le hδ.le,Real.rpow_neg hδ.le,div_eq_mul_inv];ring
    _≤(5:ℝ)^d*δ^(-2*ε)*(dyScale i)^t*((Q.card:ℝ)*(2*(5:ℝ)^d)):=mul_le_mul_of_nonneg_left hD (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hδ.le _)) (Real.rpow_nonneg (dyScale_pos i).le _))
    _=_:=by rw [show (5:ℝ)^(2*d)=(5:ℝ)^d*(5:ℝ)^d by rw [Nat.mul_comm 2 d,pow_mul];ring];ring
end
end R339.CSWZ
