import R339.CSWZTranslateNormalize
import R339.CSWZTranslateFurstCount
namespace R339.CSWZ
open R339.Actual Set Finset MeasureTheory Metric Filter
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

lemma unit_part_frostman {d J:ℕ}{P:Finset (Param d)}(hP:P.Nonempty)
    (hPg:GridPoints (dyScale J) P)(hBox:∀p∈P,p∈unitCube d){t C:ℝ}(hC:0≤C)
    (hF:LiteralGridFrostman (dyScale J) t C J P):
    ∃u:Lattice d,let Q:=(P.filter fun p=>p∈gridCell 1 u).image (fun p=>p-unitOrigin u)
      Q.Nonempty∧(∀p∈Q,∀i,0≤p i∧p i<1)∧GridPoints (dyScale J) Q∧
      LiteralGridFrostman (dyScale J) t ((5:ℝ)^d*C) J Q:=by
  obtain ⟨u,hu⟩:=large_unit_cell hP (fun p hp i=>⟨(hBox p hp i).1,by linarith [(hBox p hp i).2]⟩)
  refine ⟨u,?_⟩
  dsimp
  let Y:=P.filter fun p=>p∈gridCell 1 u
  let Q:=Y.image (fun p=>p-unitOrigin u)
  have hCard:Q.card=Y.card:=Finset.card_image_of_injective _ (fun x y h=>by have H:=congrArg (fun z:Param d=>z+unitOrigin u) h;simpa using H)
  have hLow:P.card≤5^d*Q.card:=by rwa [hCard]
  have hQ:Q.Nonempty:=Finset.card_pos.mp (by by_contra! H;rw [show Q.card=0 by omega,mul_zero] at hLow;exact (not_le_of_gt hP.card_pos) hLow)
  have hQh:∀p∈Q,∀i,0≤p i∧p i<1:=by
    intro p hp
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hp
    exact unitShift_half u (Finset.mem_filter.mp hx).2
  have hQg:GridPoints (dyScale J) Q:=by
    intro p hp
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hp
    exact unitShift_gridPoint J u (hPg x (Finset.mem_filter.mp hx).1)
  refine ⟨hQ,hQh,hQg,?_⟩
  intro i hi v
  have hSub:Q.filter (fun x=>x∈gridCell (dyScale i) v)⊆(P.filter fun x=>x∈gridCell (dyScale i) (v+unitShiftCode i u)).image (fun x=>x-unitOrigin u):=by
    intro y hy
    obtain ⟨hyQ,hyC⟩:=Finset.mem_filter.mp hy
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hyQ
    exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,(unitShift_grid_iff i u v x).mp hyC⟩,rfl⟩
  have hCount:((Q.filter fun x=>x∈gridCell (dyScale i) v).card:ℝ)≤((P.filter fun x=>x∈gridCell (dyScale i) (v+unitShiftCode i u)).card:ℝ):=by exact_mod_cast (Finset.card_le_card hSub).trans Finset.card_image_le
  have hδ:=dyScale_pos J
  rw [gridPoint_card hδ hQg,gridPoint_card hδ (gridPoint_subset hQg (Finset.filter_subset _ _))]
  have H:=hF i hi (v+unitShiftCode i u)
  rw [gridPoint_card hδ hPg,gridPoint_card hδ (gridPoint_subset hPg (Finset.filter_subset _ _))] at H
  calc
    _≤_:=hCount
    _≤_:=H
    _≤C*(dyScale i)^t*((5:ℝ)^d*(Q.card:ℝ)):=mul_le_mul_of_nonneg_left (by exact_mod_cast hLow) (mul_nonneg hC (Real.rpow_nonneg (dyScale_pos _).le _))
    _=_:=by ring

lemma affine_count_restrict_shift {B N k m:ℕ}(F:Finset (Fin (k*m)→ℕ))(P Q:Finset (Param (k+m)))
    (u:Lattice (k+m))(hSub:∀q∈Q,q+unitOrigin u∈P)
    (S:Param (k+m)→Finset (Fin (k*m)→ℕ)):
    (affineCellCount (B:=B) (N:=N) F Q (fun q=>S (q+unitOrigin u))).card≤
      5^k*(affineCellCount (B:=B) (N:=N) F P S).card:=by
  let ω:Fin 1→ShiftGrid (k+m) (B*N):=fun _ _=>0
  have hω:shiftPoint (ω 0)=0:=by funext i;simp [shiftPoint,ω,gridCenter]
  have hRep:∀q∈Q,q+unitOrigin u∈P∧q=(q+unitOrigin u)+shiftPoint (ω 0)-unitOrigin u:=by
    intro q hq
    exact ⟨hSub q hq,by rw [hω,add_zero,add_sub_cancel_right]⟩
  simpa only [Nat.one_mul] using translated_affine_count_bound F P Q ω u (fun q=>q+unitOrigin u) (fun _=>0) hRep S

end
end R339.CSWZ
