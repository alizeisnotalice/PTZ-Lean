import R339.CSWZFurstMultiscaleSplit
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

lemma signed_grid_card {d j:ℕ}(S:Finset (Lattice d))(hS:∀g∈S,∀i,|gridCenter (dyScale j) g i|≤1):
    S.card≤2^((j+2)*d):=by
  let R:ℤ:=(2:ℤ)^j
  have hδ:=dyScale_pos j
  have hM:(2:ℝ)^j*dyScale j=1:=by unfold dyScale;rw [inv_pow];exact mul_inv_cancel₀ (by positivity)
  have hSub:S⊆latticeBox d R:=by
    intro g hg
    apply latticeBox_mem.mpr
    intro i
    have H:=hS g hg i
    change |(g i:ℝ)*dyScale j|≤1 at H
    rw [abs_mul,abs_of_nonneg hδ.le,←hM] at H
    have H':|(g i:ℝ)|≤(2:ℝ)^j:= (mul_le_mul_right hδ).mp H
    have H'':|g i|≤R:=by unfold R;exact_mod_cast H'
    exact abs_le.mp H''
  refine (Finset.card_le_card hSub).trans ?_
  rw [latticeBox_card (by unfold R;positivity)]
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  have H:(2*R+1).toNat≤2^(j+2):=by
    have H':(2*R+1:ℤ)≤((2:ℕ)^(j+2):ℤ):=by
      unfold R
      push_cast
      rw [pow_add]
      norm_num
      have Hpos:0<(2:ℤ)^j:=by positivity
      omega
    exact_mod_cast (Int.toNat_le_toNat H')
  exact H

lemma unit_grid_card_closed {d j:ℕ}(P:Finset (Param d))(hG:GridPoints (dyScale j) P)(hBox:∀p∈P,p∈unitCube d):
    P.card≤2^((j+2)*d):=by
  let S:=P.image (gridIndex (dyScale j))
  have H:=signed_grid_card S (j:=j) (fun g hg i=>by
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hg
    change |snap (dyScale j) p i|≤1
    rw [snap_id_grid (dyScale_pos j) p (hG p hp)]
    exact abs_le.mpr ⟨by linarith [(hBox p hp i).1],(hBox p hp i).2⟩)
  rw [show S.card=P.card from gridPoint_card (dyScale_pos j) hG] at H
  exact H

lemma direction_parent_unit {d j n:ℕ}(g:Lattice d)(h:g∈({v|gridCenter (dyScale j) v∈unitCube d}:Set (Lattice d))):
    gridCenter (dyScale n) (directionParent j n g)∈unitCube d:=snap_unit (dyScale_pos n) h

lemma zoomPoints_grid {d j n:ℕ}(hn:n≤j)(P:Finset (Param d))(hG:GridPoints (dyScale j) P)(q:Param d)
    (hq:∀p∈P,snap (dyScale n) p=q):
    GridPoints (dyScale (j-n)) (zoomPoints n q P):=by
  intro p' hp'
  obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hp'
  obtain ⟨v,hv⟩:=hG p hp
  let u:=gridIndex (dyScale n) p
  have hqu:q=gridCenter (dyScale n) u:=(hq p hp).symm
  refine ⟨fun i=>v i-(2:ℤ)^(j-n)*u i,?_⟩
  funext i
  unfold zoomMap
  simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,hv,hqu,gridCenter]
  push_cast
  have H:=dyScale_ratio hn
  have H1: (dyScale n)⁻¹*dyScale j=dyScale (j-n):=by
    rw [show dyScale j=dyScale n*dyScale (j-n) by rw [←dyScale_mul,Nat.add_sub_of_le hn],←mul_assoc,inv_mul_cancel₀ (dyScale_pos n).ne',one_mul]
  have H2:(2:ℝ)^(j-n)*dyScale (j-n)=1:=by unfold dyScale;rw [inv_pow];exact mul_inv_cancel₀ (by positivity)
  calc
    _=(v i:ℝ)*((dyScale n)⁻¹*dyScale j)-(u i:ℝ)*((dyScale n)⁻¹*dyScale n):=by ring
    _=_:=by rw [H1,inv_mul_cancel₀ (dyScale_pos n).ne',show ((v i:ℝ)-(2:ℝ)^(j-n)*(u i:ℝ))*dyScale (j-n)=(v i:ℝ)*dyScale (j-n)-(u i:ℝ)*((2:ℝ)^(j-n)*dyScale (j-n)) by ring,H2]

lemma closedPart_image_snap_cover {d:ℕ}(P:Finset (Param d))(q:ℝ)(hq:0<q)(x:Param d){r R:ℝ}(hr:q≤r)(hR:r≤R):
    projectionCoverCount r (closedPart (P.image (snap q)) x R)≤5^d*projectionCoverCount r (closedPart P x (R+q)):=by
  have hr0:=hq.trans_le hr
  let W:=closedPart P x (R+q)
  let T:=W.image (gridIndex r)
  let Q:=closedPart (P.image (snap q)) x R
  have hSub:Q.image (gridIndex r)⊆gridExpand 2 T:=by
    intro v hv
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hv
    obtain ⟨hp0,hpR⟩:=closedPart_mem.mp hp
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hp0
    have hDist:=snap_dist hq y
    have hyW:y∈W:=closedPart_mem.mpr ⟨hy,by
      have H:=dist_triangle y (snap q y) x
      linarith only [H,hDist,hpR]⟩
    have H:=gridIndex_near hr0 _ _ 1 (show dist (snap q y) y≤(1:ℕ)*r by
      rw [dist_comm];norm_num;exact hDist.trans hr)
    exact Finset.mem_biUnion.mpr ⟨gridIndex r y,Finset.mem_image_of_mem _ hyW,gridNeighbors_mem (fun i=>by exact_mod_cast H i)⟩
  exact (Finset.card_le_card hSub).trans ((gridExpand_card (by norm_num:0≤(2:ℤ)) T).trans_eq (by unfold T W projectionCoverCount; rw [show (2*(2:ℤ)+1).toNat=5 by rfl];ring))

def RegularGridSupport {d:ℕ}(j:ℕ)(P:Finset (Param d))(t C:ℝ):Prop:=
    P.Nonempty∧GridPoints (dyScale j) P∧(∀p∈P,p∈unitCube d)∧
    (dyScale j)^(-t) ≤ C*(P.card:ℝ) ∧
    ∀ (x:Param d) (r R:ℝ), dyScale j ≤ r → r ≤ R → (projectionCoverCount r (closedPart P x R):ℝ) ≤ C*(R/r)^t

lemma regularGridSupport_uniform_mass {d j:ℕ}{P:Finset (Param d)}{t C:ℝ}(hC:0≤C)(H:RegularGridSupport j P t C):
    FiniteStickyRegular P (uniformFiniteWeight P) (dyScale j) t (max C  (C^2)):=by
  have hPpos:0<(P.card:ℝ):=by exact_mod_cast H.1.card_pos
  refine ⟨fun p hp=>inv_nonneg.mpr hPpos.le,?_,?_⟩
  · intro x r hr
    have hδ:=dyScale_pos j
    let W:=closedPart P x r
    have hCount:W.card=projectionCoverCount (dyScale j) W:=(gridPoint_card hδ (gridPoint_subset H.2.1 (Finset.filter_subset _ _))).symm
    have hMass:finiteMass W (uniformFiniteWeight P)=(W.card:ℝ)/(P.card:ℝ):=by simp [finiteMass,uniformFiniteWeight,div_eq_mul_inv]
    change finiteMass W (uniformFiniteWeight P) ≤ _
    rw [hMass,hCount]
    have hL:=H.2.2.2.2 x (dyScale j) r le_rfl hr
    have hD:(dyScale j)^(-t)/(P.card:ℝ)≤C:=(div_le_iff₀ hPpos).mpr H.2.2.2.1
    have hR0:=hδ.trans_le hr
    calc
      _≤ C*(r/dyScale j)^t/(P.card:ℝ):=div_le_div_of_nonneg_right hL hPpos.le
      _=C*r^t*((dyScale j)^(-t)/(P.card:ℝ)):=by rw [Real.div_rpow hR0.le hδ.le,Real.rpow_neg hδ.le];ring
      _≤ C*r^t*C:=mul_le_mul_of_nonneg_left hD (mul_nonneg hC (Real.rpow_nonneg hR0.le _))
      _≤ max C (C^2)*r^t:=by rw [show C*r^t*C=C^2*r^t by ring];exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hR0.le _)
  · intro x r R hr hR
    exact (H.2.2.2.2 x r R hr hR).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by exact div_nonneg (((dyScale_pos j).le.trans hr).trans hR) ((dyScale_pos j).le.trans hr):0≤R/r) _))

end
end R339.CSWZ
