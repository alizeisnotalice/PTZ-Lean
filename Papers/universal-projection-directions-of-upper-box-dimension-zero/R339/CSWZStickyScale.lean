import R339.CSWZStickySparseSlices
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

lemma affine_cover_scale_bound {d:ℕ}{a r:ℝ}(ha:0 < a)(hr:0 < r)(c:Param d)(P:Finset (Param d)):
    projectionCoverCount (a*r) (P.image (affineGridMap a c)) ≤ (projectionCoverCount r P)*7^d:=by
  let g:=fun y:Param d=> gridIndex r (a⁻¹ • (y-c))
  have hG:∀x∈P,g (affineGridMap a c x)=gridIndex r x:=by
    intro x hx
    unfold g affineGridMap
    rw [add_sub_cancel_right,smul_smul,inv_mul_cancel₀ ha.ne',one_smul]
  have hEq:(P.image (affineGridMap a c)).image g=P.image (gridIndex r):=by
    ext u
    constructor
    · intro hu
      obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hu
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
      rw [hG x hx]
      exact Finset.mem_image_of_mem _ hx
    · intro hu
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hu
      exact Finset.mem_image.mpr ⟨_,Finset.mem_image_of_mem _ hx,hG x hx⟩
  have hD:∀x∈P.image (affineGridMap a c),∀y∈P.image (affineGridMap a c),g x=g y→dist x y ≤ (2:ℕ)*(a*r):=by
    intro x hx y hy he
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hy
    rw [hG p hp,hG q hq] at he
    have H:=same_gridIndex_dist hr he
    rw [affineGridMap_dist ha]
    push_cast
    exact (mul_le_mul_of_nonneg_left H ha.le).trans_eq (by ring)
  have H:=finite_cover_from_code (a*r) (mul_pos ha hr) (P.image (affineGridMap a c)) g 2 hD
  have hDE:(fun x y:Actual.Lattice d=> Classical.propDecidable (x=y))=(inferInstance:DecidableEq (Actual.Lattice d)):=Subsingleton.elim _ _
  rw [hDE,hEq] at H
  exact H

lemma affine_cover_scale_lower {d:ℕ}{a r:ℝ}(ha:0 < a)(hr:0 < r)(c:Param d)(P:Finset (Param d)):
    projectionCoverCount r P ≤ (projectionCoverCount (a*r) (P.image (affineGridMap a c)))*7^d:=by
  let c':Param d:=-a⁻¹ • c
  have H:=affine_cover_scale_bound (inv_pos.mpr ha) (mul_pos ha hr) c' (P.image (affineGridMap a c))
  have hInv:∀x:Param d,affineGridMap a⁻¹ c' (affineGridMap a c x)=x:=by
    intro x
    unfold affineGridMap c'
    rw [smul_add,smul_smul,inv_mul_cancel₀ ha.ne',one_smul,neg_smul,add_neg_cancel_right]
  rw [Finset.image_image] at H
  have hComp:affineGridMap a⁻¹ c' ∘ affineGridMap a c=id:=funext hInv
  rw [hComp,Finset.image_id,←mul_assoc,inv_mul_cancel₀ ha.ne',one_mul] at H
  exact H

lemma finiteMass_affine_scale {d:ℕ}{a:ℝ}(ha:0 < a)(c:Param d)(P:Finset (Param d))(μ:Param d→ℝ)(t:ℝ):
    finiteMass (P.image (affineGridMap a c)) (fun x=> a^t*affineWeight a c μ x)=a^t*finiteMass P μ:=by
  unfold finiteMass
  rw [Finset.sum_image (affineGridMap_inj ha c).injOn,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [affineWeight_map ha]

lemma affine_closedPart_image {d:ℕ}{a R:ℝ}(ha:0 < a)(c x:Param d)(P:Finset (Param d)):
    closedPart (P.image (affineGridMap a c)) (affineGridMap a c x) (a*R)=(closedPart P x R).image (affineGridMap a c):=by
  ext y
  constructor
  · intro hy
    obtain ⟨hy,hD⟩:=closedPart_mem.mp hy
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hy
    rw [affineGridMap_dist ha] at hD
    exact Finset.mem_image.mpr ⟨p,closedPart_mem.mpr ⟨hp,le_of_mul_le_mul_left hD ha⟩,rfl⟩
  · intro hy
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hy
    obtain ⟨hp,hD⟩:=closedPart_mem.mp hp
    exact closedPart_mem.mpr ⟨Finset.mem_image_of_mem _ hp,by rw [affineGridMap_dist ha];exact mul_le_mul_of_nonneg_left hD ha.le⟩

lemma finite_regular_restrict {d:ℕ}{P Q:Finset (Param d)}{μ:Param d→ℝ}{δ t C:ℝ}
    (hQ:Q⊆P)(H:FiniteStickyRegular P μ δ t C):FiniteStickyRegular Q μ δ t C:=by
  refine ⟨fun p hp=> H.1 p (hQ hp),?_,?_⟩
  · intro x r hr
    have hSub:closedPart Q x r⊆closedPart P x r:=fun p hp=> closedPart_mem.mpr ⟨hQ (closedPart_mem.mp hp).1,(closedPart_mem.mp hp).2⟩
    exact (finiteMass_mono hSub (fun p hp=> H.1 p (closedPart_mem.mp hp).1)).trans (H.2.1 x r hr)
  · intro x r R hr hR
    have hSub:closedPart Q x R⊆closedPart P x R:=fun p hp=> closedPart_mem.mpr ⟨hQ (closedPart_mem.mp hp).1,(closedPart_mem.mp hp).2⟩
    exact (by exact_mod_cast coverCount_mono r hSub : (projectionCoverCount r (closedPart Q x R):ℝ) ≤ projectionCoverCount r (closedPart P x R)).trans (H.2.2 x r R hr hR)

lemma finite_regular_coarsen {d:ℕ}{P:Finset (Param d)}{μ:Param d→ℝ}{δ δ' t C:ℝ}
    (h:δ ≤ δ')(H:FiniteStickyRegular P μ δ t C):FiniteStickyRegular P μ δ' t C:=
  ⟨H.1,fun x r hr=> H.2.1 x r (h.trans hr),fun x r R hr hR=> H.2.2 x r R (h.trans hr) hR⟩

theorem finite_regular_affine {d:ℕ}{P:Finset (Param d)}{μ:Param d→ℝ}{δ t C a:ℝ}(hδ:0 < δ)(ha:0 < a)(hC:0 ≤ C)
    (H:FiniteStickyRegular P μ δ t C)(c:Param d):
    FiniteStickyRegular (P.image (affineGridMap a c)) (fun x=> a^t*affineWeight a c μ x) (a*δ) t ((7:ℝ)^d*C):=by
  have hD:1 ≤ (7:ℝ)^d:=one_le_pow₀ (by norm_num)
  have hRep:∀x:Param d,∃q:Param d,affineGridMap a c q=x:=by
    intro x
    refine ⟨a⁻¹ • (x-c),?_⟩
    unfold affineGridMap
    rw [smul_smul,mul_inv_cancel₀ ha.ne',one_smul,sub_add_cancel]
  refine ⟨?_,?_,?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
    change 0≤a^t*affineWeight a c μ (affineGridMap a c q)
    rw [affineWeight_map ha]
    exact mul_nonneg (Real.rpow_nonneg ha.le _) (H.1 q hq)
  · intro x r hr
    obtain ⟨q,rfl⟩:=hRep x
    let R:=r/a
    have hR:δ ≤ R:=(le_div_iff₀ ha).mpr (by simpa [mul_comm] using hr)
    have hE:a*R=r:=by unfold R;field_simp
    rw [←hE,affine_closedPart_image ha,finiteMass_affine_scale ha]
    calc
      _ ≤ a^t*(C*R^t):=mul_le_mul_of_nonneg_left (H.2.1 q R hR) (Real.rpow_nonneg ha.le _)
      _=C*(a*R)^t:=by rw [Real.mul_rpow ha.le (hδ.trans_le hR).le];ring
      _ ≤ ((7:ℝ)^d*C)*(a*R)^t:=mul_le_mul_of_nonneg_right
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hD hC) (Real.rpow_nonneg (mul_nonneg ha.le (hδ.trans_le hR).le) _)
  · intro x r R hr hR
    obtain ⟨q,rfl⟩:=hRep x
    let s:=r/a
    let S:=R/a
    have hs:δ ≤ s:=(le_div_iff₀ ha).mpr (by simpa [mul_comm] using hr)
    have hS:s ≤ S:=div_le_div_of_nonneg_right hR ha.le
    have hsE:a*s=r:=by unfold s;field_simp
    have hSE:a*S=R:=by unfold S;field_simp
    have Hc:=affine_cover_scale_bound ha (hδ.trans_le hs) c (closedPart P q S)
    rw [←hsE,←hSE,affine_closedPart_image ha]
    calc
      _ ≤ (projectionCoverCount s (closedPart P q S):ℝ)*(7:ℝ)^d:=by exact_mod_cast Hc
      _ ≤ C*(S/s)^t*(7:ℝ)^d:=mul_le_mul_of_nonneg_right (H.2.2 q s S hs hS) (by positivity)
      _=((7:ℝ)^d*C)*(a*S/(a*s))^t:=by rw [mul_div_mul_left _ _ ha.ne'];ring

lemma right_affine_map {k m:ℕ}(a:ℝ)(c x:Param (k+m)):
    (rightCoord (affineGridMap a c x):Param m)=affineGridMap a (rightCoord c) (rightCoord x):=rfl

lemma projection_affine_map {k m:ℕ}(a:ℝ)(c x:Param (k+m))(θ:Param (k*m)):
    coordinateProjection θ (affineGridMap a c x)=affineGridMap a (coordinateProjection θ c) (coordinateProjection θ x):=by
  unfold affineGridMap
  rw [coordinateProjection_add,coordinateProjection_smul]

lemma affine_fiberCandidate_image {k m:ℕ}{a:ℝ}(ha:0 < a)(P:Finset (Param (k+m)))(θ:Param (k*m))(c p:Param (k+m))(r R:ℝ):
    fiberCandidate (P.image (affineGridMap a c)) θ (affineGridMap a c p) (a*r) (a*R)=
    (fiberCandidate P θ p r R).image (affineGridMap a c):=by
  ext y
  constructor
  · intro hy
    obtain ⟨hy,h1,h2⟩:=fiberCandidate_mem.mp hy
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hy
    simp_rw [projection_affine_map,affineGridMap_dist ha] at h1
    simp_rw [right_affine_map,affineGridMap_dist ha] at h2
    exact Finset.mem_image.mpr ⟨q,fiberCandidate_mem.mpr ⟨hq,le_of_mul_le_mul_left h1 ha,le_of_mul_le_mul_left h2 ha⟩,rfl⟩
  · intro hy
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hy
    obtain ⟨hq,h1,h2⟩:=fiberCandidate_mem.mp hq
    refine fiberCandidate_mem.mpr ⟨Finset.mem_image_of_mem _ hq,?_,?_⟩
    · simp_rw [projection_affine_map,affineGridMap_dist ha]
      exact mul_le_mul_of_nonneg_left h1 ha.le
    · simp_rw [right_affine_map,affineGridMap_dist ha]
      exact mul_le_mul_of_nonneg_left h2 ha.le

lemma affine_fiberCount_lower {k m:ℕ}{a r:ℝ}(ha:0 < a)(hr:0 < r)(P:Finset (Param (k+m)))(θ:Param (k*m))(c p:Param (k+m))(R:ℝ):
    fiberCount P θ p r R ≤ fiberCount (P.image (affineGridMap a c)) θ (affineGridMap a c p) (a*r) (a*R)*7^m:=by
  let Q:=(fiberCandidate P θ p r R).image (rightCoord (k:=k) (m:=m))
  have H:=affine_cover_scale_lower ha hr (rightCoord c:Param m) Q
  unfold fiberCount fiberCode
  rw [affine_fiberCandidate_image ha,Finset.image_image]
  unfold Q projectionCoverCount at H
  simp_rw [Finset.image_image] at H
  simpa only [Function.comp_def,right_affine_map] using H

end
end R339.CSWZ
