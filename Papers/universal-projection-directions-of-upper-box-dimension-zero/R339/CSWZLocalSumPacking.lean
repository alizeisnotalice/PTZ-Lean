import R339.CSWZProjectionPacking
import R339.CSWZSeparatedSumTree
namespace R339.CSWZ
open R339.Actual MeasureTheory Finset Set
open scoped Classical BigOperators Pointwise RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 5000000
local instance (priority:=2000) cswzLocalSumPackingLatticeDecidable {d:ℕ}:DecidableEq (Lattice d):=Classical.decEq _
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

lemma packing_card_grid {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ){h:ℝ}(hh:0<h)
    (P:Finset E)(hP:P.Nonempty)(C:ℕ)(hInj:Set.InjOn (orthGridCode b a h) P):
    P.card≤packingSize P id ((C:ℝ)*h)*(4*C+3)^d:=by
  obtain ⟨y,hy,Q,hQ,hQn,hC,hBall⟩:=packing_heavy_ball P hP id (mul_nonneg (Nat.cast_nonneg C) hh.le)
  have hDiam:∀x∈Q,∀z∈Q,‖x-z‖≤((2*C:ℕ):ℝ)*h:=by
    intro x hx z hz
    have h1:=hBall x hx
    have h2:=hBall z hz
    change ‖x-y‖≤(C:ℝ)*h at h1
    change ‖z-y‖≤(C:ℝ)*h at h2
    have H:=dist_triangle x y z
    rw [dist_eq_norm,dist_eq_norm,dist_comm y z,dist_eq_norm] at H
    push_cast
    linarith
  have hCard:=orthGrid_code_card_diameter b a hh Q (2*C) hDiam
  rw [Finset.card_image_of_injOn (hInj.mono hQ)] at hCard
  exact hC.trans (Nat.mul_le_mul_left _ (by simpa [show 2*(2*C)+3=4*C+3 by omega] using hCard))

def sumPackConstant (d:ℕ):ℕ:=(16*d+3)^d

theorem local_max_sum_pairs {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ){h:ℝ}(hh:0<h)
    (P Q:Finset E)(hP:P.Nonempty)(hQ:Q.Nonempty)
    (hPI:Set.InjOn (orthGridCode b a h) P)(hQI:Set.InjOn (orthGridCode b a h) Q):
    ∃F⊆P×ˢQ,((max P.card Q.card:ℕ):ℝ)/(sumPackConstant d:ℝ)≤F.card∧
      ∀x∈F,∀y∈F,x≠y→(4*(d:ℝ))*h<‖(x.1+x.2)-(y.1+y.2)‖:=by
  have hC:0<(sumPackConstant d:ℝ):=by unfold sumPackConstant;positivity
  rcases le_total P.card Q.card with hpq|hqp
  · obtain ⟨p,hp⟩:=hP
    let V:=maxSepSet Q id (((4*d:ℕ):ℝ)*h)
    let F:Finset (E×E):={p}×ˢV
    have hV:=maxSepSet_spec Q id (((4*d:ℕ):ℝ)*h)
    have hCard:=packing_card_grid b a hh Q hQ (4*d) hQI
    refine ⟨F,Finset.product_subset_product (Finset.singleton_subset_iff.mpr hp) hV.1,?_,?_⟩
    · rw [max_eq_right hpq,div_le_iff₀ hC]
      have hF:F.card=V.card:=by simp [F]
      rw [hF]
      exact_mod_cast (show Q.card≤V.card*sumPackConstant d by simpa [V,packingSize,sumPackConstant,show 4*(4*d)+3=16*d+3 by omega] using hCard)
    · intro x hx y hy hne
      obtain ⟨hx1,hx2⟩:=Finset.mem_product.mp hx
      obtain ⟨hy1,hy2⟩:=Finset.mem_product.mp hy
      have he:x.1=y.1:=(Finset.mem_singleton.mp hx1).trans (Finset.mem_singleton.mp hy1).symm
      have hne':x.2≠y.2:=fun H=>hne (Prod.ext he H)
      have HS:=hV.2.1 x.2 hx2 y.2 hy2 hne'
      rw [he,add_sub_add_left_eq_sub]
      push_cast at HS
      exact HS
  · obtain ⟨q,hq⟩:=hQ
    let U:=maxSepSet P id (((4*d:ℕ):ℝ)*h)
    let F:Finset (E×E):=U×ˢ{q}
    have hU:=maxSepSet_spec P id (((4*d:ℕ):ℝ)*h)
    have hCard:=packing_card_grid b a hh P hP (4*d) hPI
    refine ⟨F,Finset.product_subset_product hU.1 (Finset.singleton_subset_iff.mpr hq),?_,?_⟩
    · rw [max_eq_left hqp,div_le_iff₀ hC]
      have hF:F.card=U.card:=by simp [F]
      rw [hF]
      exact_mod_cast (show P.card≤U.card*sumPackConstant d by simpa [U,packingSize,sumPackConstant,show 4*(4*d)+3=16*d+3 by omega] using hCard)
    · intro x hx y hy hne
      obtain ⟨hx1,hx2⟩:=Finset.mem_product.mp hx
      obtain ⟨hy1,hy2⟩:=Finset.mem_product.mp hy
      have he:x.2=y.2:=(Finset.mem_singleton.mp hx2).trans (Finset.mem_singleton.mp hy2).symm
      have hne':x.1≠y.1:=fun H=>hne (Prod.ext H he)
      have HS:=hU.2.1 x.1 hx1 y.1 hy1 hne'
      rw [he,add_sub_add_right_eq_sub]
      push_cast at HS
      exact HS

/-- Lower local separated sum count via a genuine transverse
projection packing of P and genuine near-plane geometry of Q.
This is the finite geometric step underlying Shmerkin Lemma3.4. -/
theorem local_projection_sum_pairs {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ){h:ℝ}(hh:0<h)
    (P Q:Finset E)(hQ:Q.Nonempty)(hQI:Set.InjOn (orthGridCode b a h) Q)
    (W:Submodule ℝ E)(c:E)(T:ℝ)(hT:0≤T)(hTube:∀x∈Q,∃z:W,‖x-(c+(z:E))‖≤T*h):
    ∃F⊆P×ˢQ,(packingSize P (perpProjection W) ((2*T+4*d)*h):ℝ)*(Q.card:ℝ)/(sumPackConstant d:ℝ)≤F.card∧
      ∀x∈F,∀y∈F,x≠y→(4*(d:ℝ))*h<‖(x.1+x.2)-(y.1+y.2)‖:=by
  let U:=maxSepSet P (perpProjection W) ((2*T+4*d)*h)
  let V:=maxSepSet Q id (((4*d:ℕ):ℝ)*h)
  let F:=U×ˢV
  have hU:=maxSepSet_spec P (perpProjection W) ((2*T+4*d)*h)
  have hV:=maxSepSet_spec Q id (((4*d:ℕ):ℝ)*h)
  have hCard:=packing_card_grid b a hh Q hQ (4*d) hQI
  have hC:0<(sumPackConstant d:ℝ):=by unfold sumPackConstant;positivity
  refine ⟨F,Finset.product_subset_product hU.1 hV.1,?_,?_⟩
  · rw [div_le_iff₀ hC]
    have hF:F.card=U.card*V.card:=Finset.card_product _ _
    rw [hF,Nat.cast_mul]
    have H:Q.card≤V.card*sumPackConstant d:=by
      simpa [V,packingSize,sumPackConstant,show 4*(4*d)+3=16*d+3 by omega] using hCard
    have HR:(Q.card:ℝ)≤(V.card:ℝ)*sumPackConstant d:=by exact_mod_cast H
    change (U.card:ℝ)*(Q.card:ℝ)≤_
    exact (mul_le_mul_of_nonneg_left HR (Nat.cast_nonneg _)).trans_eq (by ring)
  · intro x hx y hy hne
    obtain ⟨hx1,hx2⟩:=Finset.mem_product.mp hx
    obtain ⟨hy1,hy2⟩:=Finset.mem_product.mp hy
    by_cases he:x.1=y.1
    · have hne':x.2≠y.2:=fun H=>hne (Prod.ext he H)
      have HS:=hV.2.1 x.2 hx2 y.2 hy2 hne'
      rw [he,add_sub_add_left_eq_sub]
      push_cast at HS
      exact HS
    · have hSep:=hU.2.1 x.1 hx1 y.1 hy1 he
      have hNearx:‖perpProjection W x.2-perpProjection W c‖≤T*h:=
        (perpProjection_near_tube W x.2 c _).mpr (hTube x.2 (hV.1 hx2))
      have hNeary:‖perpProjection W y.2-perpProjection W c‖≤T*h:=
        (perpProjection_near_tube W y.2 c _).mpr (hTube y.2 (hV.1 hy2))
      have hTri:‖perpProjection W x.2-perpProjection W y.2‖≤2*T*h:=by
        have H:=dist_triangle (perpProjection W x.2) (perpProjection W c) (perpProjection W y.2)
        rw [dist_eq_norm,dist_eq_norm,dist_comm (perpProjection W c),dist_eq_norm] at H
        linarith
      have H:=perpProjection_norm W ((x.1+x.2)-(y.1+y.2))
      have hRev:‖perpProjection W x.1-perpProjection W y.1‖≤
        ‖perpProjection W ((x.1+x.2)-(y.1+y.2))‖+‖perpProjection W x.2-perpProjection W y.2‖:=by
        have he:perpProjection W x.1-perpProjection W y.1=
            perpProjection W ((x.1+x.2)-(y.1+y.2))-(perpProjection W x.2-perpProjection W y.2):=by
          simp only [map_sub,map_add]
          abel
        rw [he]
        exact norm_sub_le _ _
      exact lt_of_lt_of_le (by linarith : (4*(d:ℝ))*h<‖perpProjection W ((x.1+x.2)-(y.1+y.2))‖) H

end
end R339.CSWZ
