import Caloric.ActualBadScaleDimension
/-! Re-expose the checked finite cover data from the exact plane
proof for the transverse product receiver, rather than assume an
unsupported product Hausdorff-dimension inequality. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real
set_option maxHeartbeats 2000000
theorem actual_source_bad_plane_cover {M:ℕ}(hM:19≤M)(v:ℕ→ℤ→ℝ)
    (hSep:∀i j k,j<k→26*anchorRad (2*sourceListK M) i≤v i k-v i j)
    (L U:ℝ)(m0:ℕ):
    ∃(I:ℕ→Type)(F:∀k,Fintype (I k))(center:∀k,I k→SpaceTime 1)(D:ℝ),
      0≤D∧(∀k,(@Fintype.card (I k) (F k):ℝ)≤D*4^k)∧
      ∀k,sourceBadCarrier M v L U m0⊆⋃w:I k,ball (center k w) (3*(contractRho M)^k):=by
  let ρ:=contractRho M
  have hρ:0<ρ:=(sourceListRho_bounds hM).1
  have hρ1:ρ<1:=(sourceListRho_bounds hM).2.1.trans_lt (by norm_num)
  let d(i:ℕ):ℝ:=26*anchorRad (2*sourceListK M) i
  have hd(i:ℕ):0<d i:=mul_pos (by norm_num) (anchorRad_pos (by have:=sourceListK_ge16 hM;omega) _)
  let h:=sourceGoodHorizon M
  let A(k:ℕ):Set ℝ:=retainedOnsets v h L U m0 (m0+k)
  have hF(k:ℕ):(A k).Finite:=retainedOnsets_finite hd hSep
  letI(k:ℕ):Fintype (A k):=(hF k).fintype
  let I(k:ℕ):Type:= (A k)×(Fin (m0+k)→Bool)
  letI(k:ℕ):Fintype (I k):=inferInstanceAs (Fintype ((A k)×(Fin (m0+k)→Bool)))
  let D:ℝ:=(Fintype.card (A 0):ℝ)*2^m0
  have hCount(k:ℕ):(Fintype.card (I k):ℝ)≤D*4^k:=by
    have he:=retainedOnsets_growth hd hSep (sourceGoodHorizon_antitone hM) (sourceGoodHorizon_width hM) (m0:=m0) (L:=L) (U:=U) k
    change (A k).encard≤(2:ℕ∞)^k*(A 0).encard at he
    rw [Set.encard_eq_coe_toFinset_card,Set.encard_eq_coe_toFinset_card] at he
    have hNat:Fintype.card (A k)≤2^k*Fintype.card (A 0):=by
      have hN:(A k).toFinset.card≤2^k*(A 0).toFinset.card:=by exact_mod_cast he
      simpa using hN
    have hR:(Fintype.card (A k):ℝ)≤2^k*(Fintype.card (A 0):ℝ):=by exact_mod_cast hNat
    unfold I D
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    push_cast
    calc
      _≤(2^k*(Fintype.card (A 0):ℝ))*2^(m0+k):=mul_le_mul_of_nonneg_right hR (by positivity)
      _=_:=by rw [pow_add,show (4:ℝ)=2*2 by norm_num,mul_pow];ring
  let center(k:ℕ)(w:I k):SpaceTime 1:=
    (renewalScalarPoint (cantorPrefix ((1/2:ℝ)^18) ρ w.2),timeMake w.1.val)
  have hCover(k:ℕ):sourceBadCarrier M v L U m0⊆⋃w:I k,ball (center k w) (3*ρ^k):=by
    rintro ⟨zX,zT⟩ ⟨hx,ht⟩
    change zX∈renewalPhysicalCantor ρ at hx
    change zT∈timeMake '' allBadTimes v h L U m0 at ht
    obtain ⟨t,ht,rfl⟩:=ht
    obtain ⟨a,ha,hAt⟩:=mem_iUnion₂.mp (retainedOnsets_cover
      (m0:=m0) (m:=m0+k) (Nat.le_add_right _ _) (allBadTimes_stage ht))
    rw [renewalPhysicalCantor_partition (k:=m0+k)] at hx
    obtain ⟨e,he⟩:=mem_iUnion.mp hx
    let w:I k:=⟨⟨a,ha⟩,e⟩
    refine mem_iUnion.2 ⟨w,?_⟩
    change zX∈renewalScalarPoint '' cantorPiece ((1/2:ℝ)^18) ρ e at he
    obtain ⟨x,hxPiece,rfl⟩:=he
    have hBox:=cantorPiece_subset_box (by positivity :0≤(1/2:ℝ)^18) hρ.le hρ1 e hxPiece
    let b:=((1/2:ℝ)^18)
    have hRat:b/(1-ρ)≤1:=by
      have h:= (sourceListRho_bounds hM).2.1
      apply (div_le_one (by linarith)).2
      dsimp [b];norm_num at h ⊢;linarith
    have hpow:ρ^(m0+k)≤ρ^k:=pow_le_pow_of_le_one hρ.le hρ1.le (Nat.le_add_left _ _)
    have hX:|x-cantorPrefix b ρ e|≤ρ^k:=by
      unfold cantorPieceBox at hBox
      have hL:=hBox.1
      have hR:=hBox.2
      change cantorPrefix b ρ e-b*ρ^(m0+k)/(1-ρ)≤x at hL
      change x≤cantorPrefix b ρ e at hR
      apply (abs_le.mpr ⟨?_,?_⟩)
      · have hP:b*ρ^(m0+k)/(1-ρ)≤ρ^k:=by
          rw [show b*ρ^(m0+k)/(1-ρ)=b/(1-ρ)*ρ^(m0+k) by ring]
          exact (mul_le_of_le_one_left (pow_nonneg hρ.le _) hRat).trans hpow
        calc
          -ρ^k≤ -(b*ρ^(m0+k)/(1-ρ)):=neg_le_neg hP
          _ = (cantorPrefix b ρ e-b*ρ^(m0+k)/(1-ρ))-cantorPrefix b ρ e:=by ring
          _≤x-cantorPrefix b ρ e:=sub_le_sub_right hL _
      · exact (sub_nonpos.mpr hR).trans (pow_nonneg hρ.le k)
    have hTime:|t-a|≤5*(ρ^k)^2:=by
      have hH: h (m0+k)=5*(ρ^(m0+k))^2:=by unfold h sourceGoodHorizon;rw [source_anchorRad_sq (by omega :1≤M)]
      have hP:(ρ^(m0+k))^2≤(ρ^k)^2:=by gcongr
      apply abs_le.mpr
      exact ⟨by linarith [hAt.1,hH],by linarith [hAt.2,sq_nonneg (ρ^k)]⟩
    change dist (renewalScalarPoint x,timeMake t) (center k w)<3*ρ^k
    rw [parabolic_dist]
    change max ‖renewalScalarPoint x-renewalScalarPoint (cantorPrefix b ρ e)‖ (√|t-a|)<_
    have hNorm:‖renewalScalarPoint x-renewalScalarPoint (cantorPrefix b ρ e)‖=|x-cantorPrefix b ρ e|:=by
      rw [EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_one,Real.norm_eq_abs,sq_abs,Real.sqrt_sq_eq_abs,renewalScalarPoint]
    rw [hNorm]
    refine max_lt_iff.mpr ⟨hX.trans_lt (by nlinarith [pow_pos hρ k]),?_⟩
    have hS:=Real.sq_sqrt (abs_nonneg (t-a))
    have hP0:=pow_pos hρ k
    have hS0:=Real.sqrt_nonneg |t-a|
    by_contra! hh
    nlinarith
  exact ⟨I,fun k=>inferInstance,center,D,by unfold D;positivity,hCount,hCover⟩

end Caloric.Actual
