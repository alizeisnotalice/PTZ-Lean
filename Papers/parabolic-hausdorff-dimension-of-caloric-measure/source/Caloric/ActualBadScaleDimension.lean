import Caloric.ActualBadScaleCount
import Caloric.ActualGeometricCoverDimension
import Caloric.ActualListSourceScale
import Caloric.ActualRenewalPhysicalCantor

/-! Exact source bad time × spatial Cantor in the parabolic metric.
Uniform critical Hausdorff cost with 2^m true retained onsets and
2^m actual spatial prefixes. Both orientations, via reflected onsets. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real
set_option maxHeartbeats 2000000

def sourceGoodHorizon (M m:ℕ):ℝ:=5*anchorRad (2*sourceListK M) m

theorem source_anchorRad_sq {M:ℕ}(hM:1≤M)(m:ℕ):
    anchorRad (2*sourceListK M) m=((contractRho M)^m)^2:=by
  unfold anchorRad contractRho
  rw [sourceListB_eq hM]
  push_cast
  simp only [inv_pow,←pow_mul]
  congr 1
  ring

theorem sourceGoodHorizon_antitone {M:ℕ}(hM:19≤M):Antitone (sourceGoodHorizon M):=by
  intro i j hij
  have hρ:0<contractRho M:=(sourceListRho_bounds hM).1
  have hρ1:contractRho M≤1:=(sourceListRho_bounds hM).2.1.trans (by norm_num)
  unfold sourceGoodHorizon
  rw [source_anchorRad_sq (by omega : 1≤M),source_anchorRad_sq (by omega : 1≤M)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg hρ.le _)
    (pow_le_pow_of_le_one hρ.le hρ1 hij) 2) (by norm_num)

theorem sourceGoodHorizon_width {M:ℕ}(hM:19≤M)(m:ℕ):
    sourceGoodHorizon M m+sourceGoodHorizon M (m+1)<26*anchorRad (2*sourceListK M) m:=by
  have hR:=anchorRad_pos (show 0<2*sourceListK M by have:=sourceListK_ge16 hM;omega) m
  have hMono:=sourceGoodHorizon_antitone hM (Nat.le_succ m)
  unfold sourceGoodHorizon at *
  linarith

def actualOrientedOnsets (c:Clock)(B:ℕ)(u:ℕ→ℤ→ℝ):ℕ→ℤ→ℝ:=
  match c with
  | .forward=>u
  | .backward=>fun i j=>-(u i (-j)+anchorRad B i)

def actualOrientedTime (c:Clock)(T:ℝ):ℝ:=
  match c with | .forward=>T | .backward=>-T

theorem actual_oriented_onset_sep {B:ℕ}{u:ℕ→ℤ→ℝ}
    (h:∀i j k,j<k→26*anchorRad B i≤u i k-u i j)(c:Clock):
    ∀i j k,j<k→26*anchorRad B i≤actualOrientedOnsets c B u i k-actualOrientedOnsets c B u i j:=by
  intro i j k hjk
  cases c
  · have hh:=h i (-k) (-j) (by linarith)
    unfold actualOrientedOnsets
    linarith
  · exact h i j k hjk

theorem actual_good_scale_iff_not_bad {M:ℕ}(c:Clock)(u:ℕ→ℤ→ℝ)(m:ℕ)(T:ℝ):
    actualGoodScale c (2*sourceListK M) u m T↔
      ¬onsetBad (actualOrientedOnsets c (2*sourceListK M) u) (sourceGoodHorizon M) m
        (actualOrientedTime c T):=by
  cases c
  · constructor
    · intro hg
      rintro ⟨i,hi,j,hj⟩
      change -T≤-(u i (-j)+anchorRad (2*sourceListK M) i) ∧
        -(u i (-j)+anchorRad (2*sourceListK M) i)≤-T+5*anchorRad (2*sourceListK M) m at hj
      exact hg i hi (-j) ⟨by linarith [hj.2],by linarith [hj.1]⟩
    · intro h i hi j
      intro hj
      apply h
      refine ⟨i,hi,-j,?_⟩
      change -T≤-(u i (-(-j))+anchorRad (2*sourceListK M) i) ∧
        -(u i (-(-j))+anchorRad (2*sourceListK M) i)≤-T+5*anchorRad (2*sourceListK M) m
      rw [neg_neg]
      exact ⟨by linarith [hj.2],by linarith [hj.1]⟩
  · simp [actualGoodScale,onsetBad,actualOrientedOnsets,sourceGoodHorizon,actualOrientedTime]

def allBadTimes (v:ℕ→ℤ→ℝ)(h:ℕ→ℝ)(L U:ℝ)(m0:ℕ):Set ℝ:=
  {t|t∈Icc L U∧∀m≥m0,onsetBad v h m t}

theorem allBadTimes_stage {v:ℕ→ℤ→ℝ}{h:ℕ→ℝ}{L U:ℝ}{m0 m:ℕ}:
    allBadTimes v h L U m0⊆badTimeStage v h L U m0 m:=by
  intro t ht
  exact ⟨ht.1,fun k hk _=>ht.2 k hk⟩

theorem sourceRho_critical_power {M:ℕ}(hM:1≤M):
    contractRho M^(2/(M:ℝ))=1/4:=by
  unfold contractRho
  rw [←Real.rpow_natCast_mul (by positivity :0≤(2:ℝ)⁻¹)]
  have hM0:(M:ℝ)≠0:=by exact_mod_cast (show M≠0 by omega)
  have he:(M:ℝ)*(2/(M:ℝ))=2:=by field_simp
  rw [he]
  norm_num

def sourceBadCarrier (M:ℕ)(v:ℕ→ℤ→ℝ)(L U:ℝ)(m0:ℕ):Set (SpaceTime 1):=
  renewalPhysicalCantor (contractRho M)×ˢ
    (timeMake '' allBadTimes v (sourceGoodHorizon M) L U m0)

theorem actual_source_bad_plane_dim {M:ℕ}(hM:19≤M)(v:ℕ→ℤ→ℝ)
    (hSep:∀i j k,j<k→26*anchorRad (2*sourceListK M) i≤v i k-v i j)
    (L U:ℝ)(m0:ℕ):
    dimH (sourceBadCarrier M v L U m0)≤ENNReal.ofReal (2/(M:ℝ)):=by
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
  let s:ℝ≥0:=Real.toNNReal (2/(M:ℝ))
  have hs:(s:ℝ)=2/(M:ℝ):=Real.coe_toNNReal _ (by positivity)
  have hBal:(4:ℝ)*ρ^(s:ℝ)≤1:=by rw [hs,sourceRho_critical_power (by omega :1≤M)];norm_num
  have hD:0≤D:=by unfold D;positivity
  have hDim:=actual_geometric_cover_dim hρ hρ1 (by norm_num :0<(3:ℝ)) hD (by norm_num :0≤(4:ℝ))
    hBal center hCount hCover
  rwa [←ENNReal.ofReal_coe_nnreal,hs] at hDim

end Caloric.Actual
