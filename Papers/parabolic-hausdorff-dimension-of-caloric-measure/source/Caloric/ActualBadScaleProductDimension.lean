import Caloric.ActualBadScaleCoverInterface
import Caloric.ActualTransverseDimCover

/-! Literal (n+1)-space-time bad scale exceptional dimension.
Uses actual same-scale transverse covers instead of an invalid
general Hausdorff dimension product inequality. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real
set_option maxHeartbeats 1500000

theorem sourceRho_product_power {M:ℕ}(hM:1≤M)(n:ℕ):
    ((4:ℝ)*2^(M*n))*contractRho M^((n:ℝ)+2/(M:ℝ))=1:=by
  have hρ:0<contractRho M:=by unfold contractRho;positivity
  rw [Real.rpow_add hρ,sourceRho_critical_power hM,Real.rpow_natCast]
  have he:contractRho M^n=((2:ℝ)^(M*n))⁻¹:=by
    unfold contractRho
    rw [←pow_mul,inv_pow]
  rw [he]
  field_simp

theorem actual_source_bad_product_dim {M:ℕ}(hM:19≤M)(v:ℕ→ℤ→ℝ)
    (hSep:∀i j k,j<k→26*anchorRad (2*sourceListK M) i≤v i k-v i j)
    (L U:ℝ)(m0 n N:ℕ):
    dimH (sourceBadCarrier M v L U m0×ˢactualBoundedTransverse n N)≤
      ENNReal.ofReal ((n:ℝ)+2/(M:ℝ)):=by
  obtain ⟨I,F,C,D,hD,hCount,hCov⟩:=actual_source_bad_plane_cover hM v hSep L U m0
  letI(k:ℕ):Fintype (I k):=F k
  let J(k:ℕ):Type:=I k×actualTransverseGridIndex n N M k
  letI(k:ℕ):Fintype (J k):=inferInstanceAs (Fintype (I k×actualTransverseGridIndex n N M k))
  let E:ℝ:=D*((2*N+1:ℕ):ℝ)^n
  let Q:ℝ:=4*2^(M*n)
  let ρ:=contractRho M
  let R:ℝ:=(n:ℝ)+4
  have hρ:0<ρ:=(sourceListRho_bounds hM).1
  have hρ1:ρ<1:=(sourceListRho_bounds hM).2.1.trans_lt (by norm_num)
  have hE:0≤E:=by unfold E;positivity
  have hQ:0≤Q:=by unfold Q;positivity
  have hCard(k:ℕ):(Fintype.card (J k):ℝ)≤E*Q^k:=by
    unfold J E Q
    rw [Fintype.card_prod,Nat.cast_mul,actual_transverse_grid_card]
    calc
      _≤D*4^k*(((2*N+1:ℕ):ℝ)^n*((2:ℝ)^(M*n))^k):=
        mul_le_mul_of_nonneg_right (hCount k) (by positivity)
      _=_:=by rw [mul_pow];ring
  let center(k:ℕ)(w:J k):SpaceTime 1×Spatial n:=(C k w.1,actualTransverseGridPoint w.2)
  have hCover(k:ℕ):sourceBadCarrier M v L U m0×ˢactualBoundedTransverse n N⊆
      ⋃w:J k,ball (center k w) (R*ρ^k):=by
    rintro ⟨z,x⟩ ⟨hz,hx⟩
    obtain ⟨i,hi⟩:=mem_iUnion.mp (hCov k hz)
    obtain ⟨e,he⟩:=mem_iUnion.mp (actual_transverse_grid_cover n N M k hx)
    refine mem_iUnion.2 ⟨⟨i,e⟩,?_⟩
    change dist (z,x) (C k i,actualTransverseGridPoint e)<R*ρ^k
    rw [Prod.dist_eq,max_lt_iff]
    change dist z (C k i)<3*ρ^k at hi
    change dist x (actualTransverseGridPoint e)<(n+1:ℝ)*ρ^k at he
    have hP:=pow_pos hρ k
    exact ⟨hi.trans (by unfold R; nlinarith [show 0≤(n:ℝ) from Nat.cast_nonneg n]),
      he.trans (by unfold R;linarith)⟩
  let s:ℝ≥0:=Real.toNNReal ((n:ℝ)+2/(M:ℝ))
  have hs:(s:ℝ)=(n:ℝ)+2/(M:ℝ):=Real.coe_toNNReal _ (by positivity)
  have hBalance:Q*ρ^(s:ℝ)≤1:=by
    rw [hs,show Q=4*2^(M*n) from rfl,sourceRho_product_power (by omega :1≤M)]
  have hDim:=actual_geometric_cover_dim hρ hρ1 (show 0<R by unfold R;positivity) hE hQ hBalance center hCard hCover
  rwa [←ENNReal.ofReal_coe_nnreal,hs] at hDim

theorem actual_source_bad_coordinate_dim {M:ℕ}(hM:19≤M)(v:ℕ→ℤ→ℝ)
    (hSep:∀i j k,j<k→26*anchorRad (2*sourceListK M) i≤v i k-v i j)
    (L U:ℝ)(m0 n N:ℕ)(i:Fin (n+1)):
    dimH (actualCoordinateMerge i ''
      (sourceBadCarrier M v L U m0×ˢactualBoundedTransverse n N))≤
      ENNReal.ofReal ((n:ℝ)+2/(M:ℝ)):=
  ((actualCoordinateMerge_lipschitz i).dimH_image_le _).trans
    (actual_source_bad_product_dim hM v hSep L U m0 n N)

theorem actual_source_bad_countable_dim {M:ℕ}(hM:19≤M)(v:ℕ→ℤ→ℝ)
    (hSep:∀i j k,j<k→26*anchorRad (2*sourceListK M) i≤v i k-v i j)
    (L U:ℝ)(n N:ℕ)(i:Fin (n+1)):
    dimH (⋃m0:ℕ,actualCoordinateMerge i ''
      (sourceBadCarrier M v L U m0×ˢactualBoundedTransverse n N))≤
      ENNReal.ofReal ((n:ℝ)+2/(M:ℝ)):=by
  rw [dimH_iUnion]
  exact iSup_le fun m0=>actual_source_bad_coordinate_dim hM v hSep L U m0 n N i

end Caloric.Actual
