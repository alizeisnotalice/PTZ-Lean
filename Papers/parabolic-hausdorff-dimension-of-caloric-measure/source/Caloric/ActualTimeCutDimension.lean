import Caloric.ActualTransverseDimCover

/-! Literal single time cut: exact spatial Cantor prefixes and same
bounded transverse mesh give n+1/M, rather than the upper n+2/M
for bad-scale irregular onset times. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real
set_option maxHeartbeats 1600000

theorem sourceRho_timecut_power {M:ℕ}(hM:1≤M)(n:ℕ):
    ((2:ℝ)*2^(M*n))*contractRho M^((n:ℝ)+1/(M:ℝ))=1:=by
  have hρ:0<contractRho M:=by unfold contractRho;positivity
  have he1:contractRho M^(1/(M:ℝ))=1/2:=by
    unfold contractRho
    rw [←Real.rpow_natCast_mul (by positivity :0≤(2:ℝ)⁻¹)]
    have he:(M:ℝ)*(1/(M:ℝ))=1:=by field_simp [(show (M:ℝ)≠0 by exact_mod_cast (show M≠0 by omega))]
    rw [he];norm_num
  rw [Real.rpow_add hρ,he1,Real.rpow_natCast]
  have he:contractRho M^n=((2:ℝ)^(M*n))⁻¹:=by
    unfold contractRho;rw [←pow_mul,inv_pow]
  rw [he]
  field_simp

theorem actual_source_timecut_product_dim {M:ℕ}(hM:19≤M)(T:ℝ)(n N:ℕ):
    dimH ((renewalPhysicalCantor (contractRho M)×ˢ{timeMake T})×ˢactualBoundedTransverse n N)≤
      ENNReal.ofReal ((n:ℝ)+1/(M:ℝ)):=by
  let ρ:=contractRho M
  have hρ:0<ρ:=(sourceListRho_bounds hM).1
  have hρ1:ρ<1:=(sourceListRho_bounds hM).2.1.trans_lt (by norm_num)
  let I(k:ℕ):Type:=(Fin k→Bool)×actualTransverseGridIndex n N M k
  letI(k:ℕ):Fintype (I k):=inferInstanceAs (Fintype ((Fin k→Bool)×actualTransverseGridIndex n N M k))
  let R:ℝ:=n+4
  let D:ℝ:=((2*N+1:ℕ):ℝ)^n
  let Q:ℝ:=2*2^(M*n)
  have hCard(k:ℕ):(Fintype.card (I k):ℝ)≤D*Q^k:=by
    unfold I D Q
    rw [Fintype.card_prod,Nat.cast_mul,actual_transverse_grid_card,
      Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,mul_pow]
    exact le_of_eq (by ring)
  let b:ℝ:=(1/2:ℝ)^18
  let center(k:ℕ)(w:I k):SpaceTime 1×Spatial n:=
    ((renewalScalarPoint (cantorPrefix b ρ w.1),timeMake T),actualTransverseGridPoint w.2)
  have hCover(k:ℕ):(renewalPhysicalCantor ρ×ˢ{timeMake T})×ˢactualBoundedTransverse n N⊆
      ⋃w:I k,ball (center k w) (R*ρ^k):=by
    rintro ⟨⟨z,t⟩,x⟩ ⟨⟨hz,ht⟩,hx⟩
    change z∈renewalPhysicalCantor ρ at hz
    have ht':t=timeMake T:=ht
    subst t
    rw [renewalPhysicalCantor_partition (k:=k)] at hz
    obtain ⟨e,he⟩:=mem_iUnion.mp hz
    change z∈renewalScalarPoint '' cantorPiece b ρ e at he
    obtain ⟨y,hy,rfl⟩:=he
    have hB:=cantorPiece_subset_box (show 0≤b by unfold b;positivity) hρ.le hρ1 e hy
    have hRat:b/(1-ρ)≤1:=by
      have h:ρ≤(1/2:ℝ)^8:=(sourceListRho_bounds hM).2.1
      apply (div_le_one (by linarith)).2
      dsimp [b];norm_num at h ⊢;linarith
    have hP0:0≤ρ^k:=pow_nonneg hρ.le k
    have hP:b*ρ^k/(1-ρ)≤ρ^k:=by
      rw [show b*ρ^k/(1-ρ)=b/(1-ρ)*ρ^k by ring]
      exact mul_le_of_le_one_left hP0 hRat
    have hX:|y-cantorPrefix b ρ e|≤ρ^k:=by
      apply abs_le.mpr
      refine ⟨?_,(sub_nonpos.mpr hB.2).trans hP0⟩
      calc
        -ρ^k≤ -(b*ρ^k/(1-ρ)):=neg_le_neg hP
        _=(cantorPrefix b ρ e-b*ρ^k/(1-ρ))-cantorPrefix b ρ e:=by ring
        _≤_:=sub_le_sub_right hB.1 _
    obtain ⟨g,hg⟩:=mem_iUnion.mp (actual_transverse_grid_cover n N M k hx)
    refine mem_iUnion.2 ⟨(e,g),?_⟩
    change dist ((renewalScalarPoint y,timeMake T),x)
      ((renewalScalarPoint (cantorPrefix b ρ e),timeMake T),actualTransverseGridPoint g)<R*ρ^k
    rw [Prod.dist_eq,max_lt_iff,parabolic_dist]
    have hNorm:‖renewalScalarPoint y-renewalScalarPoint (cantorPrefix b ρ e)‖=|y-cantorPrefix b ρ e|:=by
      rw [EuclideanSpace.norm_eq]
      simp [Real.norm_eq_abs,sq_abs,Real.sqrt_sq_eq_abs,renewalScalarPoint]
    change max ‖renewalScalarPoint y-renewalScalarPoint (cantorPrefix b ρ e)‖
      (√|T-T|)<R*ρ^k ∧ dist x (actualTransverseGridPoint g)<R*ρ^k
    rw [hNorm,sub_self,abs_zero,Real.sqrt_zero,max_eq_left (abs_nonneg (y-cantorPrefix b ρ e))]
    change dist x (actualTransverseGridPoint g)<(n+1:ℝ)*ρ^k at hg
    have hpos:=pow_pos hρ k
    exact ⟨hX.trans_lt (by unfold R;nlinarith [show 0≤(n:ℝ) from Nat.cast_nonneg n]),
      hg.trans (by unfold R;linarith)⟩
  let s:ℝ≥0:=Real.toNNReal ((n:ℝ)+1/(M:ℝ))
  have hs:(s:ℝ)=(n:ℝ)+1/(M:ℝ):=Real.coe_toNNReal _ (by positivity)
  have hBalance:Q*ρ^(s:ℝ)≤1:=by rw [hs,show Q=2*2^(M*n) from rfl,sourceRho_timecut_power (by omega :1≤M)]
  have hDim:=actual_geometric_cover_dim hρ hρ1 (show 0<R by unfold R;positivity)
    (show 0≤D by unfold D;positivity) (show 0≤Q by unfold Q;positivity)
    hBalance center hCard hCover
  rwa [←ENNReal.ofReal_coe_nnreal,hs] at hDim

theorem actual_source_timecuts_dim {M:ℕ}(hM:19≤M)(T:ℕ→ℝ)(n N:ℕ)(i:Fin (n+1)):
    dimH (⋃j:ℕ,actualCoordinateMerge i ''
      ((renewalPhysicalCantor (contractRho M)×ˢ{timeMake (T j)})×ˢactualBoundedTransverse n N))≤
      ENNReal.ofReal ((n:ℝ)+1/(M:ℝ)):=by
  rw [dimH_iUnion]
  exact iSup_le fun j=>((actualCoordinateMerge_lipschitz i).dimH_image_le _).trans
    (actual_source_timecut_product_dim hM (T j) n N)

end Caloric.Actual
