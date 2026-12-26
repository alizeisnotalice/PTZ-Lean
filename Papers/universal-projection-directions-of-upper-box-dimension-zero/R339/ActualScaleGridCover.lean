import R339.ActualHausdorffGridCover
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 3500000

/-- The genuine Hausdorff-to-dyadic-cover bridge. Arbitrary set of
dimension <u, all sufficiently fine base-b dyadic scales; grouped
families are finite and each cardinal satisfies the required threshold,
with no assumed existence of finite dyadic covers. -/
theorem actual_dimension_grid_cover {d B:ℕ}(hB:0<B)(E:Set (Param d))(u:NNReal)
    (hdim:dimH E<(u:ℝ≥0∞))(J:ℕ):
    ∃F:ℕ→Finset (Lattice d),E⊆⋃j,gridUnion (baseScale B (J+j)) (F j) ∧
      ∀j,(F j).card ≤ (baseScale B (J+j))^(-(u:ℝ)):=by
  have hu:0<(u:ℝ):=by
    have H:0<(u:ℝ≥0∞):=(zero_le _).trans_lt hdim
    exact_mod_cast H
  let C:ℝ≥0∞:=(5:ℝ≥0∞)^d*(ENNReal.ofReal ((dyScale B)⁻¹))^(u:ℝ)
  have hC0:C≠0:=by
    unfold C
    exact mul_ne_zero (pow_ne_zero _ (by norm_num))
      ((ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr (dyScale_pos B))) ENNReal.ofReal_ne_top).ne')
  have hCT:C≠⊤:=by
    unfold C
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num)) (ENNReal.rpow_ne_top_of_nonneg hu.le ENNReal.ofReal_ne_top)
  let ε:ℝ≥0∞:=((4:ℝ≥0∞)*C)⁻¹
  have hε:0<ε:=ENNReal.inv_pos.mpr (ENNReal.mul_ne_top (by norm_num) hCT)
  obtain ⟨S,hS,hD,hCost⟩:=exists_small_diameter_cover E u hdim
    (ENNReal.ofReal_pos.mpr (baseScale_pos B J)) hε
  let e:ℕ→ℝ:=fun n=>dyScale (n+3)
  have he:∀n,0<e n:=fun n=>dyScale_pos _
  choose v hv Q hQ hQC using fun n=>small_cover_with_cost hB u hu (S n) (hD n) (e n) (he n)
  let cost:ℕ→ℝ≥0∞:=fun n=>(Q n).card*(ENNReal.ofReal (baseScale B (v n)))^(u:ℝ)
  have hESum:(∑'n,ENNReal.ofReal (e n))=1/4:=by
    have hES:Summable e:=by
      unfold e dyScale
      simp_rw [pow_add]
      exact (summable_geometric_of_lt_one (by norm_num:0≤((2:ℝ)⁻¹)) (by norm_num:((2:ℝ)⁻¹)<1)).mul_right _
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun n=>(he n).le) hES]
    unfold e dyScale
    simp_rw [pow_add]
    rw [tsum_mul_right,tsum_geometric_of_lt_one (by norm_num:0≤((2:ℝ)⁻¹)) (by norm_num:((2:ℝ)⁻¹)<1)]
    norm_num
    rw [one_div,ENNReal.ofReal_inv_of_pos (by norm_num:0<(4:ℝ))]
    norm_num
  have hTot:(∑'n,cost n)≤ 1:=by
    refine (ENNReal.tsum_le_tsum hQC).trans ?_
    rw [ENNReal.tsum_add,ENNReal.tsum_mul_left,hESum]
    have h1:C*ε=1/4:=by
      unfold ε
      rw [ENNReal.mul_inv (Or.inr hCT) (Or.inr hC0),←mul_assoc,mul_comm C ((4:ℝ≥0∞)⁻¹),mul_assoc,
        ENNReal.mul_inv_cancel hC0 hCT,mul_one]
      norm_num
    calc
      _≤ C*ε+1/4:=add_le_add_right (mul_le_mul_left' hCost.le _) _
      _≤ 1:=by
        rw [h1]
        have h:ENNReal.ofReal (1/4:ℝ)=1/4:=by
          rw [one_div,ENNReal.ofReal_inv_of_pos (by norm_num:0<(4:ℝ))]
          norm_num
        rw [←h,←ENNReal.ofReal_add (by norm_num:0≤(1/4:ℝ)) (by norm_num:0≤(1/4:ℝ)),←ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hTotFin:(∑'n,cost n)≠⊤:=ne_top_of_le_ne_top (by norm_num) hTot
  let I:ℕ→Set ℕ:=fun j=>{n|v n=J+j ∧ (Q n).Nonempty}
  have hIF:∀j,(I j).Finite:=by
    intro j
    have hp:0<(ENNReal.ofReal (baseScale B (J+j)))^(u:ℝ):=
      ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (baseScale_pos B (J+j))) ENNReal.ofReal_ne_top
    refine (ENNReal.finite_const_le_of_tsum_ne_top hTotFin hp.ne').subset ?_
    intro n hn
    change _≤ cost n
    unfold cost
    rw [hn.1]
    have hcard:1≤((Q n).card:ℝ≥0∞):=by exact_mod_cast Finset.card_pos.mpr hn.2
    exact le_mul_of_one_le_left' hcard
  let F:ℕ→Finset (Lattice d):=fun j=>(hIF j).toFinset.biUnion Q
  refine ⟨F,?_ ,?_⟩
  · intro x hx
    obtain ⟨n,hn⟩:=mem_iUnion.mp (hS hx)
    obtain ⟨p,hp⟩:=mem_iUnion.mp (hQ n hn)
    obtain ⟨hpQ,hpCell⟩:=mem_iUnion.mp hp
    let j:=v n-J
    have he:v n=J+j:=(Nat.add_sub_of_le (hv n)).symm
    have hnI:n∈(hIF j).toFinset:=(Set.Finite.mem_toFinset (hIF j)).mpr ⟨he,⟨p,hpQ⟩⟩
    have hpF:p∈F j:=Finset.mem_biUnion.mpr ⟨n,hnI,hpQ⟩
    rw [he] at hpCell
    exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨p,mem_iUnion.mpr ⟨hpF,hpCell⟩⟩⟩
  · intro j
    let q:ℝ≥0∞:=ENNReal.ofReal (baseScale B (J+j))
    have hq0:q≠0:=(ENNReal.ofReal_pos.mpr (baseScale_pos B _)).ne'
    have hqT:q≠⊤:=ENNReal.ofReal_ne_top
    have hqPow0:q^(u:ℝ)≠0:=(ENNReal.rpow_pos (pos_iff_ne_zero.mpr hq0) hqT).ne'
    have hqPowT:q^(u:ℝ)≠⊤:=ENNReal.rpow_ne_top_of_nonneg hu.le hqT
    have hCard:((F j).card:ℝ≥0∞)*q^(u:ℝ)≤ 1:=by
      calc
        _≤((∑n∈(hIF j).toFinset,(Q n).card:ℕ):ℝ≥0∞)*q^(u:ℝ):=
          mul_le_mul_right' (by exact_mod_cast Finset.card_biUnion_le) _
        _=∑n∈(hIF j).toFinset,cost n:=by
          push_cast
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro n hn
          unfold cost
          rw [((Set.Finite.mem_toFinset (hIF j)).mp hn).1]
        _≤∑'n,cost n:=ENNReal.sum_le_tsum _
        _≤ 1:=hTot
    have hC':((F j).card:ℝ≥0∞)≤(q^(u:ℝ))⁻¹:=
      (ENNReal.le_div_iff_mul_le (Or.inl hqPow0) (Or.inl hqPowT)).mpr hCard |>.trans_eq (one_div _)
    rw [←ENNReal.rpow_neg] at hC'
    have hFin:q^(-(u:ℝ))≠⊤:=by rw [ENNReal.rpow_neg,ENNReal.inv_ne_top];exact hqPow0
    have hReal:=ENNReal.toReal_mono hFin hC'
    rw [ENNReal.toReal_natCast,←ENNReal.toReal_rpow,ENNReal.toReal_ofReal (baseScale_pos B _).le] at hReal
    exact hReal

end
end R339.Actual
