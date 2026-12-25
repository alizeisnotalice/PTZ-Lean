import R210.ActualFineMixedAssembly
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2600000

def fineEnergyByNat (s:Spectrum) (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q)
    (hQb:∀ ξ,|Q ξ|≤1) (j m:ℕ):ℝ:=
  if h:m<j+2 then
    ∑ k:CoarseLabel j,
      ∫ x,(blockMass (blockIndex (⟨m,h⟩:ScaleLabel j))
      (fun i=>‖(fineSpectrum (bandSpectrum s Q hQ.continuous hQb j) (⟨m,h⟩:ScaleLabel j) i).inverse x‖^2) k)^2
  else 0

lemma fineEnergyByNat_nonneg (s:Spectrum) (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q) (hQb:∀ ξ,|Q ξ|≤1) (j m:ℕ):
    0≤fineEnergyByNat s Q hQ hQb j m:=by
  unfold fineEnergyByNat;split_ifs
  · exact sum_nonneg (fun k _=>integral_nonneg (fun _=>sq_nonneg _))
  · rfl

/-- Actual multiscale smooth disc patch fourth moment sum, with linear
rather than quadratic growth in the number of annular depths. -/
theorem actual_smooth_patch_annuli (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q)
    (hQb:∀ ξ,|Q ξ|≤1) (hQsup:∀ ξ,Q ξ≠0→1/4<ξ 1):
    ∃ C:ℝ,0≤C∧∀ (J:ℕ) (s:Spectrum),
    (∑ j∈Finset.Icc 7 J,∫ x,‖(bandSpectrum s Q hQ.continuous hQb j).inverse x‖^4)≤
      C*(J+2)*(∫ x,‖s.inverse x‖^4):=by
  obtain ⟨A,hA,HA⟩:=actual_dyadic_annular_receiver 272 (by norm_num)
  obtain ⟨D,hD,HD⟩:=actual_fine_mixed_bound Q hQ hQb hQsup
  refine ⟨A*D,mul_nonneg hA hD,?_⟩
  intro J s
  let E:=fineEnergyByNat s Q hQ hQb
  let F:=∫ x,‖s.inverse x‖^4
  have hE (j m:ℕ):0≤E j m:=fineEnergyByNat_nonneg s Q hQ hQb j m
  have hF:0≤F:=integral_nonneg (fun _=>pow_nonneg (norm_nonneg _) _)
  have H1:∀ j∈Finset.Icc 7 J,(∫ x,‖(bandSpectrum s Q hQ.continuous hQb j).inverse x‖^4)≤A*∑ m∈range (J+2),E j m:=by
    intro j hj
    have H:=HA j (bandSpectrum s Q hQ.continuous hQb j) (fun ξ h=>bandSpectrum_arc s Q hQ.continuous hQb hQsup j ξ h)
    have H2:(∑ m:ScaleLabel j,∑ k:CoarseLabel j,∫ x,
        (blockMass (blockIndex m) (fun i=>‖(fineSpectrum (bandSpectrum s Q hQ.continuous hQb j) m i).inverse x‖^2) k)^2)=
        ∑ m∈range (j+2),E j m:=by
      rw [←Fin.sum_univ_eq_sum_range (fun i:ℕ=>E j i)]
      apply sum_congr rfl
      intro m hm
      unfold E fineEnergyByNat
      rw [dif_pos m.isLt]
    rw [H2] at H
    have Hsub:range (j+2)⊆range (J+2):=range_mono (Nat.add_le_add_right (Finset.mem_Icc.mp hj).2 2)
    exact H.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg Hsub (fun m _ _=>hE j m)) hA)
  have Hm:∀ m:ℕ,(∑ j∈Finset.Icc 7 J,E j m)≤D*F:=by
    intro m
    let T:Finset ℕ:=(Finset.Icc 7 J).filter (fun j=>m<j+2)
    have hT:∀ j∈T,7≤j:=fun _ hj=>(Finset.mem_Icc.mp (mem_filter.mp hj).1).1
    let w:(j:{j//j∈T})→ScaleLabel j.val:=fun j=>⟨m, (Finset.mem_filter.mp (show j.val∈(Finset.Icc 7 J).filter (fun k=>m<k+2) from j.prop)).2⟩
    have H:=HD T hT w s
    have He:(∑ j∈Finset.Icc 7 J,E j m)=∑ j∈T,E j m:=by
      symm
      apply sum_subset (filter_subset _ _)
      intro j hj hj'
      have hn:¬m<j+2:=fun h=>hj' (mem_filter.mpr ⟨hj,h⟩)
      unfold E fineEnergyByNat
      rw [dif_neg hn]
    rw [He]
    have H3:(∑ j∈T,E j m)=∑ j:{j//j∈T},E j.val m:=by
      exact (sum_attach T (fun j=>E j m)).symm
    rw [H3]
    refine le_trans (le_of_eq ?_) H
    change ∑ j:{j//j∈T},E j.val m=_
    apply sum_congr rfl
    intro j hj
    unfold E fineEnergyByNat
    rw [dif_pos (show m<j.val+2 from (Finset.mem_filter.mp (show j.val∈(Finset.Icc 7 J).filter (fun k=>m<k+2) from j.prop)).2)]
  calc
    _≤∑ j∈Finset.Icc 7 J,A*∑ m∈range (J+2),E j m:=sum_le_sum H1
    _=A*(∑ m∈range (J+2),∑ j∈Finset.Icc 7 J,E j m):=by rw [←mul_sum,sum_comm]
    _≤A*(∑ _m∈range (J+2),D*F):=mul_le_mul_of_nonneg_left (sum_le_sum fun m _=>Hm m) hA
    _=_:=by rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add];unfold F;norm_num;ring

lemma finite_sum_fourth {ι:Type*} (U:Finset ι) (f:ι→ℂ):
    ‖∑ i∈U,f i‖^4≤(U.card:ℝ)^3*(∑ i∈U,‖f i‖^4):=by
  have H0:=pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le U f) 4
  have H1:=sq_sum_le_card_mul_sum_sq (s:=U) (f:=fun i=>‖f i‖)
  have H2:=sq_sum_le_card_mul_sum_sq (s:=U) (f:=fun i=>‖f i‖^2)
  have H3:=pow_le_pow_left₀ (sq_nonneg _) H1 2
  rw [←pow_mul,mul_pow] at H3
  norm_num only [Nat.reduceMul] at H3
  simp_rw [←pow_mul] at H2
  norm_num only [Nat.reduceMul] at H2
  refine H0.trans (H3.trans ?_)
  exact (mul_le_mul_of_nonneg_left H2 (sq_nonneg _)).trans_eq (by ring)

/-- True logarithmic smooth-disc upper for an actual fixed angular patch.
Here J is the dyadic depth, so the fourth moment grows at most (J+2)^4. -/
theorem actual_smooth_patch_upper (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q)
    (hQb:∀ ξ,|Q ξ|≤1) (hQsup:∀ ξ,Q ξ≠0→1/4<ξ 1):
    ∃ C:ℝ,0≤C∧∀ J (s:Spectrum),
      (∫ x,‖∑ j∈Finset.Icc 7 J,(bandSpectrum s Q hQ.continuous hQb j).inverse x‖^4)≤
        C*((J:ℝ)+2)^4*(∫ x,‖s.inverse x‖^4):=by
  obtain ⟨C,hC,H⟩:=actual_smooth_patch_annuli Q hQ hQb hQsup
  refine ⟨C,hC,?_⟩
  intro J s
  let U:=Finset.Icc 7 J
  let f:=fun j=>(bandSpectrum s Q hQ.continuous hQb j).inverse
  have HF:∀ j,Integrable (fun x=>‖f j x‖^4):=fun j=>square_norm_integrable (bandSpectrum s Q hQ.continuous hQb j).inverse_mem4
  have hS:MemLp (fun x=>∑ j∈U,f j x) 4 volume:=memLp_finset_sum _ (fun j _=>(bandSpectrum s Q hQ.continuous hQb j).inverse_mem4)
  have HC:(U.card:ℝ)≤(J:ℝ)+2:=by
    have Hc:U.card≤(range (J+1)).card:=Finset.card_le_card (fun j hj=>Finset.mem_range.mpr (by have H:=Finset.mem_Icc.mp hj;omega))
    rw [card_range] at Hc
    exact (Nat.cast_le.mpr Hc).trans (by norm_num <;> linarith)
  have H1:(∫ x,‖∑ j∈U,f j x‖^4)≤(U.card:ℝ)^3*(∑ j∈U,∫ x,‖f j x‖^4):=by
    rw [←integral_finset_sum _ (fun j _=>HF j),←integral_const_mul]
    exact integral_mono (square_norm_integrable hS) ((integrable_finset_sum _ (fun j _=>HF j)).const_mul _) (fun x=>finite_sum_fourth U (fun j=>f j x))
  have H2:=H J s
  change (∑ j∈U,∫ x,‖f j x‖^4)≤C*(J+2)*(∫ x,‖s.inverse x‖^4) at H2
  have H3:=pow_le_pow_left₀ (Nat.cast_nonneg _) HC 3
  have hG:0≤∑ j∈U,∫ x,‖f j x‖^4:=sum_nonneg (fun j _=>integral_nonneg (fun _=>pow_nonneg (norm_nonneg _) _))
  exact H1.trans ((mul_le_mul H3 H2 hG (by positivity)).trans_eq (by ring))

end
end R210.Actual
