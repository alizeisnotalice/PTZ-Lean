import R324.ActualShortOffsetDecayLp
import R324.PositiveMomentSummation
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3300000
def shortRootBudget (m:ℕ)(u:ℝ):ℝ≥0∞:=
  (1-(ENNReal.ofReal (1/2:ℝ))^u)⁻¹+(8*m:ℕ)+(1-circularEnergyRatio^u)⁻¹
lemma shortOffsetFactor_low_exact (m:ℕ){j:ℤ}(hj:j<0):
    shortOffsetFactor m j=(ENNReal.ofReal (1/2:ℝ))^((-j).toNat):=by
  unfold shortOffsetFactor
  rw [if_pos hj,show j=-(((-j).toNat:ℕ):ℤ) by omega,zpow_neg,zpow_natCast,←inv_pow,
    ENNReal.ofReal_pow (by norm_num:0≤(2:ℝ)⁻¹)]
  norm_num
  rw [max_eq_left (by omega)]
lemma shortOffsetFactor_high_exact (m:ℕ){j:ℤ}(hj:((8*m:ℕ):ℤ)≤j):
    shortOffsetFactor m j=circularEnergyRatio^((j-(8*m:ℕ)).toNat):=by
  unfold shortOffsetFactor
  rw [if_neg (by omega),if_neg (by omega)]
  let l:ℕ:=(j-(8*m:ℕ)).toNat
  have he:j=(8*m:ℕ)+(l:ℤ):=by omega
  rw [he,zpow_add₀ shortQReal_pos.ne',zpow_natCast,zpow_natCast,
    ENNReal.ofReal_mul (pow_nonneg shortQReal_pos.le _),ENNReal.ofReal_pow shortQReal_pos.le,
    ENNReal.ofReal_pow shortQReal_pos.le,←mul_assoc]
  rw [show ((8*m:ℕ):ℤ)+(l:ℤ)-(8*m:ℕ)=(l:ℤ) by omega,Int.toNat_natCast]
  change ((2:ℝ≥0∞)^m*circularEnergyRatio^(8*m))*circularEnergyRatio^l=_
  rw [circularEnergy_ratio_cancel,one_mul]
lemma shortRootBudget_finite (m:ℕ){u:ℝ}(hu:0<u):shortRootBudget m u≠⊤:=by
  have h1:(ENNReal.ofReal (1/2:ℝ))^u<1:=by
    rw [←ENNReal.one_rpow u]
    exact ENNReal.rpow_lt_rpow (by norm_num) hu
  have h2:circularEnergyRatio^u<1:=by
    rw [←ENNReal.one_rpow u]
    apply ENNReal.rpow_lt_rpow _ hu
    unfold circularEnergyRatio
    exact ENNReal.ofReal_lt_one.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  unfold shortRootBudget
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt h1)),ENNReal.natCast_ne_top _⟩,
    ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt h2))⟩
theorem short_offset_power_sum (m:ℕ)(S:Finset ℤ){u:ℝ}(hu:0<u):
    ∑h∈S,(shortOffsetFactor m h)^u≤shortRootBudget m u:=by
  let H:ℤ:=(8*m:ℕ)
  let F:=fun j:ℤ=>(shortOffsetFactor m j)^u
  let L:=S.filter (fun j=>j<0)
  let T:=S.filter (fun j=>¬j<0)
  let M:=T.filter (fun j=>j<H)
  let R:=T.filter (fun j=>¬j<H)
  have h1:(∑j∈L,F j)+(∑j∈T,F j)=∑j∈S,F j:=Finset.sum_filter_add_sum_filter_not S _ F
  have h2:(∑j∈M,F j)+(∑j∈R,F j)=∑j∈T,F j:=Finset.sum_filter_add_sum_filter_not T _ F
  let q:ℝ≥0∞:=(ENNReal.ofReal (1/2:ℝ))^u
  let b:ℤ→ℝ≥0∞:=fun j=>q^(j.toNat)
  let L':Finset ℤ:=L.image (fun j=>-j)
  have hLe:∑j∈L,F j=∑j∈L',b j:=by
    unfold L'
    rw [Finset.sum_image (fun x _ y _ h=>neg_injective h)]
    apply Finset.sum_congr rfl
    intro j hj
    have hj0: j<0:=(Finset.mem_filter.mp hj).2
    unfold F b q
    rw [shortOffsetFactor_low_exact m hj0,←ENNReal.rpow_natCast,←ENNReal.rpow_mul,
      ←ENNReal.rpow_natCast,←ENNReal.rpow_mul]
    congr 1
    ring
  have hL:∑j∈L,F j≤(1-q)⁻¹:=by
    rw [hLe]
    have he:L'.filter (fun j=>¬j<0)=L':=Finset.filter_eq_self.mpr (fun j hj=>by
      obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hj
      have h0: k<0:=(Finset.mem_filter.mp hk).2
      omega)
    have hh:=dyadic_high_sum b L' 0 1 q (fun j _=>by simp [b])
    rw [he,one_mul] at hh
    exact hh
  have hMcard:M.card≤8*m:=by
    have he:M⊆Finset.Ico (0:ℤ) H:=by
      intro j hj
      exact Finset.mem_Ico.mpr ⟨le_of_not_gt (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2,(Finset.mem_filter.mp hj).2⟩
    exact (Finset.card_le_card he).trans_eq (by rw [Int.card_Ico];unfold H;omega)
  have hM:∑j∈M,F j≤(8*m:ℕ):=by
    have he:∀j∈M,F j=1:=by
      intro j hj
      have hj0:¬j<0:=(Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
      have hjH:j<H:=(Finset.mem_filter.mp hj).2
      unfold F shortOffsetFactor
      rw [if_neg hj0,if_pos hjH,ENNReal.one_rpow]
    rw [Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast hMcard
  have hR:∑j∈R,F j≤(1-circularEnergyRatio^u)⁻¹:=by
    have hh:=dyadic_high_sum F T H 1 (circularEnergyRatio^u) (fun j hj=>by
      unfold F
      rw [shortOffsetFactor_high_exact m hj,one_mul,←ENNReal.rpow_natCast,←ENNReal.rpow_mul,←ENNReal.rpow_natCast,←ENNReal.rpow_mul]
      apply le_of_eq
      congr 1
      ring)
    simpa [R] using hh
  unfold shortRootBudget
  rw [←h1,←h2,←add_assoc]
  exact add_le_add (add_le_add hL hM) hR
end
end R324
