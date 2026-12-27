import Caloric.PackingScales
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Literal size/spacing exponents used by the actual packing construction.
Uncompiled source-only during the independently owned harmonic slot. -/
noncomputable section
open scoped NNReal ENNReal Topology BigOperators
namespace Caloric.Actual
open Set Filter Real

private theorem packNat_le_twoPow (k:ℕ) : k≤2^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    have hp : 0<2^k := pow_pos (by decide) _
    omega

theorem packA_ge_sq (k:ℕ) : k^2≤packA k := by
  cases k with
  | zero => simp [packA]
  | succ k =>
    rw [packA_succ]
    exact (packNat_le_twoPow ((k+1)^2)).trans (Nat.le_add_left _ _)

theorem packAstep_tendsto : Tendsto (fun k:ℕ=>(packAstep k:ℝ)) atTop atTop := by
  apply tendsto_atTop_mono (f:=fun k:ℕ=>(k:ℝ)) (fun k=>?_ ) (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h : k≤(k+1)^2 := by nlinarith
  exact_mod_cast (h.trans (packNat_le_twoPow ((k+1)^2)))

theorem packR_rpow (n k:ℕ) : packR n k =
    (2:ℝ)^((k:ℝ)-((n:ℝ)+2)*(packA k:ℝ)) := by
  rw [packR,←Real.rpow_intCast]
  push_cast
  ring_nf

theorem packP_rpow (n k:ℕ) : (packP n k:ℝ)=
    (2:ℝ)^((n:ℝ)*((n:ℝ)+2)*(packA k:ℝ)) := by
  rw [packP]
  push_cast
  rw [←Real.rpow_natCast]
  push_cast
  ring_nf

theorem packV_rpow (n k:ℕ) : packV n k =
    (2:ℝ)^((k:ℝ)-((n:ℝ)+2)*(packA k:ℝ)-(n:ℝ)*(packAstep k:ℝ)) := by
  unfold packV
  rw [packR_rpow,packM]
  push_cast
  rw [←Real.rpow_natCast,←Real.rpow_sub (by norm_num:(0:ℝ)<2)]
  push_cast
  ring_nf

theorem packCost_rpow (n k:ℕ) (s:ℝ) :
    (packP n k:ℝ)*(packR n k)^s=
      (2:ℝ)^(((n:ℝ)+2)*((n:ℝ)-s)*(packA k:ℝ)+s*(k:ℝ)) := by
  rw [packP_rpow,packR_rpow,←Real.rpow_mul (by norm_num:(0:ℝ)≤2),
    ←Real.rpow_add (by norm_num:(0:ℝ)<2)]
  congr 1
  ring

theorem packCost_eventually_le_one (n:ℕ){s:ℝ}(hs:(n:ℝ)<s) :
    ∀ᶠ k in atTop,(packP n k:ℝ)*(packR n k)^s≤1 := by
  let C:ℝ:=((n:ℝ)+2)*(s-(n:ℝ))
  have hC:0<C:=by unfold C;positivity
  obtain ⟨K,hK⟩:=exists_nat_ge (s/C)
  filter_upwards [eventually_ge_atTop K] with k hk
  have hkR:(K:ℝ)≤k:=by exact_mod_cast hk
  have hsC:s≤C*(k:ℝ):=by
    have hl: s/C≤(k:ℝ):=hK.trans hkR
    exact (by rw [mul_comm]; exact (div_le_iff₀ hC).1 hl)
  have hA: (k:ℝ)^2≤(packA k:ℝ):=by exact_mod_cast packA_ge_sq k
  have hNon: ((n:ℝ)+2)*((n:ℝ)-s)*(packA k:ℝ)+s*(k:ℝ)≤0:=by
    have h1:=mul_le_mul_of_nonneg_left hA hC.le
    have h2:=mul_le_mul_of_nonneg_right hsC (Nat.cast_nonneg k)
    unfold C at h1 h2
    nlinarith
  rw [packCost_rpow]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) hNon

def packSparseExponent (n k:ℕ)(s:ℝ):ℝ :=
    (s-(n:ℝ))*(k:ℝ)-(n:ℝ)+
      ((n:ℝ)-s)*((n:ℝ)+2)*(packA k:ℝ)+
      (n:ℝ)*((n:ℝ)+2-s)*(packAstep k:ℝ)

theorem packSparse_rpow (n k:ℕ)(s:ℝ):
    (packV n k)^s/(packR n (k+1))^n=
      (2:ℝ)^(packSparseExponent n k s):=by
  rw [packV_rpow,packR_rpow,←Real.rpow_natCast,←Real.rpow_mul (by norm_num:(0:ℝ)≤2),
    ←Real.rpow_mul (by norm_num:(0:ℝ)≤2),←Real.rpow_sub (by norm_num:(0:ℝ)<2)]
  unfold packSparseExponent
  rw [packA_succ]
  push_cast
  ring_nf

theorem packSparseExponent_tendsto {n:ℕ}(hn:0<n){s:ℝ}
    (hs:0≤s)(hs2:s<(n:ℝ)+2):
    Tendsto (fun k=>packSparseExponent n k s) atTop atTop:=by
  let D:ℝ:=(n:ℝ)*((n:ℝ)+2-s)
  let B:ℝ:=(n:ℝ)+2
  have hD:0<D:=by unfold D;positivity
  have hB:0<B:=by unfold B;positivity
  let e:ℝ:=D/(4*(B^2+B+1))
  have he:0<e:=by unfold e;positivity
  have hA:=packA_ratio_zero.eventually_lt_const he
  have hk:=pack_index_ratio_zero.eventually_lt_const he
  have hLower:∀ᶠ k:ℕ in atTop,
      D/2*(packAstep k:ℝ)-(n:ℝ)≤packSparseExponent n k s:=by
    filter_upwards [hA,hk] with k hkA hkk
    have ha:0<(packAstep k:ℝ):=by exact_mod_cast packAstep_pos k
    have hkA':(packA k:ℝ)≤e*(packAstep k:ℝ):=(div_lt_iff₀ ha).1 hkA |>.le
    have hkk':(k:ℝ)≤e*(packAstep k:ℝ):=(div_lt_iff₀ ha).1 hkk |>.le
    have hkn:0≤(k:ℝ):=Nat.cast_nonneg _
    have hAn:0≤(packA k:ℝ):=Nat.cast_nonneg _
    have h1:-(B*(k:ℝ))≤(s-(n:ℝ))*(k:ℝ):=by
      rw [←neg_mul]
      exact mul_le_mul_of_nonneg_right (by unfold B;linarith) hkn
    have h2:-(B^2*(packA k:ℝ))≤((n:ℝ)-s)*((n:ℝ)+2)*(packA k:ℝ):=by
      rw [←neg_mul]
      apply mul_le_mul_of_nonneg_right _ hAn
      calc
        -(B^2)=(-B)*B:=by ring
        _≤((n:ℝ)-s)*B:=mul_le_mul_of_nonneg_right (by unfold B;linarith) hB.le
        _=_:=rfl
    have h3:e*(B^2+B)≤D/2:=by
      unfold e
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (show 0<4*(B^2+B+1) by positivity)).2
      nlinarith [mul_nonneg hD.le (sq_nonneg B),mul_nonneg hD.le hB.le]
    have h4:=mul_le_mul_of_nonneg_left hkA' (sq_nonneg B)
    have h5:=mul_le_mul_of_nonneg_left hkk' hB.le
    have h6:=mul_le_mul_of_nonneg_right h3 ha.le
    unfold packSparseExponent D at *
    nlinarith
  have hT:=Filter.Tendsto.const_mul_atTop (by positivity :0<D/2) packAstep_tendsto
  apply tendsto_atTop.2
  intro b
  filter_upwards [hLower,hT.eventually_ge_atTop (b+(n:ℝ))] with k h1 h2
  linarith

theorem packSparse_ratio_tendsto {n:ℕ}(hn:0<n){s:ℝ}(hs:0≤s)(hs2:s<(n:ℝ)+2):
    Tendsto (fun k=>(packV n k)^s/(packR n (k+1))^n) atTop atTop:=by
  exact ((tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp
    (packSparseExponent_tendsto hn hs hs2)).congr (fun k=>(packSparse_rpow n k s).symm)

end Caloric.Actual
