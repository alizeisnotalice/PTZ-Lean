import R157.AdaptedNorm
import Mathlib.Order.Int.LeastGreatest
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
namespace R157
open Set Filter Real Finset MeasureTheory
open scoped Topology BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 1600000
variable {d:ℕ}

structure DilationData (d:ℕ) where
  B:Aut (d+1)
  N:ℕ
  hN:0<N
  contract:∀x:X (d+1),‖((B⁻¹)^N) x‖≤‖x‖/2
def DilationData.star (D:DilationData d):X (d+1)→ℝ:=adaptedNorm D.B D.N
def DilationData.c (D:DilationData d):ℝ:=adaptedRate D.B D.N
def DilationData.C (D:DilationData d):ℝ:=adaptedC D.B D.N
lemma DilationData.c_pos (D:DilationData d):0<D.c:=adaptedRate_pos D.B D.hN
lemma DilationData.c_lt_one (D:DilationData d):D.c<1:=adaptedRate_lt_one D.B D.hN
lemma DilationData.C_ge_one (D:DilationData d):1≤D.C:=adaptedC_ge_one D.B D.hN
lemma DilationData.star_pos (D:DilationData d){x:X (d+1)}(hx:x≠0):0<D.star x:=
  (norm_pos_iff.mpr hx).trans_le (adaptedNorm_lower D.B D.hN x)
lemma DilationData.star_contract (D:DilationData d)(x:X (d+1)):D.star (D.B⁻¹ x)≤D.c*D.star x:=
  adaptedNorm_contract D.B D.hN D.contract x
lemma DilationData.star_pow_contract (D:DilationData d)(k:ℕ)(x:X (d+1)):
    D.star (((D.B⁻¹)^k) x)≤D.c^k*D.star x:=
  adaptedNorm_contract_pow D.B D.hN D.contract k x
lemma DilationData.star_smul (D:DilationData d)(r:ℝ)(x:X (d+1)):D.star (r•x)=|r| * D.star x:=
  adaptedNorm_smul D.B D.N r x
lemma DilationData.star_neg (D:DilationData d)(x:X (d+1)):D.star (-x)=D.star x:=adaptedNorm_neg D.B D.N x
lemma DilationData.star_lower (D:DilationData d)(x:X (d+1)):‖x‖≤D.star x:=adaptedNorm_lower D.B D.hN x
lemma DilationData.star_upper (D:DilationData d)(x:X (d+1)):D.star x≤D.C*‖x‖:=adaptedNorm_upper D.B D.N x
lemma DilationData.star_continuous (D:DilationData d):Continuous D.star:=adaptedNorm_continuous D.B D.N
def orbitStar (D:DilationData d)(x:X (d+1))(j:ℤ):ℝ:=D.star ((D.B^(-j)) x)
lemma orbitStar_step (D:DilationData d)(x:X (d+1))(j:ℤ):
    orbitStar D x (j+1)≤D.c*orbitStar D x j:=by
  unfold orbitStar
  rw [show -(j+1)=(-1:ℤ)+(-j) by ring,zpow_add,aut_mul_apply,zpow_neg_one]
  exact D.star_contract _
lemma orbitStar_strictAnti (D:DilationData d){x:X (d+1)}(hx:x≠0):StrictAnti (orbitStar D x):=by
  apply strictAnti_int_of_succ_lt
  intro j
  have hp:0<orbitStar D x j:=D.star_pos (fun H=>hx (((D.B^(-j)).map_eq_zero_iff).1 H))
  exact (orbitStar_step D x j).trans_lt (mul_lt_of_lt_one_left hp D.c_lt_one)
lemma orbitStar_small (D:DilationData d)(x:X (d+1)):∃j:ℤ,orbitStar D x j<1:=by
  by_cases hx:x=0
  · refine ⟨0,?_⟩
    simp [hx,orbitStar,DilationData.star,adaptedNorm]
  have hp:=D.star_pos hx
  obtain ⟨k,hk⟩:=exists_pow_lt_of_lt_one (inv_pos.mpr hp) D.c_lt_one
  refine ⟨k,?_⟩
  unfold orbitStar
  rw [←aut_inv_pow]
  rw [←one_div] at hk
  exact (D.star_pow_contract k x).trans_lt ((lt_div_iff₀ hp).1 hk)
lemma orbitStar_large (D:DilationData d){x:X (d+1)}(hx:x≠0):∃j:ℤ,1≤orbitStar D x j:=by
  have hp:=D.star_pos hx
  obtain ⟨k,hk⟩:=exists_pow_lt_of_lt_one hp D.c_lt_one
  refine ⟨-(k:ℤ),?_⟩
  have h:=D.star_pow_contract k ((D.B^k) x)
  rw [←aut_mul_apply,inv_pow,inv_mul_cancel] at h
  have h0:((1:Aut (d+1)) x)=x:=rfl
  rw [h0] at h
  unfold orbitStar
  rw [neg_neg,zpow_natCast]
  by_contra! H
  exact (not_lt_of_ge h) (hk.trans' (mul_lt_of_lt_one_right (pow_pos D.c_pos _) H))

def shell (D:DilationData d):Set (X (d+1)):=
  {x | 1≤D.star x ∧ D.star (D.B⁻¹ x)<1}
lemma shell_measurable (D:DilationData d):MeasurableSet (shell D):=
  (measurableSet_le measurable_const D.star_continuous.measurable).inter
    (measurableSet_lt (D.star_continuous.comp D.B.symm.continuous).measurable measurable_const)
lemma shell_neg (D:DilationData d)(x:X (d+1)): -x∈shell D↔x∈shell D:=by
  unfold shell
  simp [D.star_neg,map_neg]
lemma shell_norm_bounds (D:DilationData d){x:X (d+1)}(hx:x∈shell D):
    1/D.C≤‖x‖ ∧ ‖x‖≤‖(D.B:X (d+1)→L[ℝ]X (d+1))‖:=by
  refine ⟨?_,?_⟩
  · apply (div_le_iff₀ (by have h:=D.C_ge_one;linarith)).2
    rw [mul_comm]
    exact hx.1.trans (D.star_upper x)
  · have hL:=D.star_lower (D.B⁻¹ x)
    have hB:=ContinuousLinearMap.le_opNorm (D.B:X (d+1)→L[ℝ]X (d+1)) (D.B⁻¹ x)
    change ‖D.B (D.B⁻¹ x)‖≤_ at hB
    rw [←aut_mul_apply,mul_inv_cancel] at hB
    exact hB.trans ((mul_le_mul_of_nonneg_left (hL.trans hx.2.le) (norm_nonneg _)).trans_eq (mul_one _))
lemma shell_nonzero (D:DilationData d){x:X (d+1)}(hx:x∈shell D):x≠0:=by
  intro h
  have hL:0<(1/D.C:ℝ):=by have h:=D.C_ge_one;positivity
  have hN:=shell_norm_bounds D hx
  rw [h,norm_zero] at hN
  linarith [hN.1]

/-- The actual shells of an expansive automorphism partition the
nonzero space, with no overlap even at a boundary. -/
theorem shell_unique_index (D:DilationData d){x:X (d+1)}(hx:x≠0):
    ∃!j:ℤ,(D.B^(-j)) x∈shell D:=by
  have hAnti:=orbitStar_strictAnti D hx
  obtain ⟨l,hl⟩:=orbitStar_large D hx
  obtain ⟨u,hu⟩:=orbitStar_small D x
  obtain ⟨j,hj,hM⟩:=Int.exists_greatest_of_bdd (P:=fun j=>1≤orbitStar D x j)
    ⟨u,fun k hk=>by
      by_contra! H
      exact (not_lt_of_ge hk) ((hAnti H).trans hu)⟩ ⟨l,hl⟩
  have hNext:orbitStar D x (j+1)<1:=by by_contra! H;have h:=hM _ H;omega
  have he:∀k:ℤ,(D.B^(-k)) x∈shell D↔
      (1≤orbitStar D x k∧orbitStar D x (k+1)<1):=by
    intro k
    unfold shell orbitStar
    rw [show -(k+1)=(-1:ℤ)+(-k) by ring,zpow_add,aut_mul_apply,zpow_neg_one]
    rfl
  refine ⟨j,(he j).2 ⟨hj,hNext⟩,fun k hk=>?_⟩
  have H:=(he k).1 hk
  have hkj:=hM k H.1
  by_contra hne
  have hkj':k+1≤j:=by omega
  exact (not_lt_of_ge (hj.trans (hAnti.antitone hkj'))) H.2

end
end R157
