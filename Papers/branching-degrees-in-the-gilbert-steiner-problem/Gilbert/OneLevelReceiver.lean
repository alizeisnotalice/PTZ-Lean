import Gilbert.SmallParameters
import Gilbert.SubsetCosts
noncomputable section
open scoped BigOperators
namespace GS.EqualLadder
open Signs
theorem word_norm_le_card {k q : ℕ} (E:Fin k→Space q) (unit:∀ i,‖E i‖=1) (w:Word k) :
    ‖∑ i,wordCoeff w i • E i‖≤(w.1.card:ℝ) := by
  classical
  apply (norm_sum_le _ _).trans_eq
  have pt (i:Fin k) : ‖wordCoeff w i • E i‖= if i∈w.1 then 1 else 0 := by
    rw [norm_smul,unit,mul_one]
    by_cases h:i∈w.1
    · simp only [wordCoeff,dif_pos h,if_pos h]
      cases w.2 ⟨i,h⟩ <;> norm_num [bit]
    · simp [wordCoeff,h]
  simp [pt]

theorem one_level_receiver {p C η : ℝ} (hp:1/2<p) (hp':p<1) (Cp:0<C) (ep:0<η) :
    ∃ s₀ b : ℝ, 0<s₀ ∧ 0<b ∧ ∀ {K q s Z:ℝ}, 0<K → 0<q → K≤b*q^(1/(2*(1-p))) →
      s₀≤s → s≤K → Z≤C*(Real.sqrt s+s*Real.sqrt (1+Real.log (K/s))/Real.sqrt q) →
      Z ≤ η*s^p := by
  obtain ⟨s₀,b,sp,bp,H⟩ := Levels.uniform_transverse hp hp' Cp ep
  refine ⟨s₀,b,sp,bp,?_⟩
  intro K q s Z Kp qp Kb hs sK hZ
  have rpos := sp.trans_le hs
  have pt r (hr : r∈Levels.ladder 1 1) : r=1 := by simpa [Levels.ladder] using hr
  have out := H (x:=1) (Y:=s) (by norm_num) rpos Kp qp Kb 1 (fun _=>s) (fun _=>Z)
    (fun _ _=>⟨rpos.le,sK⟩) (fun _ _=>Or.inr hs) (fun r hr=>by rw [pt r hr,one_mul])
    (fun _ _=>hZ)
  simpa [Levels.ladder] using out

/-- Passing from the number of surviving signs to the number of minority leaves
costs no entropy even if many antipodal pairs cancel. -/
theorem large_minority {k q : ℕ} (E:Fin k→Space q) (unit:∀ i,‖E i‖=1)
    (I:Finset (Fin k×Bool)) {p s₀ η r:ℝ} (p0:0≤p) (ep:0≤η)
    (mr : ((mask I).1.card:ℝ) ≤ r) (sr:s₀ ≤ η*r^p)
    (large : s₀≤((mask I).1.card:ℝ) →
      ‖∑ i,wordCoeff (mask I) i • E i‖ ≤ η*((mask I).1.card:ℝ)^p) :
    ‖∑ j∈I,anti E j‖ ≤ η*r^p := by
  rw [mask_sum]
  by_cases h:s₀≤((mask I).1.card:ℝ)
  · exact (large h).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) mr p0) ep)
  · exact (word_norm_le_card E unit _).trans ((le_of_not_ge h).trans sr)

end GS.EqualLadder
