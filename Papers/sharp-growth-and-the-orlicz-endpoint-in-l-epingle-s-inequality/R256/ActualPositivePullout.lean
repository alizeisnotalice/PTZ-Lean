import R256.ActualWeightedDoobHolder

/-! Conditional averaging against arbitrary nonnegative adapted tests.
The real conditional product integrability is first proved for the
bounded truncations, then a true monotone limit yields nonnegative pairing
with no hidden integrability condition. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal NNReal
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
variable {Ω : Type*} {m m0 : MeasurableSpace Ω}

theorem actual_condExp_nonneg_pullout (μ : @Measure Ω m0) [IsFiniteMeasure μ]
    (hm : m ≤ m0) (u g : Ω→ℝ) (hum : Measurable[m] u) (hun : ∀ x,0≤u x)
    (hgi : Integrable g μ) (hgn : ∀ x,0≤g x) :
    (∫⁻ x,ENNReal.ofReal (u x*μ[g|m] x) ∂μ)=∫⁻ x,ENNReal.ofReal (u x*g x) ∂μ := by
  let U := fun (n:ℕ) x=>min (u x) (n:ℝ)
  let G := μ[g|m]
  have hU (n:ℕ) : StronglyMeasurable[m] (U n) := (hum.min measurable_const).stronglyMeasurable
  have hU0 (n:ℕ) (x:Ω) : 0≤U n x := le_min (hun x) (Nat.cast_nonneg n)
  have hUbd (n:ℕ) (x:Ω) : ‖U n x‖≤(n:ℝ) := by rw [Real.norm_of_nonneg (hU0 n x)]; exact min_le_right _ _
  have hG0 : 0≤ᵐ[μ] G := condExp_nonneg (Eventually.of_forall hgn)
  have hGi : Integrable G μ := integrable_condExp
  have hprod (n:ℕ) : Integrable (fun x=>U n x*g x) μ :=
    hgi.bdd_mul ((hU n).mono hm).aestronglyMeasurable ⟨n,hUbd n⟩
  have hprod' (n:ℕ) : Integrable (fun x=>U n x*G x) μ :=
    hGi.bdd_mul ((hU n).mono hm).aestronglyMeasurable ⟨n,hUbd n⟩
  have hEq (n:ℕ) : (∫⁻ x,ENNReal.ofReal (U n x*G x) ∂μ)=
        ∫⁻ x,ENNReal.ofReal (U n x*g x) ∂μ := by
    rw [←ofReal_integral_eq_lintegral_ofReal (hprod' n)
        (hG0.mono (fun x hx=>mul_nonneg (hU0 n x) hx)),
      ←ofReal_integral_eq_lintegral_ofReal (hprod n)
        (Eventually.of_forall (fun x=>mul_nonneg (hU0 n x) (hgn x)))]
    congr 1
    rw [←integral_condExp (μ:=μ) (f:=fun x=>U n x*g x) hm]
    exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_left (hU n) (hprod n) hgi).symm
  have hmono (n:ℕ) (x:Ω) : U n x≤U (n+1) x := min_le_min le_rfl (by exact_mod_cast Nat.le_succ n)
  have hlim (a : ℝ) (ha : 0≤a) (x : Ω) :
      (⨆ n:ℕ,ENNReal.ofReal (U n x*a))=ENNReal.ofReal (u x*a) := by
    apply le_antisymm
    · exact iSup_le (fun n=>ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) ha))
    obtain ⟨n,hn⟩ := exists_nat_ge (u x)
    apply le_iSup_of_le n
    change ENNReal.ofReal (u x*a)≤ENNReal.ofReal (min (u x) ↑n*a)
    rw [min_eq_left hn]
  have hMeas (n : ℕ) : AEMeasurable (fun x=>ENNReal.ofReal (U n x*G x)) μ :=
    ((hprod' n).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
  have hMeas' (n : ℕ) : AEMeasurable (fun x=>ENNReal.ofReal (U n x*g x)) μ :=
    ((hprod n).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
  have hL : (∫⁻ x,ENNReal.ofReal (u x*G x) ∂μ)=⨆ n:ℕ,∫⁻ x,ENNReal.ofReal (U n x*G x) ∂μ := by
    rw [←lintegral_iSup' hMeas
      (hG0.mono (fun x hx=>monotone_nat_of_le_succ (fun n=>ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hmono n x) hx))))]
    apply lintegral_congr_ae
    exact hG0.mono (fun x hx=>(hlim _ hx x).symm)
  have hR : (∫⁻ x,ENNReal.ofReal (u x*g x) ∂μ)=⨆ n:ℕ,∫⁻ x,ENNReal.ofReal (U n x*g x) ∂μ := by
    rw [←lintegral_iSup' hMeas'
      (Eventually.of_forall (fun x=>monotone_nat_of_le_succ (fun n=>ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hmono n x) (hgn x)))))]
    exact lintegral_congr (fun x=>(hlim _ (hgn x) x).symm)
  change (∫⁻ x,ENNReal.ofReal (u x*G x) ∂μ)=_
  rw [hL,hR]
  exact congrArg iSup (funext hEq)

end
end R256.Actual
