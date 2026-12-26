import R256.ActualAtomAverage

/-! Actual finite atom means approximate an original conditional
expectation whenever the approximating simple function is constant
on its own atom, which is measurable at the true filtration level. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
variable {Ω:Type*} [m0:MeasurableSpace Ω]
variable {α:Type*} [Fintype α] [DecidableEq α]
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem actualAtomMean_memLp (μ:Measure Ω) [IsFiniteMeasure μ]
    (p:Ω→List α) (k:ℕ) (hp:∀ x,k≤(p x).length)
    (hA:∀ w,MeasurableSet (actualAtom p w)) (f:Ω→H) :
    MemLp (fun x=>actualAtomMean μ p f ((p x).take k)) 2 μ := by
  apply (memLp_two_iff_integrable_sq_norm
    (actualAtom_prefix_integrable μ p k hp hA (actualAtomMean μ p f)).1).mpr
  exact actualAtom_prefix_integrable μ p k hp hA (fun w=>‖actualAtomMean μ p f w‖^2)

theorem actualAtomMean_sub (μ:Measure Ω)
    (p:Ω→List α) (f g:Ω→H) (hf:Integrable f μ) (hg:Integrable g μ) (w:List α) :
    actualAtomMean μ p (fun x=>f x-g x) w=
      actualAtomMean μ p f w-actualAtomMean μ p g w := by
  unfold actualAtomMean
  rw [integral_sub hf.integrableOn hg.integrableOn,smul_sub]

theorem actualAtomMean_of_constant (μ:Measure Ω) [IsFiniteMeasure μ]
    (p:Ω→List α) (w:List α) (hA:MeasurableSet (actualAtom p w))
    (g:Ω→H) (c:H) (h0:0<actualAtomMass μ p w) (hc:∀ y∈actualAtom p w,g y=c) :
    actualAtomMean μ p g w=c := by
  unfold actualAtomMean
  rw [setIntegral_congr_fun hA hc,setIntegral_const,←show actualAtomMass μ p w=μ.real (actualAtom p w) from rfl,smul_smul]
  simp [h0.ne']

theorem actual_atom_projection_error (μ:Measure Ω) [IsFiniteMeasure μ]
    (p:Ω→List α) (k:ℕ) (hp:∀ x,k≤(p x).length)
    (hA:∀ w,MeasurableSet (actualAtom p w)) (m:MeasurableSpace Ω) (hm:m ≤ m0)
    (hAm:∀ x,MeasurableSet[m] (actualAtom p ((p x).take k)))
    (f g:Ω→H) (hf:MemLp f 2 μ) (hg:MemLp g 2 μ)
    (hconst:∀ x y, y∈actualAtom p ((p x).take k) → g y = g x) :
    (∫ x,‖@actualAtomMean Ω m0 α H _ _ μ p f ((p x).take k)-μ[f|m] x‖^2 ∂μ)
      ≤4*∫ x,‖μ[f|m] x-g x‖^2 ∂μ := by
  letI : MeasurableSpace Ω := m0
  let M:=μ[f|m]
  let A:=fun x=>actualAtomMean μ p f ((p x).take k)
  let B:=fun x=>actualAtomMean μ p (fun y=>M y-g y) ((p x).take k)
  have hM:MemLp M 2 μ := hf.condExp
  have hA2 : MemLp A 2 μ := actualAtomMean_memLp μ p k hp hA f
  have hB2 : MemLp B 2 μ := actualAtomMean_memLp μ p k hp hA (fun y=>M y-g y)
  have hint (h:Ω→H) (hh:MemLp h 2 μ) : Integrable (fun x=>‖h x‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm hh.1).mp hh
  have hL1 (h:Ω→H) (hh:MemLp h 2 μ) : Integrable h μ :=
    memLp_one_iff_integrable.mp (hh.mono_exponent one_le_two)
  have he : ∀ᵐ x ∂μ,A x-M x=B x+(g x-M x) := by
    filter_upwards [actualAtom_prefix_mass_pos_ae μ p k hp] with x hx
    let w:=(p x).take k
    have Hf : actualAtomMean μ p f w=actualAtomMean μ p M w := by
      unfold actualAtomMean
      rw [setIntegral_condExp hm (hL1 f hf) (hAm x)]
    have Hg := actualAtomMean_of_constant μ p w (hA w) g (g x) hx (hconst x)
    have HB := actualAtomMean_sub μ p M g (hL1 M hM) (hL1 g hg) w
    rw [Hg,←Hf] at HB
    change A x-M x=actualAtomMean μ p (fun y=>M y-g y) w+(g x-M x)
    rw [HB]
    change actualAtomMean μ p f w-M x=_ 
    abel
  have hpoint : ∀ᵐ x ∂μ,‖A x-M x‖^2≤2*‖B x‖^2+2*‖g x-M x‖^2 := by
    filter_upwards [he] with x hx
    rw [hx]
    have H:=norm_add_le (B x) (g x-M x)
    have HH:=mul_self_le_mul_self (norm_nonneg _) H
    nlinarith [sq_nonneg (‖B x‖-‖g x-M x‖)]
  have hR : (∫ x,‖A x-M x‖^2 ∂μ)≤∫ x,2*‖B x‖^2+2*‖g x-M x‖^2 ∂μ :=
    integral_mono_ae (hint _ (hA2.sub hM)) (((hint _ hB2).const_mul 2).add ((hint _ (hg.sub hM)).const_mul 2)) hpoint
  have hadd : (∫ x,2*‖B x‖^2+2*‖g x-M x‖^2 ∂μ)=
      (∫ x,2*‖B x‖^2 ∂μ)+(∫ x,2*‖g x-M x‖^2 ∂μ) :=
    integral_add ((hint _ hB2).const_mul 2) ((hint _ (hg.sub hM)).const_mul 2)
  rw [hadd,integral_const_mul,integral_const_mul] at hR
  have hBB := actualAtomMean_sq_integral_le μ p k hp hA (fun y=>M y-g y) (hM.sub hg)
  have hrev : (∫ x,‖g x-M x‖^2 ∂μ)=∫ x,‖M x-g x‖^2 ∂μ := by
    apply integral_congr_ae
    exact Eventually.of_forall (fun x=>by change ‖g x-M x‖^2=‖M x-g x‖^2; rw [norm_sub_rev])
  rw [hrev] at hR
  change (∫ x,‖A x-M x‖^2 ∂μ)≤4*∫ x,‖M x-g x‖^2 ∂μ
  exact hR.trans (by dsimp [B] at *; linarith)

end
end R256.Actual
