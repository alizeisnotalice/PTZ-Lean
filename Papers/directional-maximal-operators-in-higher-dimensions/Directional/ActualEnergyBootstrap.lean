import Directional.ActualDirectionalSequence
import Directional.ActualSchwartzDensityReceiver
namespace Directional
open Set Filter MeasureTheory
open scoped ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 1900000
variable {d:ℕ}

/-- Pass a real nonnegative Schwartz energy coefficient to a genuine
all-input energy estimate, not a restricted smooth-input norm. -/
theorem allLineEnergy_of_schwartz_energy (S:Set (EVec d))(hS:S.Countable)
    {p D:ℝ}(hp:1<p)(hD:1≤D)
    (h:∀ f:SchwartzMap (EVec d) ℝ,(∀ x,0≤f x)→
      (∫⁻ x,lineMax S (fun y=>ENNReal.ofReal (f y)) x^p)≤
        ENNReal.ofReal D*(∫⁻ x,ENNReal.ofReal (f x)^p)):
    AllLineEnergy S p (ENNReal.ofReal D):=by
  let C:=D^(1/p)
  have hC:1≤C:=Real.one_le_rpow hD (by positivity)
  have he:C^p=D:=by
    dsimp [C]
    rw [←Real.rpow_mul (by linarith:0≤D),one_div,inv_mul_cancel₀ (by linarith:p≠0),Real.rpow_one]
  have H:StrongEnergy (lineMax S) volume p C:=
    actual_strong_line_of_nonnegative_schwartz S hS hp (fun f hf=>by rw [he];exact h f hf)
  have H0:=allLineEnergy_of_strong S hp hC H
  rwa [he] at H0

/-- The set of valid real energy constants above a positive floor
is closed. Infinite input energy is treated separately. -/
def validEnergy (S:Set (EVec d))(p B:ℝ):Set ℝ:=
  {A | B≤A ∧ AllLineEnergy S p (ENNReal.ofReal A)}

lemma validEnergy_closed (S:Set (EVec d))(p B:ℝ)(hB:0<B):
    IsClosed (validEnergy S p B):=by
  let I:Set (EVec d→ℝ≥0∞):={f | Measurable f ∧ (∫⁻ x,f x^p)≠⊤}
  let D:(EVec d→ℝ≥0∞)→Set ℝ:=fun f=>{a | (∫⁻ x,lineMax S f x^p)≤
    ENNReal.ofReal a*(∫⁻ x,f x^p)}
  have he:validEnergy S p B=Set.Ici B ∩ ⋂ f:I,D f.val:=by
    ext A
    simp only [validEnergy,mem_setOf_eq,mem_inter_iff,mem_Ici,mem_iInter,D]
    constructor
    · rintro ⟨HA,H⟩
      exact ⟨HA,fun f=>H _ f.property.1⟩
    · rintro ⟨HA,H⟩
      refine ⟨HA,?_⟩
      intro f hf
      by_cases ht:(∫⁻ x,f x^p)=⊤
      · rw [ht,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (hB.trans_le HA)).ne']
        exact le_top
      · exact H ⟨f,⟨hf,ht⟩⟩
  rw [he]
  refine isClosed_Ici.inter (isClosed_iInter ?_)
  intro f
  exact isClosed_le continuous_const ((ENNReal.continuous_mul_const f.property.2).comp ENNReal.continuous_ofReal)

lemma validEnergy_nonempty (S:Finset (EVec d)){p B:ℝ}(hp:1<p)(hB:0<B):
    (validEnergy (↑S:Set (EVec d)) p B).Nonempty:=by
  let A:ℝ:=B+(S.card:ℝ)*(realStrongC p)^p
  have hA:B≤A:=le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (realStrongC_nonneg p hp) _))
  have hE:=actual_finite_line_energy S hp
  refine ⟨A,hA,?_⟩
  intro f hf
  refine (hE f hf).trans (mul_le_mul_right' ?_ _)
  rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by dsimp [A];linarith)

/-- Bootstrap at the least actual finite energy coefficient. No
unjustified iteration or endpoint passage is used. -/
theorem actual_energy_bootstrap (S:Finset (EVec d)){p B L θ:ℝ}
    (hp:1<p)(hB:1≤B)(hL:1≤L)(hθ:0<θ)(hθ1:θ≤1)
    (hStep:∀ A:ℝ,B≤A→AllLineEnergy (↑S:Set (EVec d)) p (ENNReal.ofReal A)→
      ∀ f:SchwartzMap (EVec d) ℝ,(∀ x,0≤f x)→
      (∫⁻ x,lineMax (↑S:Set (EVec d)) (fun y=>ENNReal.ofReal (f y)) x^p)≤
        ENNReal.ofReal (L*B^θ*A^(1-θ))*(∫⁻ x,ENNReal.ofReal (f x)^p)):
    AllLineEnergy (↑S:Set (EVec d)) p (ENNReal.ofReal (L^(1/θ)*B)):=by
  let V:=validEnergy (↑S:Set (EVec d)) p B
  let A:=sInf V
  have hV:V.Nonempty:=validEnergy_nonempty S hp (by linarith)
  have hBound:BddBelow V:=⟨B,fun _ H=>H.1⟩
  have hIn:A∈V:=(validEnergy_closed _ p B (by linarith)).csInf_mem hV hBound
  have hBA:B≤A:=hIn.1
  have hA0:0<A:=by linarith
  have hB0:0<B:=by linarith
  have hL0:0<L:=by linarith
  let C:=L*B^θ*A^(1-θ)
  have hBC:B≤C:=by
    calc
      B=B^θ*B^(1-θ):=by rw [←Real.rpow_add hB0];simp
      _≤B^θ*A^(1-θ):=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hB0.le hBA (by linarith)) (by positivity)
      _≤L*(B^θ*A^(1-θ)):=(le_mul_iff_one_le_left (by positivity)).mpr hL
      _=C:=by dsimp [C];ring
  have hCin:C∈V:=⟨hBC,allLineEnergy_of_schwartz_energy _ S.finite_toSet.countable hp
      (hB.trans hBC) (hStep A hBA hIn.2)⟩
  have hAC:A≤C:=csInf_le hBound hCin
  have hpA:A^(1-θ)>0:=Real.rpow_pos_of_pos hA0 _
  have hθA:A^θ≤L*B^θ:=by
    apply le_of_mul_le_mul_right ?_ hpA
    rw [←Real.rpow_add hA0,show θ+(1-θ)=1 by ring,Real.rpow_one]
    exact hAC
  have hFinal:A≤L^(1/θ)*B:=by
    have H:=Real.rpow_le_rpow (Real.rpow_nonneg hA0.le _) hθA (by positivity:0≤1/θ)
    rw [Real.mul_rpow hL0.le (by positivity),←Real.rpow_mul hA0.le,
      ←Real.rpow_mul hB0.le,show θ*(1/θ)=1 by field_simp,Real.rpow_one,Real.rpow_one] at H
    exact H
  intro f hf
  exact (hIn.2 f hf).trans (mul_le_mul_right' (ENNReal.ofReal_le_ofReal hFinal) _)

theorem actual_energy_bootstrap_strong (S:Finset (EVec d)){p C L θ:ℝ}
    (hp:1<p)(hC:1≤C)(hL:1≤L)(hθ:0<θ)(hθ1:θ≤1)
    (hStep:∀ A:ℝ,C^p≤A→AllLineEnergy (↑S:Set (EVec d)) p (ENNReal.ofReal A)→
      ∀ f:SchwartzMap (EVec d) ℝ,(∀ x,0≤f x)→
      (∫⁻ x,lineMax (↑S:Set (EVec d)) (fun y=>ENNReal.ofReal (f y)) x^p)≤
        ENNReal.ofReal (L*(C^p)^θ*A^(1-θ))*(∫⁻ x,ENNReal.ofReal (f x)^p)):
    StrongEnergy (lineMax (↑S:Set (EVec d))) volume p ((L^(1/θ))^(1/p)*C):=by
  have h:=actual_energy_bootstrap S hp (Real.one_le_rpow hC (by linarith)) hL hθ hθ1 hStep
  intro f hf hE
  have hfm:Measurable (hf.mk f):=hf.measurable_mk
  have ha:lineMax (↑S:Set (EVec d)) f=ᵐ[volume]lineMax (↑S:Set (EVec d)) (hf.mk f):=
    actual_countable_axis_ae_invariant volume S.finite_toSet.countable hf.ae_eq_mk
  refine ⟨(actual_lineMax_countable_measurable _ S.finite_toSet.countable hfm).aemeasurable.congr ha.symm,?_⟩
  have h1:(∫⁻ x,lineMax (↑S:Set (EVec d)) f x^p)=(∫⁻ x,lineMax (↑S:Set (EVec d)) (hf.mk f) x^p):=
    lintegral_congr_ae (ha.fun_comp (fun t:ℝ≥0∞=>t^p))
  have h2:(∫⁻ x,f x^p)=(∫⁻ x,(hf.mk f x)^p):=lintegral_congr_ae (hf.ae_eq_mk.fun_comp (fun t:ℝ≥0∞=>t^p))
  rw [h1,h2]
  have he:((L^(1/θ))^(1/p)*C)^p=L^(1/θ)*C^p:=by
    rw [Real.mul_rpow (by positivity) (by linarith:0≤C),
      ←Real.rpow_mul (by positivity),show (1/p)*p=1 by field_simp,Real.rpow_one]
  rw [he]
  exact h _ hfm
end
end Directional
