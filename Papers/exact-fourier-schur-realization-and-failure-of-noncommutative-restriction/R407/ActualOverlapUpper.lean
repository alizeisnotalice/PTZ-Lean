import R407.ActualOrbitIso
import R407.ActualWordBall

namespace R407
open MeasureTheory Set Matrix
open scoped ENNReal
noncomputable section
variable {d : ℕ} {Γ : Type*} [Group Γ] [DecidableEq Γ] [Countable Γ]
local instance : MeasurableSpace Γ := ⊤
local instance : MeasurableSingletonClass Γ := ⟨fun _=>trivial⟩

def geometricInter (ρ:Γ →* SpecialLinearGroup (Fin d) ℝ) (F:Finset Γ) (W:Set (RealMat d)) : Set (RealMat d) :=
  ⋂ s ∈ F, matrixAction ρ s '' W

def orbitFiber (ρ:Γ →* SpecialLinearGroup (Fin d) ℝ) (W:Set (RealMat d)) (x:RealMat d) : Set Γ :=
  {g | matrixAction ρ g x ∈ W}

lemma geomInter_measurable (ρ:Γ →* SpecialLinearGroup (Fin d) ℝ)
    (F:Finset Γ) (W:Set (RealMat d)) (hW:MeasurableSet W) :
    MeasurableSet (geometricInter ρ F W) :=
  MeasurableSet.biInter F.finite_toSet.countable (fun s _=>(matrixAction_measEmbedding ρ s).measurableSet_image.mpr hW)

lemma orbitFiber_mass (ρ:Γ →* SpecialLinearGroup (Fin d) ℝ) (W:Set (RealMat d)) (x:RealMat d) :
    (∑' g:Γ,W.indicator (fun _=>(1:ℝ≥0∞)) (matrixAction ρ g x)) = (Measure.count : Measure Γ) (orbitFiber ρ W x) := by
  have he : (fun g:Γ=>W.indicator (fun _=>(1:ℝ≥0∞)) (matrixAction ρ g x)) =
      (orbitFiber ρ W x).indicator (fun _=> (1:ℝ≥0∞)) := rfl
  rw [← lintegral_count,he,lintegral_indicator (show MeasurableSet (orbitFiber ρ W x) from trivial)]
  simp

lemma orbitFiber_inter_iff (ρ:Γ →* SpecialLinearGroup (Fin d) ℝ) (F:Finset Γ)
    (W:Set (RealMat d)) (x:RealMat d) (g:Γ) :
    g ∈ orbitFiber ρ (geometricInter ρ F W) x ↔ ∀ s ∈ F,s⁻¹*g ∈ orbitFiber ρ W x := by
  simp only [orbitFiber,geometricInter,mem_setOf_eq,mem_iInter]
  constructor
  · intro h s hs
    obtain ⟨y,hy,he⟩ := h s hs
    have h' := congrArg (matrixAction ρ s⁻¹) he
    rw [← matrixAction_mul,inv_mul_cancel,matrixAction_one,←matrixAction_mul] at h'
    exact h' ▸ hy
  · intro h s hs
    exact ⟨matrixAction ρ (s⁻¹*g) x,h s hs,by rw [←matrixAction_mul,←mul_assoc,mul_inv_cancel,one_mul]⟩

lemma orbitFiber_inter_finset (ρ:Γ →* SpecialLinearGroup (Fin d) ℝ)
    (F:Finset Γ) (W:Set (RealMat d)) (x:RealMat d) (hF:F.Nonempty)
    (hfin:(orbitFiber ρ W x).Finite) :
    orbitFiber ρ (geometricInter ρ F W) x = ↑(finIntersect F hfin.toFinset) := by
  ext g
  simp only [Finset.mem_coe,mem_finIntersect hF,Set.Finite.mem_toFinset]
  exact orbitFiber_inter_iff ρ F W x g

/-- True Lebesgue upper bound on the overlap of any measurable finite-volume
set, from the finite-group overlap bound; no asserted fiber finiteness. -/
theorem geometric_overlap_upper (ρ:Γ →* SpecialLinearGroup (Fin d) ℝ)
    (hρ:Function.Injective ρ) [DiscreteTopology (Set.range (matRep ρ))]
    (F:Finset Γ) (hF:F.Nonempty) (W:Set (RealMat d)) (hW:MeasurableSet W)
    (hWfin:(volume : Measure (RealMat d)) W < ∞)
    (C:ℝ) (hC:0 ≤ C) (hCfin:∀ U:Finset Γ,U.Nonempty → overlapRatio F U ≤ C) :
    (volume : Measure (RealMat d)) (geometricInter ρ F W) ≤ ENNReal.ofReal C * volume W := by
  obtain ⟨D,hD,_,_,_,hdis⟩ := actual_domain_exists ρ hρ
  let f : RealMat d → ℝ≥0∞ := fun x=>∑' g:Γ,W.indicator (fun _=>(1:ℝ≥0∞)) (matrixAction ρ g x)
  let l : RealMat d → ℝ≥0∞ := fun x=>∑' g:Γ,(geometricInter ρ F W).indicator (fun _=>(1:ℝ≥0∞)) (matrixAction ρ g x)
  have hf : Measurable f := Measurable.ennreal_tsum (fun g=>(measurable_const.indicator hW).comp (matrixAction_cont ρ g).measurable)
  have h1 := hdis (W.indicator (fun _=>(1:ℝ≥0∞))) (measurable_const.indicator hW)
  have h2 := hdis ((geometricInter ρ F W).indicator (fun _=>(1:ℝ≥0∞))) (measurable_const.indicator (geomInter_measurable ρ F W hW))
  rw [lintegral_indicator hW] at h1
  rw [lintegral_indicator (geomInter_measurable ρ F W hW)] at h2
  simp only [lintegral_const,one_mul,Measure.restrict_apply_univ] at h1 h2
  change volume W = ∫⁻ x in D,f x ∂volume at h1
  change volume (geometricInter ρ F W) = ∫⁻x in D,l x ∂volume at h2
  have hfinite : ∀ᵐ x ∂((volume : Measure (RealMat d)).restrict D),f x < ∞ := ae_lt_top hf (by rw [←h1]; exact hWfin.ne)
  have hbound : ∀ᵐ x ∂((volume : Measure (RealMat d)).restrict D),l x ≤ ENNReal.ofReal C*f x := by
    filter_upwards [hfinite] with x hx
    have hfval : f x = (Measure.count : Measure Γ) (orbitFiber ρ W x) := orbitFiber_mass ρ W x
    have hfin : (orbitFiber ρ W x).Finite := by
      rw [hfval,Measure.count_apply (show MeasurableSet (orbitFiber ρ W x) from trivial)] at hx
      exact encard_ne_top_iff.mp (ENat.toENNReal_ne_top.mp hx.ne)
    let U := hfin.toFinset
    have hUval : f x = (U.card:ℝ≥0∞) := hfval.trans (Measure.count_apply_finite _ hfin)
    have hIval : l x = ((finIntersect F U).card:ℝ≥0∞) := by
      change (∑'g:Γ,(geometricInter ρ F W).indicator (fun _=>(1:ℝ≥0∞)) (matrixAction ρ g x))=_
      rw [orbitFiber_mass,orbitFiber_inter_finset ρ F W x hF hfin,Measure.count_apply_finset]
    rw [hUval,hIval]
    by_cases hU:U.Nonempty
    · have h := hCfin U hU
      unfold overlapRatio at h
      rw [div_le_iff₀ (by exact_mod_cast hU.card_pos : (0:ℝ)<U.card)] at h
      have h' := ENNReal.ofReal_le_ofReal h
      simpa [ENNReal.ofReal_mul hC] using h'
    · have he:U=∅ := Finset.not_nonempty_iff_eq_empty.mp hU
      simp [he,finIntersect]
  rw [h2,h1,← lintegral_const_mul _ hf]
  exact lintegral_mono_ae hbound

end
end R407
