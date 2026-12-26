import R411.OffsetZero
import R411.VerifiedTheorems
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 2200000

/-- Actual finite labels are mapped onto the true finite set without changing
the maximal Hilbert operator. -/
lemma actualLabelHilbert_eq_finset {n N : ℕ} (v : Fin N → DVec n)
    (f : DInput n) (x : DVec n) :
    actualLabelHilbertMax v f x =
      actualFiniteMax DirectionalKind.Hilbert (Finset.univ.image v) f x := by
  apply le_antisymm
  · apply iSup_le
    intro j
    exact le_iSup (fun w : {w//w∈Finset.univ.image v}=>‖actualHilbertPV w.val f x‖ₑ) ⟨v j,by simp⟩
  · apply iSup_le
    intro w
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp w.property
    change ‖actualHilbertPV w.val f x‖ₑ≤_
    rw [←hj]
    exact le_iSup (fun j=>‖actualHilbertPV (v j) f x‖ₑ) j

lemma actualNormOutput_two {n : ℕ} (u : ActualL2 n) :
    actualOutputLp 2 (fun x => ‖u x‖ₑ) = ENNReal.ofReal ‖u‖ := by
  change actualInputLp 2 u = _
  rw [actualInputLp_two_eLpNorm,Lp.norm_def,ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top u)]

/-- AE bound for the zero-offset family from the triangle inequality and the
actual Fourier multiplier/PV identity. -/
lemma actualFixedHalfspace_family_zero_le {n N : ℕ}
    (v : Fin N→DVec n) (hv : ∀ a,v a≠0) (u : ActualL2 n) :
    (fun x=>⨆ a : Fin N,‖actualFixedHalfspace (v a) 0 u x‖ₑ) ≤ᵐ[volume]
       (fun x=>‖u x‖ₑ+actualLabelHilbertMax v u x) := by
  have h (a : Fin N) : ∀ᵐ x : DVec n ∂volume,
      ‖actualFixedHalfspace (v a) 0 u x‖ₑ ≤ ‖u x‖ₑ+‖actualHilbertPV (v a) u x‖ₑ := by
    let H := actualFourierMultiplier (actualHilbertSymbol (v a)) u
    rw [actualFixedHalfspace_zero_eq _ (hv a)]
    filter_upwards [Lp.coeFn_add ((1/2:ℂ)•u) ((Complex.I/2)•H),
      Lp.coeFn_smul (1/2:ℂ) u, Lp.coeFn_smul (Complex.I/2) H,
      actualHilbertPV_eq_sign_multiplier_all_L2 (v a) (hv a) u] with x ha h1 h2 hp
    change ‖((1/2:ℂ) • u+(Complex.I/2)•H) x‖ₑ≤_
    rw [ha, Pi.add_apply, h1, h2, hp]
    change ‖(1/2:ℂ)*u x+(Complex.I/2)*H x‖ₑ≤‖u x‖ₑ+‖H x‖ₑ
    refine (enorm_add_le _ _).trans ?_
    apply add_le_add
    · simp only [←ofReal_norm,norm_mul]
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)
    · simp only [←ofReal_norm,norm_mul]
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_of_le_one_left (norm_nonneg _)
      rw [norm_div,Complex.norm_I]
      norm_num
  filter_upwards [ae_all_iff.mpr h] with x hx
  apply iSup_le
  intro a
  exact (hx a).trans (add_le_add_left (le_iSup (fun b : Fin N=>‖actualHilbertPV (v b) u x‖ₑ) a) _)


lemma actualLabelHilbertMax_aemeasurable {n N : ℕ} (v : Fin N→DVec n) (hv : ∀ a,v a≠0)
    (u : ActualL2 n) : AEMeasurable (actualLabelHilbertMax v u) volume := by
  have he : actualLabelHilbertMax v u =ᵐ[volume] fun x => ⨆ a : Fin N,
      ‖actualFourierMultiplier (actualHilbertSymbol (v a)) u x‖ₑ := by
    filter_upwards [ae_all_iff.mpr (fun a=>actualHilbertPV_eq_sign_multiplier_all_L2 (v a) (hv a) u)] with x h
    unfold actualLabelHilbertMax
    simp_rw [h]
  exact (Measurable.iSup (fun a : Fin N =>
    (Lp.stronglyMeasurable (actualFourierMultiplier (actualHilbertSymbol (v a)) u)).measurable.enorm)).aemeasurable.congr he.symm

theorem actualFixedHalfspace_section8_bound {d : ℕ} (hd : 2≤d) :
    ∃ C : ℝ,0<C ∧ ∀ (N : ℕ),1≤N→∀ (y : Fin N→DVec d) (s : ℝ) (u : ActualL2 (d+1)),
      actualOutputLp 2 (fun x=>⨆ a : Fin N,‖actualFixedHalfspace (actualChartDirection (y a)) s u x‖ₑ)
       ≤ ENNReal.ofReal (C*(N:ℝ)^((((d+1:ℕ):ℝ)/2-1)/(((d+1:ℕ):ℝ)-1))) * ENNReal.ofReal ‖u‖ := by
  have hn : 3≤d+1 := by omega
  obtain ⟨c,C,hc,hC,hbound⟩ := (verified_theorem_1_1 (d+1) hn).2.1 DirectionalKind.Hilbert 2 (by norm_num) le_rfl
  refine ⟨1+C,by positivity,?_⟩
  intro N hN y s u
  let v : Fin N→DVec (d+1) := fun a=>actualChartDirection (y a)
  let g := actualFrequencyShiftModulation (actualChartOffsetVector s) u
  have hv (a : Fin N) : v a≠0 := actualChartDirection_nonzero _
  let V := Finset.univ.image v
  have hV : AdmissibleDirections V N := by
    constructor
    · exact (Finset.card_image_le).trans (by simp)
    · intro w hw
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hw
      exact hv a
  have hinput : actualInputLp 2 g = ENNReal.ofReal ‖g‖ := actualNormOutput_two g
  have hg : Measurable (g : DVec (d+1)→ℂ) := (Lp.stronglyMeasurable g).measurable
  have hfin : actualInputLp 2 g<⊤ := by rw [hinput]; exact ENNReal.ofReal_lt_top
  have H := (hbound N hN).1 V hV g hg hfin
  rw [hinput] at H
  have hLabel : actualOutputLp 2 (actualLabelHilbertMax v g) ≤
      ENNReal.ofReal (C * (N:ℝ)^((((d+1:ℕ):ℝ)/2-1)/(((d+1:ℕ):ℝ)-1))) * ENNReal.ofReal ‖g‖ := by
    simpa only [show actualLabelHilbertMax v g = actualFiniteMax DirectionalKind.Hilbert V g from
      funext (actualLabelHilbert_eq_finset v g)] using H
  have he := actualFixedHalfspace_family_shift_ae y s u
  refine (actualOutputLp_two_mono_ae he.le).trans ?_
  change actualOutputLp 2 (fun x=>⨆ a : Fin N,‖actualFixedHalfspace (v a) 0 g x‖ₑ) ≤ _
  refine (actualOutputLp_two_mono_ae (actualFixedHalfspace_family_zero_le v hv g)).trans ?_
  refine (actualOutputLp_two_add hg.enorm.aemeasurable (actualLabelHilbertMax_aemeasurable v hv g)).trans ?_
  rw [actualNormOutput_two]
  refine (add_le_add_left hLabel _).trans ?_
  have hgNorm : ‖g‖=‖u‖ := actualFrequencyShiftModulation_norm _ _
  rw [hgNorm]
  let a : ℝ := ((((d+1:ℕ):ℝ)/2-1)/(((d+1:ℕ):ℝ)-1))
  have ha : 0≤a := by
    have Hn : (3:ℝ)≤((d+1:ℕ):ℝ) := by exact_mod_cast hn
    dsimp [a]
    exact div_nonneg (by linarith) (by linarith)
  have hp : 1≤(N:ℝ)^a := Real.one_le_rpow (by exact_mod_cast hN) ha
  change ENNReal.ofReal ‖u‖+ENNReal.ofReal (C*(N:ℝ)^a)*ENNReal.ofReal ‖u‖ ≤
    ENNReal.ofReal ((1+C)*(N:ℝ)^a)*ENNReal.ofReal ‖u‖
  calc
    _ ≤ ENNReal.ofReal ((N:ℝ)^a)*ENNReal.ofReal ‖u‖ + ENNReal.ofReal (C*(N:ℝ)^a)*ENNReal.ofReal ‖u‖ := by
      apply add_le_add_right
      calc
        _ = 1*ENNReal.ofReal ‖u‖ := by simp
        _ ≤ _ := mul_le_mul_right' (by simpa using ENNReal.ofReal_le_ofReal hp) _
    _ = _ := by rw [←add_mul,←ENNReal.ofReal_add (by positivity) (by positivity)]; congr 2; ring

end
end R411
