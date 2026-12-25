import R407.ActualTraceAverageReceiver
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
attribute [local instance] Matrix.normedAddCommGroup Matrix.seminormedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
variable (p:ℝ)[Fact (1≤p)]
variable (E:Set (RealMat d))(hE:MeasurableSet E)(hEf:volume E<∞)(F:Finset Γ)

lemma orbitCellBasis_norm (t r:Γ):‖orbitCellBasis D hD E hE hEf t r‖=Real.sqrt (volume (D∩E)).toReal:=by
  unfold orbitCellBasis
  rw [norm_indicatorConstLp (by norm_num: (2:ℝ≥0∞)≠0) (by norm_num:(2:ℝ≥0∞)≠∞),
    norm_one,one_mul,measureReal_def,orbitCellSet_measure D hD E t r,ENNReal.toReal_ofNat,Real.sqrt_eq_rpow]

variable (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable (hDX:D⊆nonsingular d)(hU:∀x∈nonsingular d,∃! x':D×Γ,realDualAct ρ x'.2 x'.1.val=x)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)

/-- Actual finite Haar coefficient average bound at the exact L² volume
power, with a constant depending only on the fixed finite labels and p. -/
theorem localHaarAverageL_bound (hE0:volume (D∩E)≠0)(f:HaarHilbert (actualHaar ρ)):
    ‖localHaarAverageL D hD p E hE hEf F ρ hDX hU hdis f‖≤
      ‖matrixToSchattenL p F‖*(Real.sqrt (volume (D∩E)).toReal)⁻¹*‖f‖:=by
  let v:=Real.sqrt (volume (D∩E)).toReal
  have hvol:0<(volume (D∩E)).toReal:=ENNReal.toReal_pos hE0 ((measure_mono inter_subset_right).trans_lt hEf).ne
  have hv:0<v:=Real.sqrt_pos.mpr hvol
  have hv2:v^2=(volume (D∩E)).toReal:=Real.sq_sqrt hvol.le
  let A:=localHaarAverageMatrix D hD E hE hEf F ρ hDX hU hdis f
  have hEntry (i j:F):‖A i j‖≤v⁻¹*‖f‖:=by
    unfold A localHaarAverageMatrix
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hvol.le]
    have h:=norm_inner_le_norm (𝕜:=ℂ) (orbitCellBasis D hD E hE hEf i.val j.val⁻¹)
      (actualOrbitHilbertEquiv ρ D hD hDX hU hdis f)
    rw [orbitCellBasis_norm D hD E hE hEf,LinearIsometryEquiv.norm_map] at h
    change _≤v*‖f‖ at h
    have h' := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hvol.le)
    calc
      _ ≤ (volume (D∩E)).toReal⁻¹*(v*‖f‖):=h'
      _ = v⁻¹*‖f‖:=by rw [←hv2]; field_simp; ring
  have hA:‖A‖≤v⁻¹*‖f‖:=by
    exact (Matrix.norm_le_iff (mul_nonneg (inv_nonneg.mpr hv.le) (norm_nonneg f))).mpr hEntry
  change ‖matrixToSchattenL p F A‖≤_
  exact ((matrixToSchattenL p F).le_opNorm A).trans ((mul_le_mul_of_nonneg_left hA (norm_nonneg _)).trans_eq (by rw [mul_assoc]))
end
end R407
