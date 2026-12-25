import R17.FiniteGridBox
import R17.RefinementDefect

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped BigOperators Classical ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 2100000
variable {d:ℕ} [Nonempty (Fin d)]

abbrev LatticeIndex (d M:ℕ):=↥(gridBox d M)

def gridVector (s:ℝ) (p:Fin d→ℤ) (v:X d→X d):X d :=
  ∫ y,tensorHat s p y • v y ∂volume

def gridMass (s:ℝ) (p:Fin d→ℤ) (v:X d→X d):ℝ := ‖gridVector s p v‖

def gridDirection (e:X d) (s:ℝ) (p:Fin d→ℤ) (v:X d→X d):X d :=
  if gridMass s p v=0 then e else (gridMass s p v)⁻¹ • gridVector s p v

lemma gridDirection_unit (e:X d) (he:‖e‖=1) (s:ℝ) (p:Fin d→ℤ) (v:X d→X d):
    ‖gridDirection e s p v‖=1 := by
  unfold gridDirection
  split_ifs with h
  · exact he
  · unfold gridMass at h ⊢
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ h]

lemma gridDirection_vector (e:X d) (s:ℝ) (p:Fin d→ℤ) (v:X d→X d):
    gridMass s p v • gridDirection e s p v=gridVector s p v := by
  unfold gridDirection
  split_ifs with h
  · rw [h,zero_smul]
    exact (norm_eq_zero.mp h).symm
  · rw [smul_smul,mul_inv_cancel₀ h,one_smul]

lemma gridMass_nonneg (s:ℝ) (p:Fin d→ℤ) (v:X d→X d):
    0≤gridMass s p v:=norm_nonneg _

lemma tensorHat_smul_integrable {v:X d→X d} (hv:Integrable v volume)
    {s:ℝ} (hs:0<s) (p:Fin d→ℤ):
    Integrable (fun y=>tensorHat s p y • v y) volume := by
  have hm:Measurable (tensorHat s p):=(tensorHat_lipschitz hs p).continuous.measurable
  apply hv.norm.mono' (hm.aestronglyMeasurable.smul hv.aestronglyMeasurable)
  apply Eventually.of_forall
  intro y
  rw [norm_smul,Real.norm_of_nonneg (tensorHat_nonneg _ _ _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (by unfold tensorHat; exact prod_le_one (fun i _=>hat_nonneg _) (fun i _=>hat_le_one _))

/-- Actual Bochner vector moments obey the finite dyadic refinement,
provided the original support is inside the padded fine-grid box.
The locality condition applies only to the genuine vector field. -/
theorem actual_gridVector_refine {v:X d→X d} (hv:Integrable v volume)
    {s₀:ℝ} (hs:0<s₀) {M:ℕ} (hbox:∀y, v y≠0→∀i,|y i|≤s₀*(M:ℝ))
    (k:ℕ) (p:LatticeIndex d M):
    gridVector (physicalScale s₀ (k+1)) p.1 v=
      ∑q:LatticeIndex d M,actualGridWeight s₀ M k p q • gridVector (physicalScale s₀ k) q.1 v := by
  unfold gridVector
  have H (q:LatticeIndex d M):Integrable (fun y=>tensorHat (physicalScale s₀ k) q.1 y • v y) volume:=
    tensorHat_smul_integrable hv (physicalScale_pos hs _) _
  have H' (q:LatticeIndex d M):Integrable (fun y=>actualGridWeight s₀ M k p q •
    (tensorHat (physicalScale s₀ k) q.1 y • v y)) volume:=(H q).fun_smul _
  simp_rw [←integral_smul]
  rw [←integral_finset_sum _ (fun q _=>H' q)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  by_cases hy:v y=0
  · simp [hy]
  · have hbox':∀i,|y i|≤physicalScale s₀ k*(M:ℝ) :=
      fun i=>(hbox y hy i).trans (mul_le_mul_of_nonneg_right
        (by simpa [physicalScale] using (physicalScale_mono hs (l:=0) (k:=k) (by omega)))
        (Nat.cast_nonneg _))
    have Hf:=actual_finite_refinement (physicalScale_pos hs (k+1)) p.1 (gridBox d M) y
      (fun q hq=>omitted_grid_hat_zero (div_pos (physicalScale_pos hs _) (by norm_num))
        (by rw [physicalScale_succ];exact hbox') hq)
    rw [physicalScale_succ] at Hf
    change tensorHat (physicalScale s₀ (k+1)) p.1 y • v y=
      ∑i:LatticeIndex d M,actualGridWeight s₀ M k p i • (tensorHat (physicalScale s₀ k) i.1 y • v y)
    rw [Hf]
    simp_rw [smul_smul]
    rw [Finset.sum_smul]
    change (∑q∈gridBox d M,(interpolationCoeff (physicalScale s₀ (k+1)) p.1 q*
      tensorHat (physicalScale s₀ k) q y) • v y)=_
    change _=(∑q∈(gridBox d M).attach,
        (actualGridWeight s₀ M k p q*tensorHat (physicalScale s₀ k) q.1 y) • v y)
    unfold actualGridWeight
    rw [sum_attach (gridBox d M) (fun q=>(interpolationCoeff (physicalScale s₀ (k+1)) p.1 q*
      tensorHat (physicalScale s₀ k) q y) • v y)]

/-- Actual finite grid total variation budget. The norm of each genuine
vector moment is bounded by the corresponding absolute integral and the
finite nonnegative hats have pointwise sum at most one. -/
theorem gridMass_sum_le {v:X d→X d} (hv:Integrable v volume)
    {s:ℝ} (hs:0<s) (M:ℕ):
    (∑p:LatticeIndex d M,gridMass s p.1 v)≤∫ y,‖v y‖ ∂volume := by
  have H (p:LatticeIndex d M):gridMass s p.1 v≤∫y,tensorHat s p.1 y*‖v y‖ ∂volume:=by
    unfold gridMass gridVector
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    apply integral_congr_ae (Eventually.of_forall _)
    intro y
    rw [norm_smul,Real.norm_of_nonneg (tensorHat_nonneg _ _ _)]
  refine (sum_le_sum fun p _=>H p).trans ?_
  have hI(p:LatticeIndex d M):Integrable (fun y=>tensorHat s p.1 y*‖v y‖) volume:=by
    convert (tensorHat_smul_integrable hv hs p.1).norm using 1
    funext y
    rw [norm_smul,Real.norm_of_nonneg (tensorHat_nonneg _ _ _)]
  rw [←integral_finset_sum _ (fun p _=>hI p)]
  refine integral_mono (integrable_finset_sum _ (fun p _=>hI p)) hv.norm ?_
  intro y
  change (∑p:LatticeIndex d M,tensorHat s p.1 y*‖v y‖)≤‖v y‖
  rw [←sum_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  change (∑p∈(gridBox d M).attach,tensorHat s p.1 y)≤1
  rw [sum_attach (gridBox d M) (fun p=>tensorHat s p y)]
  exact finite_tensorHats_subpartition s _ y

end
end R17
