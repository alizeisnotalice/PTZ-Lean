import R324.ActualGaussianPath
namespace R324
open MeasureTheory ProbabilityTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2300000
variable {n:ℕ}

lemma heldValue_prefix_congr {a b:ℕ→ℝ}(lam:ℝ)(k:ℕ)(h:∀j,j≤k→a j=b j):
    heldValue a lam k=heldValue b lam k:=by
  induction k with
  | zero=>exact h 0 le_rfl
  | succ k ih=>
    rw [heldValue,heldValue,h (k+1) le_rfl,ih (fun j hj=>h j (hj.trans (Nat.le_succ _)))]
lemma pendingValue_prefix_congr {a b:ℕ→ℝ}(lam:ℝ)(k:ℕ)(h:∀j,j≤k→a j=b j):
    pendingValue a lam k=pendingValue b lam k:=by
  unfold pendingValue
  rw [h k le_rfl,heldValue_prefix_congr lam k h]

/-- A genuine finite Gaussian path has zero integrated cross term for
every bounded measurable predictable prefix functional. -/
theorem actual_heatPath_cross_zero (s:ℕ→ℝ≥0)(hs:Antitone s){f:Plane→ℝ}(hmf:Measurable f)(hf:Integrable f)
    {M:ℝ}(hM:∀x,|f x|≤M)(k:ℕ)(B:Plane×(Fin (n+1)→Plane)→ℝ)
    (hmB:Measurable B){C:ℝ}(hB:∀p,|B p|≤C)
    (hPrev:∀i:Fin (n+1),i.val=k→∀x z t,B (x,Function.update z i t)=B (x,z)):
    (∫p,B p*(heatPath s f (k+1) p-heatPath s f k p) ∂gaussianPathMeasure n s)=0:=by
  by_cases hk:k < n+1
  · let i:Fin (n+1):=⟨k,hk⟩
    let D:=fun p:Plane×(Fin (n+1)→Plane)=>heatPath s f (k+1) p-heatPath s f k p
    have hMD:Measurable D:=(heatPath_measurable s hmf _).sub (heatPath_measurable s hmf _)
    have hID:Integrable D (gaussianPathMeasure n s):=(heatPath_integrable s hmf hf hM _).sub (heatPath_integrable s hmf hf hM _)
    have hI:Integrable (fun p=>B p*D p) (gaussianPathMeasure n s):=
      by simpa only [mul_comm] using hID.bdd_mul hmB.aestronglyMeasurable ⟨C,fun p=>by simpa [Real.norm_eq_abs] using hB p⟩
    change (∫p,B p*D p ∂gaussianPathMeasure n s)=0
    unfold gaussianPathMeasure at *
    rw [integral_prod _ hI]
    have hF:∀x:Plane,(∫z,B (x,z)*D (x,z) ∂gaussianNoise n s)=0:=by
      intro x
      let P:(Fin (n+1)→Plane)→ℝ:=fun z=>B (x,z)*D (x,z)
      have hmP:Measurable P:=(hmB.mul hMD).comp (measurable_const.prodMk measurable_id)
      have hPI:Integrable P (gaussianNoise n s):=by
        apply (integrable_const (C*(2*M))).mono' hmP.aestronglyMeasurable
        apply Eventually.of_forall
        intro z
        have hD:|D (x,z)|≤2*M:=(abs_sub _ _).trans (by linarith [heatPath_bound s hmf hM (k+1) (x,z),heatPath_bound s hmf hM k (x,z)])
        unfold P
        rw [Real.norm_eq_abs,abs_mul]
        have hC:0≤C:=(abs_nonneg (B (x,z))).trans (hB (x,z))
        exact mul_le_mul (hB (x,z)) hD (abs_nonneg (D (x,z))) hC
      apply actual_pi_fiber_integral_zero (gaussianSteps (n:=n) s) i (0:Plane) P hPI
      intro z
      have hP:∀t:Plane,P (Function.update z i t)=B (x,z)*(heatPath s f (i.val+1) (x,Function.update z i t)-heatPath s f i.val (x,z)):=by
        intro t
        unfold P D
        rw [hPrev i rfl,heatPath_update_before s f x z i t (by rfl:k ≤ i.val)]
      simp_rw [hP]
      rw [integral_const_mul]
      have hIi:Integrable (fun t=>heatPath s f (i.val+1) (x,Function.update z i t)) (gaussianSteps s i):=by
        apply (integrable_const M).mono'
        · exact ((heatPath_measurable s hmf _).comp (measurable_const.prodMk (measurable_update (a:=i) z))).aestronglyMeasurable
        · exact Eventually.of_forall fun t=>by simpa [Real.norm_eq_abs] using heatPath_bound s hmf hM _ (x,Function.update z i t)
      rw [integral_sub hIi (integrable_const _),heatPath_update_integral s hs hmf hM]
      simp
    simp_rw [hF]
    exact integral_zero _ _
  · have he:∀p:Plane×(Fin (n+1)→Plane),heatPath s f (k+1) p=heatPath s f k p:=by
      intro p
      unfold heatPath
      rw [min_eq_right (by omega:n+1 ≤ k+1),min_eq_right (by omega:n+1 ≤ k)]
    simp_rw [he,sub_self,mul_zero]
    exact integral_zero _ _

/-- The actual finite reversed Gaussian chain has genuine L² jump
control, paid by its final heat sample. -/
theorem actual_heatPath_jump_L2 (s:ℕ→ℝ≥0)(hs:Antitone s){f:Plane→ℝ}(hmf:Measurable f)(hf:Integrable f)
    {M lam:ℝ}(hM:∀x,|f x|≤M)(hlam:0<lam):
    ENNReal.ofReal (lam^2)*(∫⁻p,(finiteJumpCount (fun i:Time (n+1)=>heatPath s f i.val p) (2*lam):ℝ≥0∞)
      ∂gaussianPathMeasure n s)≤
      ∫⁻p,ENNReal.ofReal ((heatPath s f (n+1) p)^2) ∂gaussianPathMeasure n s:=by
  apply actual_cross_zero_finite_jump_L2 (fun k=>heatPath_measurable s hmf k) (fun k=>heatPath_integrable s hmf hf hM k)
    (heatPath_bound s hmf hM) hlam (n+1)
  · intro k
    let B:=fun p:Plane×(Fin (n+1)→Plane)=>pendingValue (fun j=>heatPath s f j p) lam k
    apply actual_heatPath_cross_zero s hs hmf hf hM k B
      (pendingValue_measurable (fun j=>heatPath_measurable s hmf j) lam k)
      (fun p=>heldValue_error _ hlam.le k)
    intro i hi x z t
    apply pendingValue_prefix_congr
    intro j hj
    exact heatPath_update_before s f x z i t (hj.trans_eq hi.symm)
  · intro k
    apply actual_heatPath_cross_zero s hs hmf hf hM k (heatPath s f k) (heatPath_measurable s hmf k) (heatPath_bound s hmf hM k)
    intro i hi x z t
    exact heatPath_update_before s f x z i t hi.symm.le
end
end R324
