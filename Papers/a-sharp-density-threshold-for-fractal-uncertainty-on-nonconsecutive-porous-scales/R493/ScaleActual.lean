import R493.WeightMass
namespace R493
open MeasureTheory Set Filter Metric
open scoped ENNReal Classical FourierTransform
noncomputable section
set_option maxHeartbeats 1800000

lemma dilation_distance {d : ℕ} (t : ℝ) (ht : 0 < t) (x y : DVec d) :
    dist (t•x) (t•y)=t*dist x y := by
  rw [dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos ht,dist_eq_norm]

lemma dilation_pullback_infDist {d : ℕ} (t : ℝ) (ht : 0 < t)
    (X : Set (DVec d)) (hne : X.Nonempty) (x : DVec d) :
    Metric.infDist (t•x) X=t*Metric.infDist x ((dilationChange t ht.ne')⁻¹' X) := by
  let A := dilationChange (d:=d) t ht.ne'
  let Z := A⁻¹' X
  have hZ : Z.Nonempty := by
    obtain ⟨z,hz⟩ := hne
    exact ⟨A.symm z,by change A (A.symm z)∈ X; rwa [A.apply_symm_apply]⟩
  apply le_antisymm
  · have h : Metric.infDist (t•x) X/t≤Metric.infDist x Z := by
      apply (Metric.le_infDist hZ).mpr
      intro y hy
      have hmem : t•y∈ X := hy
      have hh := Metric.infDist_le_dist_of_mem (x:=t•x) hmem
      rw [dilation_distance t ht] at hh
      exact (div_le_iff₀ ht).2 (by linarith)
    exact (div_le_iff₀ ht).1 h |>.trans_eq (mul_comm _ _)
  · apply (Metric.le_infDist hne).mpr
    intro y hy
    have hy' : A.symm y∈Z := by
      change A (A.symm y)∈ X
      rwa [A.apply_symm_apply]
    have hh := Metric.infDist_le_dist_of_mem (x:=x) hy'
    have hmul := mul_le_mul_of_nonneg_left hh ht.le
    rwa [←dilation_distance t ht,←dilationChange_apply t ht.ne' (A.symm y),A.apply_symm_apply] at hmul

lemma scaleLinePorous {d : ℕ} (t : ℝ) (ht : 0 < t) {S : Set (DVec d)} {ν R : ℝ}
    (h : LinePorous S ν R) : LinePorous ((fun x=>t•x) '' S) ν (t*R) := by
  intro x e he
  let A := dilationChange (d:=d) t ht.ne'
  obtain ⟨u,hu,hsub,hdis⟩ := h (A.symm x) e he
  refine ⟨t*u,?_,?_,?_⟩
  · rw [abs_mul,abs_of_pos ht]
    rw [show t*R/2=t*(R/2) by ring]
    exact mul_le_mul_of_nonneg_left hu ht.le
  · intro y hy
    have hxy : A (A.symm x+u•e)=x+(t*u)•e := by
      rw [map_add,A.apply_symm_apply]
      change x+t•(u•e)=x+(t*u)•e
      rw [smul_smul]
    have hy' : A.symm y∈Metric.ball (A.symm x+u•e) (ν*R) := by
      rw [Metric.mem_ball] at hy ⊢
      rw [←hxy] at hy
      have hdist : dist y (A (A.symm x+u•e))=t*dist (A.symm y) (A.symm x+u•e) := by
        rw [←dilation_distance t ht,←dilationChange_apply t ht.ne' (A.symm y),A.apply_symm_apply]
        rfl
      rw [hdist] at hy
      exact (mul_lt_mul_left ht).mp (by linarith)
    have H := hsub hy'
    rw [Metric.mem_ball] at H ⊢
    have hdist : dist y x=t*dist (A.symm y) (A.symm x) := by
      rw [←dilation_distance t ht,←dilationChange_apply t ht.ne' (A.symm y),
        ←dilationChange_apply t ht.ne' (A.symm x),A.apply_symm_apply,A.apply_symm_apply]
    rw [hdist]
    nlinarith
  · apply Set.disjoint_left.mpr
    intro y hy hY
    rcases hY with ⟨z,hz,rfl⟩
    have hh : x+(t*u)•e=t•(A.symm x+u•e) := by
      rw [smul_add,smul_smul,←dilationChange_apply t ht.ne' (A.symm x),A.apply_symm_apply]
    rw [Metric.mem_ball,hh,dilation_distance t ht] at hy
    have hz' : z∈Metric.ball (A.symm x+u•e) (ν*R) := by
      rw [Metric.mem_ball]
      exact (mul_lt_mul_left ht).mp (by linarith)
    exact Set.disjoint_left.mp hdis hz' hz

lemma scaleBallPorous {d : ℕ} (t : ℝ) (ht : 0 < t) {S : Set (DVec d)} {ν R : ℝ}
    (h : BallPorous S ν R) : BallPorous ((fun x=>t•x) '' S) ν (t*R) := by
  intro x
  let A := dilationChange (d:=d) t ht.ne'
  obtain ⟨z,hsub,hdis⟩ := h (A.symm x)
  refine ⟨t•z,?_,?_⟩
  · intro y hy
    have hy' : A.symm y∈Metric.ball z (ν*R) := by
      rw [Metric.mem_ball] at hy ⊢
      have hdist : dist y (t•z)=t*dist (A.symm y) z := by
        rw [←dilation_distance t ht,←dilationChange_apply t ht.ne' (A.symm y),A.apply_symm_apply]
      rw [hdist] at hy
      exact (mul_lt_mul_left ht).mp (by linarith)
    have H := hsub hy'
    rw [Metric.mem_ball] at H ⊢
    have hdist : dist y x=t*dist (A.symm y) (A.symm x) := by
      rw [←dilation_distance t ht,←dilationChange_apply t ht.ne' (A.symm y),
        ←dilationChange_apply t ht.ne' (A.symm x),A.apply_symm_apply,A.apply_symm_apply]
    rw [hdist]
    nlinarith
  · apply Set.disjoint_left.mpr
    intro y hy hY
    rcases hY with ⟨w,hw,rfl⟩
    rw [Metric.mem_ball,dilation_distance t ht] at hy
    have hw' : w∈Metric.ball z (ν*R) := by
      rw [Metric.mem_ball]
      exact (mul_lt_mul_left ht).mp (by linarith)
    exact Set.disjoint_left.mp hdis hw' hw

/-- Actual rescaled frequency support of a true L² physical dilation. -/
theorem dilation_freqSupport {d : ℕ} (t : ℝ) (ht : 0 < t) (f : ActualL2 d)
    (Y : Set (DVec d)) (hf : FreqSupport f Y) :
    FreqSupport (actualPullback (dilationChange t ht.ne') f) ((fun x=>t•x) '' Y) := by
  let A := dilationChange (d:=d) t ht.ne'
  unfold FreqSupport
  rw [actualFourierL2_pullback]
  filter_upwards [Lp.coeFn_smul (actualJacobianFactor A:ℂ) (actualPullback (actualDualChange A) (actualFourierL2 d f)),
    actualPullback_ae (actualDualChange A) (actualFourierL2 d f),
    (actualLinearChange_qmp (actualDualChange A)).ae hf] with ξ h1 h2 h3
  intro hn
  rw [h1,Pi.smul_apply,h2]
  have hξ : actualDualChange A ξ ∉ Y := by
    intro hmem
    apply hn
    refine ⟨actualDualChange A ξ,hmem,?_⟩
    change t•actualDualChange (dilationChange t ht.ne') ξ=ξ
    rw [dilationDual_apply,←mul_smul,mul_inv_cancel₀ ht.ne',one_smul]
  rw [h3 hξ,smul_zero]

end
end R493
