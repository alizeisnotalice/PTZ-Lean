import R136.BVCoordinateFubini
import R136.BVLevelLocality
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

def shrinkingCutoff {n:ℕ} (K:Set (BVSpace n)) (hK:IsCompact K) (j:ℕ):BVSpace n→ℝ:=
  Classical.choose (compact_smooth_cutoff hK (isOpen_thickening (δ:=1/((j:ℝ)+1)) (E:=K))
    (self_subset_thickening (by positivity) K))

lemma shrinkingCutoff_spec {n:ℕ} (K:Set (BVSpace n)) (hK:IsCompact K) (j:ℕ):
    ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (shrinkingCutoff K hK j) ∧
      HasCompactSupport (shrinkingCutoff K hK j) ∧
      tsupport (shrinkingCutoff K hK j)⊆thickening (1/((j:ℝ)+1)) K ∧
      (∀ x,0 ≤ shrinkingCutoff K hK j x ∧ shrinkingCutoff K hK j x ≤ 1) ∧
      (∀ x∈K,shrinkingCutoff K hK j x=1):=by
  unfold shrinkingCutoff
  exact Classical.choose_spec (compact_smooth_cutoff hK (isOpen_thickening (δ:=1/((j:ℝ)+1)) (E:=K))
    (self_subset_thickening (by positivity) K))

lemma shrinkingCutoff_tendsto {n:ℕ} (K:Set (BVSpace n)) (hK:IsCompact K) (x:BVSpace n):
    Tendsto (fun j:ℕ=>shrinkingCutoff K hK j x) atTop (𝓝 (K.indicator (fun _=>1) x)):=by
  by_cases h:x∈K
  · rw [indicator_of_mem h]
    exact tendsto_const_nhds.congr (fun j=>((shrinkingCutoff_spec K hK j).2.2.2.2 x h).symm)
  · rw [indicator_of_notMem h]
    have hN:Kᶜ∈𝓝 x:=hK.isClosed.isOpen_compl.mem_nhds h
    obtain ⟨r,hr,hrK⟩:=Metric.mem_nhds_iff.mp hN
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iio_mem_nhds hr)] with j hj
    have hz:x∉thickening (1/((j:ℝ)+1)) K:=by
      intro hk
      rcases mem_thickening_iff.mp hk with ⟨y,hy,hxy⟩
      exact hrK (by rw [mem_ball,dist_comm];exact hxy.trans hj) hy
    exact (image_eq_zero_of_notMem_tsupport (fun h=>hz ((shrinkingCutoff_spec K hK j).2.2.1 h))).symm

lemma test_proj_derivative {n:ℕ} (i:Fin (n+1)) (φ:BVSpace (n+1)→ℝ) (χ:BVSpace n→ℝ)
    (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ) (hχ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) χ)
    (x:BVSpace (n+1)):
    fderiv ℝ (fun x=>χ (dropCoord i x)*φ x) x (EuclideanSpace.single i 1)=
      χ (dropCoord i x)*fderiv ℝ φ x (EuclideanSpace.single i 1):=by
  have H:=((hχ.differentiable (by norm_num) (dropCoord i x)).hasFDerivAt.comp x (dropCoord i).hasFDerivAt).mul
    ((hφ.differentiable (by norm_num) x).hasFDerivAt)
  change fderiv ℝ (fun x=>(χ ∘ dropCoord i) x*φ x) x (EuclideanSpace.single i 1)=_
  rw [H.fderiv]
  simp [dropCoord_basis_zero,ContinuousLinearMap.comp_apply,smul_eq_mul,mul_comm]

/-- The directional derivative vanishes on the full cylinder over a
transverse compact Lebesgue-null set. This is a true distributional proof
using smooth transverse cutoffs and dominated convergence. -/
theorem actualBV_directional_projection_null {n:ℕ} {u:BVSpace (n+1)→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) (i:Fin (n+1))
    (K:Set (BVSpace n)) (hK:IsCompact K) (h0:volume K=0):
    ∀ᵐ x ∂G.mass.restrict (dropCoord i ⁻¹' K),G.polar x i=0:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  let v:=EuclideanSpace.single i (1:ℝ)
  let A:=dropCoord i ⁻¹' K
  have hA:MeasurableSet A:=(dropCoord i).continuous.measurable hK.measurableSet
  have hAv:volume A=0:=dropCoord_null_preimage i hK.measurableSet h0
  let χ:=shrinkingCutoff K hK
  have hSm(j:ℕ):ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (χ j):=(shrinkingCutoff_spec K hK j).1
  have hBd(j:ℕ)(x:BVSpace n):0 ≤ χ j x ∧ χ j x ≤ 1:=(shrinkingCutoff_spec K hK j).2.2.2.1 x
  have hPt(x:BVSpace (n+1)):Tendsto (fun j:ℕ=>χ j (dropCoord i x)) atTop (𝓝 (A.indicator (fun _=>1) x)):=by
    exact shrinkingCutoff_tendsto K hK (dropCoord i x)
  have hInner(x:BVSpace (n+1)):@inner ℝ _ _ (G.polar x) v=G.polar x i:=by
    simp [v,EuclideanSpace.inner_single_right]
  have hI:Integrable (fun x=>@inner ℝ _ _ (G.polar x) v) G.mass:=polar_inner_integrable G v
  have hTest(φ:BVSpace (n+1)→ℝ) (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ) (hφK:HasCompactSupport φ):
      (∫ x in A,φ x*@inner ℝ _ _ (G.polar x) v ∂G.mass)=0:=by
    let a:=fun x=>u x*fderiv ℝ φ x v
    let b:=fun x=>φ x*@inner ℝ _ _ (G.polar x) v
    have ha:Integrable a volume:=local_test_product_integrable hu φ (hφ.of_le (by norm_num)) hφK v
    have hb:Integrable b G.mass:=polar_test_integrable G φ hφ.continuous hφK v
    have hAct(j:ℕ):-(∫ x,χ j (dropCoord i x)*a x)=∫ x,χ j (dropCoord i x)*b x ∂G.mass:=by
      have hC:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (fun x=>χ j (dropCoord i x)*φ x):=((hSm j).comp (dropCoord i).contDiff).mul hφ
      have hCk:HasCompactSupport (fun x=>χ j (dropCoord i x)*φ x):=hφK.mul_left
      have H:=G.ibp _ hC hCk (subset_univ _) v
      have HD(x:BVSpace (n+1)):fderiv ℝ (fun x=>χ j (dropCoord i x)*φ x) x v=
          χ j (dropCoord i x)*fderiv ℝ φ x v:=test_proj_derivative i φ (χ j) hφ (hSm j) x
      change -(∫ x,u x*fderiv ℝ (fun x=>χ j (dropCoord i x)*φ x) x v)=
        ∫ x,(χ j (dropCoord i x)*φ x)*@inner ℝ _ _ (G.polar x) v ∂G.mass at H
      simp_rw [HD,mul_left_comm (u _),mul_assoc] at H
      exact H
    have hBt(j:ℕ)(x:BVSpace (n+1)):‖χ j (dropCoord i x)‖ ≤ 1:=by
      rw [Real.norm_of_nonneg (hBd j _).1];exact (hBd j _).2
    have hLimA:Tendsto (fun j:ℕ=>∫ x,χ j (dropCoord i x)*a x) atTop (𝓝 0):=by
      rw [←integral_zero (α:=BVSpace (n+1)) (μ:=volume) (G:=ℝ)]
      apply tendsto_integral_filter_of_dominated_convergence (fun x=>‖a x‖)
      · exact Eventually.of_forall (fun j=>((hSm j).continuous.comp (dropCoord i).continuous).aestronglyMeasurable.mul ha.aestronglyMeasurable)
      · exact Eventually.of_forall (fun j=>Eventually.of_forall (fun x=>by
          rw [norm_mul];exact (mul_le_mul_of_nonneg_right (hBt j x) (norm_nonneg _)).trans_eq (one_mul _)))
      · exact ha.norm
      · rw [ae_iff]
        have H:∀ x∉A,Tendsto (fun j:ℕ=>χ j (dropCoord i x)*a x) atTop (𝓝 (0:ℝ)):=by
          intro x hx
          have h:=hPt x
          rw [indicator_of_notMem hx] at h
          simpa using h.mul_const (a x)
        exact measure_mono_null (fun x hx=>by by_contra hn;exact hx (H x hn)) hAv
    have hLimB:Tendsto (fun j:ℕ=>∫ x,χ j (dropCoord i x)*b x ∂G.mass) atTop (𝓝 (∫ x in A,b x ∂G.mass)):=by
      rw [←integral_indicator hA]
      apply tendsto_integral_filter_of_dominated_convergence (fun x=>‖b x‖)
      · exact Eventually.of_forall (fun j=>((hSm j).continuous.comp (dropCoord i).continuous).aestronglyMeasurable.mul hb.aestronglyMeasurable)
      · exact Eventually.of_forall (fun j=>Eventually.of_forall (fun x=>by
          rw [norm_mul];exact (mul_le_mul_of_nonneg_right (hBt j x) (norm_nonneg _)).trans_eq (one_mul _)))
      · exact hb.norm
      · apply Eventually.of_forall
        intro x
        have H: A.indicator (fun _=>(1:ℝ)) x*b x=A.indicator b x:=by
          by_cases hx:x∈A <;> simp [indicator_of_mem,indicator_of_notMem,hx]
        simpa only [H] using (hPt x).mul_const (b x)
    have H:=hLimA.neg
    simp_rw [hAct,neg_zero] at H
    exact (tendsto_nhds_unique hLimB H)
  have hz:=ae_eq_zero_of_integral_contDiff_smul_eq_zero (hI.integrableOn (s:=A)).locallyIntegrable
    (fun φ hφ hK=>hTest φ hφ hK)
  filter_upwards [hz] with x hx
  rwa [hInner] at hx

end
end R136
