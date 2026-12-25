import R136.BVActualW11
import R136.BVOrientedFubini
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1900000

def stepReal {d:ℕ} (a b:ℝ) (e:BVSpace d) (y:BVSpace d):ℝ:=
  if y∈highHalf 0 e then b else a

lemma stepReal_local {d:ℕ} (a b:ℝ) (e:BVSpace d):LocallyIntegrable (stepReal a b e) volume:=by
  have H:stepReal a b e=(fun y=>a+(b-a)*setIndicator (highHalf 0 e) y):=by
    funext y
    unfold stepReal setIndicator
    by_cases hy:y∈highHalf (0:BVSpace d) e <;> simp [hy]
  rw [H]
  have H1:LocallyIntegrable (fun _ :BVSpace d=>a) volume:=locallyIntegrable_const a
  have H2:LocallyIntegrable (fun y=> (b-a) • setIndicator (highHalf 0 e) y) volume:=
    (setIndicator_localIntegrable (measurableSet_highHalf 0 e)).smul (b-a)
  exact H1.add H2

lemma lineChart_inner_same {n:ℕ} (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    (t:ℝ) (z:Fin n→ℝ):@inner ℝ _ _ (lineChart B i (t,z)) (B i)=t:=by
  rw [real_inner_comm,←B.repr_apply_apply]
  change B.repr (B.repr.symm ((coordSplit i).symm (t,z))) i=t
  rw [B.repr.apply_symm_apply]
  exact coordSplit_symm_apply_same i t z

lemma lineChart_inner_other {n:ℕ} (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    (t:ℝ) (z:Fin n→ℝ) (j:Fin n):@inner ℝ _ _ (lineChart B i (t,z)) (B (i.succAbove j))=z j:=by
  rw [real_inner_comm,←B.repr_apply_apply]
  change B.repr (B.repr.symm ((coordSplit i).symm (t,z))) (i.succAbove j)=z j
  rw [B.repr.apply_symm_apply]
  exact coordSplit_symm_apply_other i t z j

lemma lineChart_line_deriv {n:ℕ} (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    (z:Fin n→ℝ) (t:ℝ):
    HasDerivAt (fun t=>lineChart B i (t,z)) (B i) t:=by
  rw [show (fun t=>lineChart B i (t,z))=(fun t=>lineChart B i (0,z)+t•B i) from funext fun t=>lineChart_affine B i t z]
  simpa using (((hasDerivAt_id t).smul_const (B i)).const_add (lineChart B i (0,z)))

lemma lineChart_test_line_deriv {n:ℕ} (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    (z:Fin n→ℝ) {φ:BVSpace (n+1)→ℝ} (hφ:ContDiff ℝ 1 φ) (t:ℝ):
    HasDerivAt (fun t=>φ (lineChart B i (t,z))) (fderiv ℝ φ (lineChart B i (t,z)) (B i)) t:=
  ((hφ.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t (lineChart_line_deriv B i z t))

lemma lineChart_test_line_FTC {n:ℕ} (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    (z:Fin n→ℝ) {φ:BVSpace (n+1)→ℝ} (hφ:ContDiff ℝ 1 φ) {a b:ℝ} (hab:a≤b):
    (∫ t in Ioo a b,fderiv ℝ φ (lineChart B i (t,z)) (B i))=
      φ (lineChart B i (b,z))-φ (lineChart B i (a,z)):=by
  have hline:Continuous (fun t=>lineChart B i (t,z)):=by
    rw [show (fun t=>lineChart B i (t,z))=(fun t=>lineChart B i (0,z)+t•B i) from funext fun t=>lineChart_affine B i t z]
    fun_prop
  have hCont:Continuous (fun t=>fderiv ℝ φ (lineChart B i (t,z)) (B i)) :=((hφ.continuous_fderiv (by norm_num)).comp hline).clm_apply continuous_const
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>lineChart_test_line_deriv B i z hφ t) (hCont.intervalIntegrable a b)

/-- Integration by parts along an entire oriented line and either open
half-line for any compactly supported smooth test. -/
lemma lineChart_test_integrals {n:ℕ} (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    (z:Fin n→ℝ) {φ:BVSpace (n+1)→ℝ} (hφ:ContDiff ℝ 1 φ) (hK:HasCompactSupport φ):
    (∫ t:ℝ,fderiv ℝ φ (lineChart B i (t,z)) (B i))=0 ∧
    (∫ t in Ioi (0:ℝ),fderiv ℝ φ (lineChart B i (t,z)) (B i))= -φ (lineChart B i (0,z)) ∧
    (∫ t in Iic (0:ℝ),fderiv ℝ φ (lineChart B i (t,z)) (B i))= φ (lineChart B i (0,z)):=by
  obtain ⟨R,hR,hKR⟩:=hK.isBounded.subset_closedBall_lt (0:ℝ) (0:BVSpace (n+1))
  let S:=R+1
  have hS:0<S:=by unfold S;positivity
  have hOut(t:ℝ)(ht:S≤|t|):lineChart B i (t,z)∉tsupport φ:=by
    intro h
    have ht':|t|≤R:=(affineLineChart_ball_coords B i 0 (by simpa [affineLineChart] using hKR h)).1
    unfold S at ht
    linarith
  have hZero(t:ℝ)(ht:S≤|t|):fderiv ℝ φ (lineChart B i (t,z)) (B i)=0:=by
    rw [fderiv_of_notMem_tsupport ℝ (hOut t ht)];rfl
  have hEnd:φ (lineChart B i (S,z))=0:=image_eq_zero_of_notMem_tsupport (hOut S (le_abs_self _))
  have hEnd':φ (lineChart B i (-S,z))=0:=image_eq_zero_of_notMem_tsupport (hOut (-S) (by rw [abs_neg,abs_of_pos hS]))
  let F:=fun t:ℝ=>fderiv ℝ φ (lineChart B i (t,z)) (B i)
  have hFull:(∫ t,F t)=∫ t in Ioo (-S) S,F t:=by
    rw [←integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro t
    by_cases ht:t∈Ioo (-S) S
    · rw [indicator_of_mem ht]
    · rw [indicator_of_notMem ht]
      exact hZero t (le_of_not_gt (by simpa [abs_lt] using ht))
  have hHi:(∫ t in Ioi (0:ℝ),F t)=∫ t in Ioo 0 S,F t:=by
    rw [←integral_indicator measurableSet_Ioi,←integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro t
    by_cases ht:t∈Ioi (0:ℝ)
    · rw [indicator_of_mem ht]
      by_cases ht':t∈Ioo 0 S
      · rw [indicator_of_mem ht']
      · rw [indicator_of_notMem ht']
        exact hZero t (le_trans (le_of_not_gt fun h=>ht' ⟨ht,h⟩) (le_abs_self _))
    · rw [indicator_of_notMem ht,indicator_of_notMem (fun h=>ht h.1)]
  have hLo:(∫ t in Iic (0:ℝ),F t)=∫ t in Ioo (-S) 0,F t:=by
    rw [integral_Iic_eq_integral_Iio,←integral_indicator measurableSet_Iio,←integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro t
    by_cases ht:t∈Iio (0:ℝ)
    · rw [indicator_of_mem ht]
      by_cases ht':t∈Ioo (-S) 0
      · rw [indicator_of_mem ht']
      · rw [indicator_of_notMem ht']
        exact hZero t (le_trans (neg_le_neg_iff.mp (le_of_not_gt fun h=>ht' ⟨by linarith,ht⟩)) (neg_le_abs _))
    · rw [indicator_of_notMem ht,indicator_of_notMem (fun h=>ht h.2)]
  change (∫ t,F t)=0 ∧ (∫ t in Ioi 0,F t)=_ ∧ (∫ t in Iic 0,F t)=_
  rw [hFull,hHi,hLo]
  unfold F
  rw [lineChart_test_line_FTC B i z hφ (by linarith),lineChart_test_line_FTC B i z hφ hS.le,
    lineChart_test_line_FTC B i z hφ (by linarith: -S≤0),hEnd,hEnd',_root_.sub_self,_root_.zero_sub,sub_zero]
  exact ⟨rfl,rfl,rfl⟩

/-- Actual distributional action of a half-space step in its normal
direction, with the exact transverse Euclidean Haar normalization. -/
theorem halfspaceFlux_normal {n:ℕ} (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    (a b:ℝ) {φ:BVSpace (n+1)→ℝ} (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ) (hK:HasCompactSupport φ):
    -(∫ y,stepReal a b (B i) y*fderiv ℝ φ y (B i))=(b-a)*(∫ z:Fin n→ℝ,φ (lineChart B i (0,z))):=by
  have hI:=local_test_product_integrable (stepReal_local a b (B i)) φ (hφ.of_le (by norm_num)) hK (B i)
  rw [integral_affine_line_sections B i 0 hI]
  have H:(fun z:Fin n→ℝ=>∫ t:ℝ,stepReal a b (B i) (0+lineChart B i (0,z)+t•B i)*
    fderiv ℝ φ (0+lineChart B i (0,z)+t•B i) (B i))=
      fun z=> (a-b)*φ (lineChart B i (0,z)):=by
    funext z
    simp only [zero_add,←lineChart_affine B i]
    have hStep(t:ℝ):stepReal a b (B i) (lineChart B i (t,z))=(if 0<t then b else a):=by
      unfold stepReal highHalf
      simp only [mem_setOf_eq,_root_.sub_zero,lineChart_inner_same B i]
    simp_rw [hStep]
    let F:=fun t:ℝ=>fderiv ℝ φ (lineChart B i (t,z)) (B i)
    have hSplit:(fun t:ℝ=>(if 0<t then b else a)*F t)=
        fun t=>(Ioi (0:ℝ)).indicator (fun t=>b*F t) t+(Iic (0:ℝ)).indicator (fun t=>a*F t) t:=by
      funext t
      by_cases ht:0<t <;> simp [ht,mem_Ioi,mem_Iic,le_of_not_gt]
    rw [hSplit]
    have hF:Integrable F volume:=by
      have hC:Continuous F:=by
        unfold F
        apply ((hφ.continuous_fderiv (by norm_num)).comp _).clm_apply continuous_const
        rw [show (fun t=>lineChart B i (t,z))=(fun t=>lineChart B i (0,z)+t•B i) from funext fun t=>lineChart_affine B i t z]
        fun_prop
      have hKF:HasCompactSupport F:=by
        obtain ⟨R,hR,hKR⟩:=hK.isBounded.subset_closedBall_lt (0:ℝ) (0:BVSpace (n+1))
        apply HasCompactSupport.intro (K:=Icc (-R) R) isCompact_Icc
        intro t ht
        have hNot:lineChart B i (t,z)∉tsupport φ:=by
          intro hh
          have H:|t|≤R:=(affineLineChart_ball_coords B i 0 (by simpa [affineLineChart] using hKR hh)).1
          exact ht (abs_le.mp H)
        unfold F
        rw [fderiv_of_notMem_tsupport ℝ hNot];rfl
      exact hC.integrable_of_hasCompactSupport hKF
    rw [integral_add ((hF.const_mul b).indicator measurableSet_Ioi) ((hF.const_mul a).indicator measurableSet_Iic),
      integral_indicator measurableSet_Ioi,integral_indicator measurableSet_Iic,integral_const_mul,integral_const_mul]
    obtain ⟨_,hHi,hLo⟩:=lineChart_test_integrals B i z (hφ.of_le (by norm_num)) hK
    change b*(∫ t in Ioi 0,F t)+a*(∫ t in Iic 0,F t)=_
    rw [hHi,hLo];ring
  rw [H,integral_const_mul]
  ring

end
end R136
