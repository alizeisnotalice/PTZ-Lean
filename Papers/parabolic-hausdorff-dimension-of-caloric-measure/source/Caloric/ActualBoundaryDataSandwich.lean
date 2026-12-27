import Caloric.ActualEssentialBoundaryLimit

/-! Pointwise ambient upper/lower continuous envelopes of bounded
continuous essential-subspace data at a prescribed point. No
closedness of the subspace or Tietze extension premise. This lets
the eventual analytic PWB comparison derive the full pointwise BG
continuous-data boundary limit from ambient test equality. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory BoundedContinuousFunction Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real Metric
set_option maxHeartbeats 1200000

theorem actual_BCF_subspace_sandwich {X:Type*}[MetricSpace X]
    (E:Set X)(q:E)(φ:E→ᵇℝ){ε:ℝ}(hε:0<ε):
    ∃L U:X→ᵇℝ,(∀y:E,L y.val≤φ y∧φ y≤U y.val)∧
      L q.val=φ q-ε∧U q.val=φ q+ε:=by
  let M:=‖φ‖+ε
  have hM:0≤M:=by unfold M;positivity
  obtain ⟨r,hr,hNear⟩:=Metric.continuousAt_iff.mp (show ContinuousAt φ q from φ.continuous.continuousAt) ε hε
  let χ(w:X):ℝ:=max 0 (1-dist w q.val/r)
  have hχ:Continuous χ:=continuous_const.max (continuous_const.sub ((continuous_id.dist continuous_const).div_const r))
  have hχ0(w:X):0≤χ w:=le_max_left _ _
  have hχ1(w:X):χ w≤1:=by
    have hD:0≤dist w q.val:=dist_nonneg
    exact max_le (by norm_num) (by linarith [div_nonneg hD hr.le])
  have hχQ:χ q.val=1:=by simp [χ]
  have hQ:|φ q|≤‖φ‖:=by simpa [Real.norm_eq_abs] using φ.norm_coe_le_norm q
  have hQ':-M≤φ q-ε∧φ q+ε≤M:=by unfold M;exact ⟨by linarith [(abs_le.mp hQ).1],by linarith [(abs_le.mp hQ).2]⟩
  let l(w:X):ℝ:=χ w*(φ q-ε)+(1-χ w)*(-M)
  let u(w:X):ℝ:=χ w*(φ q+ε)+(1-χ w)*M
  have hl:Continuous l:= (hχ.mul continuous_const).add ((continuous_const.sub hχ).mul continuous_const)
  have hu:Continuous u:= (hχ.mul continuous_const).add ((continuous_const.sub hχ).mul continuous_const)
  have hLbound(w:X):|l w|≤M:=by
    have h0:=hχ0 w
    have h1:=hχ1 w
    have hh:=mul_le_mul_of_nonneg_left hQ'.1 h0
    have hq:φ q-ε≤M:=by linarith [hQ'.2,hε]
    have hh':=mul_le_mul_of_nonneg_left hq h0
    have hMneg:-M≤M:=by linarith
    have hhh:=mul_le_mul_of_nonneg_left hMneg (sub_nonneg.mpr h1)
    unfold l
    exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  have hUbound(w:X):|u w|≤M:=by
    have h0:=hχ0 w
    have h1:=hχ1 w
    have hh:=mul_le_mul_of_nonneg_left hQ'.2 h0
    have hq:-M≤φ q+ε:=by linarith [hQ'.1,hε]
    have hh':=mul_le_mul_of_nonneg_left hq h0
    have hMneg:-M≤M:=by linarith
    have hhh:=mul_le_mul_of_nonneg_left hMneg (sub_nonneg.mpr h1)
    unfold u
    exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  let L:X→ᵇℝ:=BoundedContinuousFunction.mkOfBound ⟨l,hl⟩ (2*M) (fun x y=>by
    change dist (l x) (l y)≤2*M
    have h:=dist_triangle (l x) 0 (l y)
    rw [dist_comm (0:ℝ) (l y)] at h
    simp only [Real.dist_eq,sub_zero] at h ⊢
    exact h.trans (by linarith [hLbound x,hLbound y]))
  let U:X→ᵇℝ:=BoundedContinuousFunction.mkOfBound ⟨u,hu⟩ (2*M) (fun x y=>by
    change dist (u x) (u y)≤2*M
    have h:=dist_triangle (u x) 0 (u y)
    rw [dist_comm (0:ℝ) (u y)] at h
    simp only [Real.dist_eq,sub_zero] at h ⊢
    exact h.trans (by linarith [hUbound x,hUbound y]))
  refine ⟨L,U,?_,?_,?_⟩
  · intro y
    change l y.val≤φ y∧φ y≤u y.val
    have hY:|φ y|≤‖φ‖:=by simpa [Real.norm_eq_abs] using φ.norm_coe_le_norm y
    have hY':-M≤φ y∧φ y≤M:=by unfold M;exact ⟨by linarith [(abs_le.mp hY).1],by linarith [(abs_le.mp hY).2]⟩
    by_cases hN:dist y.val q.val<r
    · have hDist:dist (φ y) (φ q)<ε:=hNear (show dist y q<r from hN)
      rw [Real.dist_eq] at hDist
      have hAbs:=abs_lt.mp hDist
      have h0:=hχ0 y.val
      have h1:=hχ1 y.val
      have hL:=mul_le_mul_of_nonneg_left (show φ q-ε≤φ y by linarith) h0
      have hL':=mul_le_mul_of_nonneg_left hY'.1 (sub_nonneg.mpr h1)
      have hU:=mul_le_mul_of_nonneg_left (show φ y≤φ q+ε by linarith) h0
      have hU':=mul_le_mul_of_nonneg_left hY'.2 (sub_nonneg.mpr h1)
      unfold l u
      exact ⟨by nlinarith,by nlinarith⟩
    · have he:χ y.val=0:=max_eq_left (by
        have h:1≤dist y.val q.val/r:=(le_div_iff₀ hr).2 (by simpa using le_of_not_gt hN)
        linarith)
      simpa [l,u,he] using hY'
  · change l q.val=φ q-ε
    simp [l,hχQ]
  · change u q.val=φ q+ε
    simp [u,hχQ]

end Caloric.Actual
