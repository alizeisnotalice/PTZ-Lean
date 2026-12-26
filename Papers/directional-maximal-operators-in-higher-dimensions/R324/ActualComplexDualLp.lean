import R324.ActualPositiveDualLp
import R324.ActualSublinearInterpolation
namespace R324
open MeasureTheory Set Filter Real Complex
open scoped ENNReal NNReal Topology Classical ComplexConjugate BigOperators
noncomputable section
set_option maxHeartbeats 3200000
def complexNormPhase (z:ℂ):ℂ:=if z=0 then 0 else z/(‖z‖:ℂ)
lemma complexNormPhase_measurable:Measurable complexNormPhase:=by
  unfold complexNormPhase
  exact Measurable.ite (measurableSet_singleton 0) measurable_const (measurable_id.div (Complex.continuous_ofReal.measurable.comp continuous_norm.measurable))
lemma complexNormPhase_norm_le (z:ℂ):‖complexNormPhase z‖≤1:=by
  unfold complexNormPhase
  split_ifs with h
  · norm_num
  · rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr h)]
lemma complexNormPhase_pair (z:ℂ):z*conj (complexNormPhase z)=(‖z‖:ℂ):=by
  unfold complexNormPhase
  split_ifs with h
  · simp [h]
  · rw [map_div₀,Complex.conj_ofReal,←mul_div_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
    have hN:(‖z‖:ℂ)≠0:=by exact_mod_cast norm_ne_zero_iff.mpr h
    field_simp <;> ring
lemma complexNorming_pair (z:ℂ){h:ℝ}(hh:0≤h):
    z*conj (complexNormPhase z*(h:ℂ))=(‖z‖*h:ℝ):=by
  rw [map_mul,Complex.conj_ofReal,←mul_assoc,complexNormPhase_pair,Complex.ofReal_mul]

theorem actual_complex_scalar_dual {F:Plane→ℂ}(hmF:Measurable F){M:ℝ}(hMF:∀x,‖F x‖≤M)
    {p:ℝ}(hp:1<p)(D:ℝ≥0∞)
    (hTest:∀g:Plane→ℂ,BoundedData volume g→ENNReal.ofReal ‖∫x,F x*conj (g x)‖≤
      D*(∫⁻x,ENNReal.ofReal (‖g x‖^(p/(p-1))))^(1/(p/(p-1)))):
    (∫⁻x,ENNReal.ofReal (‖F x‖^p))≤D^p:=by
  have hM:0≤M:=(norm_nonneg (F 0)).trans (hMF 0)
  have h:=actual_positive_dual_moment (F:=fun x=>ENNReal.ofReal ‖F x‖) hmF.norm.ennreal_ofReal
    (B:=ENNReal.ofReal M) ENNReal.ofReal_ne_top (fun x=>ENNReal.ofReal_le_ofReal (hMF x)) hp D
  simp_rw [←ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith:0≤p)]
  apply h
  intro u hmu hiu hu hBu
  let s:=p/(p-1)
  have hs:0<s:=div_pos (by linarith) (by linarith)
  obtain ⟨N,hN⟩:=hBu
  have hN0:0≤N:=(hu 0).trans (hN 0)
  let g:Plane→ℂ:=fun x=>complexNormPhase (F x)*(u x:ℂ)
  have hmg:Measurable g:=(complexNormPhase_measurable.comp hmF).mul (Complex.continuous_ofReal.measurable.comp hmu)
  have hgB:∀x,‖g x‖≤u x:=by
    intro x
    unfold g
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hu x)]
    exact (mul_le_mul_of_nonneg_right (complexNormPhase_norm_le _) (hu x)).trans_eq (one_mul _)
  have hig:Integrable g:=hiu.mono' hmg.aestronglyMeasurable (Eventually.of_forall hgB)
  have hG:=hTest g ⟨hmg,hig,N,hN0,fun x=>(hgB x).trans (hN x)⟩
  have hEq:∀x,F x*conj (g x)=(‖F x‖*u x:ℝ):=fun x=>complexNorming_pair _ (hu x)
  have hI:Integrable (fun x=>‖F x‖*u x):=by
    apply (hiu.const_mul M).mono' (hmF.norm.mul hmu).aestronglyMeasurable
    exact Eventually.of_forall fun x=>by
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hu x))]
      exact mul_le_mul_of_nonneg_right (hMF x) (hu x)
  simp_rw [hEq] at hG
  rw [integral_complex_ofReal,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun x=>mul_nonneg (norm_nonneg _) (hu x)),
    ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun x=>mul_nonneg (norm_nonneg _) (hu x))] at hG
  simp_rw [ENNReal.ofReal_mul (norm_nonneg _)] at hG
  refine hG.trans (mul_le_mul_left' (ENNReal.rpow_le_rpow (lintegral_mono (fun x=>ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow (norm_nonneg _) (hgB x) hs.le))) (by positivity:0≤1/s)) _)
end
end R324
