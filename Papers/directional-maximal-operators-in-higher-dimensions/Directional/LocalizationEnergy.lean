import Directional.LocalizationPointwise
namespace Directional
open MeasureTheory Set Filter Real Finset Complex R324
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform SchwartzMap RealInnerProductSpace ContDiff ComplexConjugate
noncomputable section
set_option maxHeartbeats 3300000
variable {n:ℕ}

def localizationTheta (p:ℝ):ℝ:=min 1 (p/2)
lemma localizationTheta_pos {p:ℝ}(hp:1<p):0<localizationTheta p:=lt_min (by norm_num) (by linarith)
lemma localizationTheta_le_one (p:ℝ):localizationTheta p≤1:=min_le_left _ _
def augmentationFactor (d:ℕ)(p:ℝ):ℝ≥0∞:=(2:ℝ≥0∞)^p*(1+coordinateEnergyC d p)
lemma augmentedEnergy_bound (d:ℕ)(p:ℝ){B:ℝ≥0∞}(hB:1≤B):
    augmentedEnergyC d p B≤augmentationFactor d p*B:=by
  unfold augmentedEnergyC augmentationFactor
  rw [mul_assoc,add_mul,one_mul]
  exact mul_le_mul_left' (add_le_add_left (le_mul_of_one_le_right' hB) B) _
lemma sequenceFactor_bound (d:ℕ){p:ℝ}(hp:1<p){A B:ℝ≥0∞}(hA:1≤A)(hB:1≤B):
    directionalSequenceFactor d p A B≤augmentationFactor d p*B^(localizationTheta p)*A^(1-localizationTheta p):=by
  unfold directionalSequenceFactor localizationTheta
  split_ifs with h
  · rw [min_eq_left (by linarith: (1:ℝ)≤p/2),sub_self,ENNReal.rpow_zero,ENNReal.rpow_one,mul_one]
    exact augmentedEnergy_bound d p hB
  · have hP:0≤p/2:=by linarith
    have hQ:0≤1-p/2:=by linarith
    rw [min_eq_right (by linarith: p/2≤(1:ℝ))]
    refine (mul_le_mul' (ENNReal.rpow_le_rpow (augmentedEnergy_bound d p hB) hP)
      (ENNReal.rpow_le_rpow (augmentedEnergy_bound d p hA) hQ)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hP,ENNReal.mul_rpow_of_nonneg _ _ hQ,
      show augmentationFactor d p^(p/2)*B^(p/2)*(augmentationFactor d p^(1-p/2)*A^(1-p/2))=
        (augmentationFactor d p^(p/2)*augmentationFactor d p^(1-p/2))*B^(p/2)*A^(1-p/2) by ring,
      ←ENNReal.rpow_add_of_nonneg _ _ hP hQ,show p/2+(1-p/2)=1 by ring,ENNReal.rpow_one]
lemma localizationFactor_ge_one {p:ℝ}(hp:1<p){A B:ℝ≥0∞}(hA:1≤A)(hB:1≤B):
    1≤ B^(localizationTheta p)*A^(1-localizationTheta p):=by
  have a:0≤localizationTheta p:=(localizationTheta_pos hp).le
  have b:0≤1-localizationTheta p:=sub_nonneg.mpr (localizationTheta_le_one p)
  have H:=mul_le_mul' (ENNReal.rpow_le_rpow hB a) (ENNReal.rpow_le_rpow hA b)
  simpa using H

lemma finite_ennreal_sum_rpow {I:Type*}(S:Finset I)(f:I→ℝ≥0∞){p:ℝ}(hp:0<p):
    (∑i∈S,f i)^p≤(S.card:ℝ≥0∞)^p*∑i∈S,f i^p:=by
  let B:=⨆i:S,f i
  have he:∀i∈S,f i≤B:=fun i hi=>le_iSup (fun i:S=>f i) ⟨i,hi⟩
  have hSum:∑i∈S,f i≤(S.card:ℝ≥0∞)*B:=(Finset.sum_le_sum fun i hi=>he i hi).trans_eq (by simp [nsmul_eq_mul])
  have hB:B^p≤∑i∈S,f i^p:=by
    unfold B
    rw [ennreal_rpow_isup _ hp]
    exact iSup_le (fun i=>Finset.single_le_sum (f:=fun i=>f i^p) (fun _ _=>bot_le) i.property)
  exact (ENNReal.rpow_le_rpow hSum hp.le).trans ((ENNReal.mul_rpow_of_nonneg _ _ hp.le).le.trans
    (mul_le_mul_left' hB _))

def localizationEnergyC (n:ℕ)(p:ℝ):ℝ≥0∞:=
  1+(directionalPointC n)^p*(2:ℝ≥0∞)^p*(coordinateEnergyC (n+1) p+
    ((allNonemptyPairs n).card:ℝ≥0∞)^p*augmentationFactor (n+1) p*
      ∑Γ∈allNonemptyPairs n,actualRatioC Γ p)
lemma localizationEnergyC_ge_one (n:ℕ)(p:ℝ):1≤localizationEnergyC n p:=le_self_add
lemma augmentationFactor_finite (d:ℕ){p:ℝ}(hp:1<p):augmentationFactor d p≠⊤:=by
  unfold augmentationFactor coordinateEnergyC
  exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num))
    (ENNReal.add_ne_top.mpr ⟨by norm_num,ENNReal.pow_ne_top ENNReal.ofReal_ne_top⟩)
lemma localizationEnergyC_finite (n:ℕ){p:ℝ}(hp:1<p):localizationEnergyC n p≠⊤:=by
  unfold localizationEnergyC
  apply ENNReal.add_ne_top.mpr
  refine ⟨by norm_num,ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) (directionalPointC_finite n))
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num))) ?_⟩
  apply ENNReal.add_ne_top.mpr
  refine ⟨ENNReal.pow_ne_top ENNReal.ofReal_ne_top,ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)) (augmentationFactor_finite _ hp))
    (ENNReal.sum_ne_top.mpr (fun Γ _=>actualRatioC_finite Γ hp))⟩

lemma localization_energy_complex (S:Finset (DSpace n))(hS:∀u∈S,∀i,0<u i)
    {p:ℝ}(hp:1<p){A B:ℝ≥0∞}(hA:AllLineEnergy (↑S:Set (DSpace n)) p A)
    (hB:∀s:CoordinatePair (n+1),∀l:ℤ,AllLineEnergy (ratioSlice (coordForm s.val.1) (coordForm s.val.2) l S) p B)
    (hA1:1≤A)(hB1:1≤B)
    {f:DSpace n→ℂ}(hf:Continuous f)(hfi:Integrable f)(hF:Integrable (𝓕 f))(hpos:∀x,f x=((‖f x‖:ℝ):ℂ))
    {M:ℝ}(hM:∀x,‖f x‖≤M):
    (∫⁻x,lineMax (↑S:Set (DSpace n)) (fun y=>ENNReal.ofReal ‖f y‖) x^p)≤
      localizationEnergyC n p*B^(localizationTheta p)*A^(1-localizationTheta p)*
        (∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  let F:=fun x:DSpace n=>ENNReal.ofReal ‖f x‖
  let C:=coordinateStrong (n+1) F
  let R:=fun Γ:Finset (CoordinatePair (n+1))=>cellReceiver S Γ f
  let J:=allNonemptyPairs n
  let W:=fun x=>∑Γ∈J,R Γ x
  let E:=∫⁻x:DSpace n,ENNReal.ofReal (‖f x‖^p)
  let Q:=B^(localizationTheta p)*A^(1-localizationTheta p)
  have hp0:0<p:=by linarith
  have hQ:1≤Q:=localizationFactor_ge_one hp hA1 hB1
  have hmC:Measurable C:=coordinateStrong_measurable _ hf.measurable.norm.ennreal_ofReal
  have hmR:∀Γ,Measurable (R Γ):=fun Γ=>cellReceiver_measurable S Γ hfi hF
  have hmW:Measurable W:=Finset.measurable_sum _ (fun Γ _=>hmR Γ)
  have hC: (∫⁻x,C x^p)≤coordinateEnergyC (n+1) p*E:=by
    have H:=coordinateStrong_energy (n+1) hp F hf.measurable.norm.ennreal_ofReal
    simp_rw [F,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le] at H
    exact H
  have hR:∀Γ∈J,(∫⁻x,R Γ x^p)≤augmentationFactor (n+1) p*Q*actualRatioC Γ p*E:=by
    intro Γ hΓ
    have hNE:Γ.Nonempty:=Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hΓ).1
    refine (cellReceiver_energy S hS Γ hNE hf hfi hF hM hp hA hB).trans ?_
    exact mul_le_mul_right' (mul_le_mul_right' ((sequenceFactor_bound (n+1) hp hA1 hB1).trans_eq (by unfold Q;ring)) _) _
  have hW: (∫⁻x,W x^p)≤(J.card:ℝ≥0∞)^p*(augmentationFactor (n+1) p*Q*(∑Γ∈J,actualRatioC Γ p)*E):=by
    refine (lintegral_mono (fun x=>finite_ennreal_sum_rpow J (fun Γ=>R Γ x) hp0)).trans ?_
    rw [lintegral_const_mul _ (Finset.measurable_sum _ fun Γ _=>(hmR Γ).pow_const _),
      lintegral_finset_sum _ (fun Γ _=>(hmR Γ).pow_const _)]
    refine mul_le_mul_left' ((Finset.sum_le_sum hR).trans_eq ?_) _
    simp_rw [←Finset.sum_mul,←Finset.mul_sum]
  have hP:∀x:DSpace n,lineMax (↑S:Set (DSpace n)) F x^p≤
      (directionalPointC n)^p*(2:ℝ≥0∞)^p*(C x^p+W x^p):=by
    intro x
    refine (ENNReal.rpow_le_rpow (actual_localization_pointwise S hS hf hfi hF hpos hM x) hp0.le).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,mul_assoc]
    exact mul_le_mul_left' (ennreal_add_rpow_upper (C x) (W x) hp0.le) _
  refine (lintegral_mono hP).trans ?_
  rw [lintegral_const_mul _ ((hmC.pow_const _).add (hmW.pow_const _)),lintegral_add_left (hmC.pow_const _)]
  refine (mul_le_mul_left' (add_le_add hC hW) _).trans ?_
  rw [mul_assoc (localizationEnergyC n p) (B^(localizationTheta p)) (A^(1-localizationTheta p))]
  change _ ≤ localizationEnergyC n p*Q*E
  refine le_trans (b:= (directionalPointC n)^p*(2:ℝ≥0∞)^p*(coordinateEnergyC (n+1) p*Q*E+
      (J.card:ℝ≥0∞)^p*(augmentationFactor (n+1) p*Q*(∑Γ∈J,actualRatioC Γ p)*E))) ?_ ?_
  · exact mul_le_mul_left' (add_le_add_right (mul_le_mul_right' ((le_mul_of_one_le_right' hQ):coordinateEnergyC (n+1) p≤coordinateEnergyC (n+1) p*Q) E) _) _
  · let K:ℝ≥0∞:=(directionalPointC n)^p*(2:ℝ≥0∞)^p*(coordinateEnergyC (n+1) p+
      (J.card:ℝ≥0∞)^p*augmentationFactor (n+1) p*(∑Γ∈J,actualRatioC Γ p))
    change _≤(1+K)*Q*E
    calc
      _=K*Q*E:=by unfold K;ring
      _≤_:=mul_le_mul_right' (mul_le_mul_right' (le_add_left le_rfl) _) _

def complexSchwartz (f:SchwartzMap (DSpace n) ℝ):SchwartzMap (DSpace n) ℂ where
  toFun:=fun x=>(f x:ℂ)
  smooth':=Complex.ofRealCLM.contDiff.comp f.smooth'
  decay':=by
    intro k m
    obtain ⟨C,hC,h⟩:=f.decay k m
    refine ⟨C,fun x=>?_⟩
    change ‖x‖^k*‖iteratedFDeriv ℝ m (Complex.ofRealLI ∘ f) x‖≤C
    have hE:‖iteratedFDeriv ℝ m (Complex.ofRealLI ∘ (f:DSpace n→ℝ)) x‖=‖iteratedFDeriv ℝ m (f:DSpace n→ℝ) x‖:=
      Complex.ofRealLI.norm_iteratedFDeriv_comp_left (f:= (f:DSpace n→ℝ)) (x:=x) f.smooth'.contDiffAt (by exact_mod_cast le_top)
    rw [hE]
    exact h x

/-- The actual nonnegative Schwartz single-step localization estimate.
Only the crude full-family scalar energy and exact slice energies are
inputs; all-frequency ratio and geometric majorization have been proved. -/
theorem actual_localization_single_step (S:Finset (DSpace n))(hS:∀u∈S,∀i,0<u i)
    {p:ℝ}(hp:1<p){A B:ℝ≥0∞}(hA:AllLineEnergy (↑S:Set (DSpace n)) p A)
    (hB:∀s:CoordinatePair (n+1),∀l:ℤ,AllLineEnergy (ratioSlice (coordForm s.val.1) (coordForm s.val.2) l S) p B)
    (hA1:1≤A)(hB1:1≤B)(f:SchwartzMap (DSpace n) ℝ)(hf:∀x,0≤f x):
    (∫⁻x,lineMax (↑S:Set (DSpace n)) (fun y=>ENNReal.ofReal (f y)) x^p)≤
      localizationEnergyC n p*B^(min 1 (p/2))*A^(1-min 1 (p/2))*(∫⁻x,(ENNReal.ofReal (f x))^p):=by
  let g:=complexSchwartz f
  obtain ⟨M,hM,hMd⟩:=g.decay 0 0
  have hG:∀x,‖g x‖≤M:=fun x=>by simpa using hMd x
  have hPos:∀x,g x=((‖g x‖:ℝ):ℂ):=by
    intro x
    change (f x:ℂ)=(‖(f x:ℂ)‖:ℂ)
    simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hf x)]
  have h:=localization_energy_complex S hS hp hA hB hA1 hB1 g.continuous g.integrable (schwartz_fourier_integrable g) hPos hG
  have he:∀x,‖g x‖=f x:=fun x=>by change ‖(f x:ℂ)‖=f x;simp [Real.norm_eq_abs,abs_of_nonneg (hf x)]
  simp_rw [he,←ENNReal.ofReal_rpow_of_nonneg (hf _) (by linarith:0≤p),localizationTheta] at h
  exact h
end
end Directional
