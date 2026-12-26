import Directional.GaussianVectorization
import R324.ActualShiftMultiplier
import R324.ActualSublinearInterpolation
namespace Directional
open MeasureTheory ProbabilityTheory Set Filter Complex Real Finset R324
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000

def scalarHeatDifference (j:ℤ)(f:ℝ → ℂ)(x:ℝ):ℂ:=
  scalarHeat (heatScale j) f x-scalarHeat (heatScale (j+1)) f x
lemma scalarHeat_eq_shift (v:ℝ≥0)(f:ℝ → ℂ):
    scalarHeat v f=shiftConvolution (gaussianReal 0 v) (fun _=> 1) id f:=by
  funext x
  simp [scalarHeat,shiftConvolution]
lemma scalarHeat_integrable (v:ℝ≥0){f:ℝ → ℂ}(hf:Measurable f)(hi:Integrable f):Integrable (scalarHeat v f):=by
  rw [scalarHeat_eq_shift]
  exact shiftConvolution_integrable _ measurable_const (integrable_const _) measurable_id hf hi

theorem scalar_heatDifference_square_Lp (S:Finset ℤ){g:ℝ → ℂ}(hmg:Measurable g)(hg:Integrable g){M p:ℝ}
    (hM:∀x,‖g x‖ ≤ M)(hp:1 < p):
    (∫⁻x,(∑j∈S,ENNReal.ofReal (‖scalarHeatDifference j g x‖^2))^(p/2)) ≤ 
      2*2^(p/2)*heatAdaptiveLpC p*(∫⁻x,ENNReal.ofReal (‖g x‖^p)):=by
  by_cases hs:S.Nonempty
  · let a:=S.min' hs
    let b:=S.max' hs
    let n:ℕ:=(b-a+1).toNat
    have hn:(n:ℤ)=b-a+1:=Int.toNat_of_nonneg (by linarith [Finset.min'_le S b (Finset.max'_mem _ _)])
    let t:Time n → ℝ≥0:=fun i=> heatScale (a+(i.val:ℤ))
    have ht:Monotone t:=fun i j hij=> heatScale_mono (by change a+(i.val:ℤ) ≤ a+(j.val:ℤ);exact add_le_add_left (by exact_mod_cast hij) _)
    have h:=scalar_heat_monotone_square_Lp t ht hmg hg hM hp
    refine (lintegral_mono (fun x=> ?_)).trans h
    unfold squareMoment
    apply ENNReal.rpow_le_rpow _ (by positivity:p/2 ≥ 0)
    have he:∀i:Fin n,ENNReal.ofReal (‖scalarHeat (t i.succ) g x-scalarHeat (t i.castSucc) g x‖^2)=
      ENNReal.ofReal (‖scalarHeatDifference (a+(i.val:ℤ)) g x‖^2):=by
      intro i
      unfold t scalarHeatDifference
      simp only [Fin.val_succ,Nat.cast_add,Nat.cast_one]
      change ENNReal.ofReal (‖scalarHeat (heatScale (a+((i.val:ℤ)+1))) g x-scalarHeat (heatScale (a+(i.val:ℤ))) g x‖^2)=_
      rw [norm_sub_rev,add_assoc]
    simp_rw [he]
    let e:=fun i:Fin n=> a+(i.val:ℤ)
    have hInject:Function.Injective e:=fun i j h=> Fin.ext (by unfold e at h;exact_mod_cast add_left_cancel h)
    change (∑j∈S,ENNReal.ofReal (‖scalarHeatDifference j g x‖^2)) ≤ ∑i:Fin n,ENNReal.ofReal (‖scalarHeatDifference (e i) g x‖^2)
    rw [←Finset.sum_image (f:=fun j=> ENNReal.ofReal (‖scalarHeatDifference j g x‖^2)) hInject.injOn]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _=> bot_le)
    intro j hj
    have hja:=Finset.min'_le S j hj
    have hjb:=Finset.le_max' S j hj
    have hej:a+((j-a).toNat:ℤ)=j:=by rw [Int.toNat_of_nonneg (sub_nonneg.mpr hja)];ring
    have hjn:(j-a).toNat < n:=by
      rw [←Int.ofNat_lt,Int.toNat_of_nonneg (sub_nonneg.mpr hja),hn];linarith
    exact Finset.mem_image.mpr ⟨⟨(j-a).toNat,hjn⟩,Finset.mem_univ _,hej⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp [ENNReal.zero_rpow_of_pos (show 0 < p/2 by linarith)]

lemma scalarHeatDifference_measurable (j:ℤ){f:ℝ → ℂ}(hf:Measurable f):Measurable (scalarHeatDifference j f):=
  (scalarHeat_measurable _ hf).sub (scalarHeat_measurable _ hf)

lemma scalarHeat_randomComplex {I:Type*}[Fintype I](v:ℝ≥0)(f:I → ℝ → ℂ)(hf:∀i,Measurable (f i))
    (hB:∀i,∃M:ℝ,∀x,‖f i x‖ ≤ M)(z:I → ℝ)(x:ℝ):
    scalarHeat v (fun y=> randomComplex (fun i=> f i y) z) x=
      randomComplex (fun i=> scalarHeat v (f i) x) z:=by
  have hi:∀i,Integrable (fun s:ℝ=> f i (x-s)) (gaussianReal 0 v):=by
    intro i
    obtain ⟨M,hM⟩:=hB i
    exact (integrable_const M).mono' (((hf i).comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
      (Eventually.of_forall fun _=> hM _)
  unfold scalarHeat randomComplex
  rw [integral_finset_sum _ (fun i _=> (hi i).const_mul _)]
  apply Finset.sum_congr rfl
  intro i hi'
  exact integral_const_mul _ _

lemma scalarHeatDifference_randomComplex {I:Type*}[Fintype I](j:ℤ)(f:I → ℝ → ℂ)(hf:∀i,Measurable (f i))
    (hB:∀i,∃M:ℝ,∀x,‖f i x‖ ≤ M)(z:I → ℝ)(x:ℝ):
    scalarHeatDifference j (fun y=> randomComplex (fun i=> f i y) z) x=
      randomComplex (fun i=> scalarHeatDifference j (f i) x) z:=by
  unfold scalarHeatDifference
  rw [scalarHeat_randomComplex _ f hf hB,scalarHeat_randomComplex _ f hf hB]
  unfold randomComplex
  simp_rw [mul_sub,Finset.sum_sub_distrib]

def scalarHeatSqC (p:ℝ):ℝ≥0∞:=2*2^(p/2)*heatAdaptiveLpC p
def scalarHeatVectorC (p:ℝ):ℝ≥0∞:=(gaussianLower p)⁻¹*scalarHeatSqC p*gaussianUpper p
lemma scalarHeatSqC_finite {p:ℝ}(hp:1 < p):scalarHeatSqC p≠⊤:=
  ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num))) (heatAdaptiveLpC_ne_top _)
lemma scalarHeatVectorC_finite {p:ℝ}(hp:1 < p):scalarHeatVectorC p≠⊤:=
  ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (gaussianLower_pos (by linarith:0 < p)).ne')
    (scalarHeatSqC_finite hp)) (gaussianUpper_finite (by linarith))

/-- Actual all-p heat difference estimate with an arbitrary independent
finite Hilbert-valued input family, via the verified Gaussian vectorizer. -/
theorem scalar_heatDifference_vector_Lp {I:Type*}[Fintype I](S:Finset ℤ)(f:I → ℝ → ℂ)
    (hf:∀i,Measurable (f i))(hi:∀i,Integrable (f i))
    (hB:∀i,∃M:ℝ,∀x,‖f i x‖ ≤ M){p:ℝ}(hp:1 < p):
    (∫⁻x,(∑j∈S,∑i,ENNReal.ofReal (‖scalarHeatDifference j (f i) x‖^2))^(p/2)) ≤ 
      scalarHeatVectorC p*(∫⁻x,(∑i,ENNReal.ofReal (‖f i x‖^2))^(p/2)):=by
  let g:I → S → ℝ → ℂ:=fun i j=> scalarHeatDifference j.val (f i)
  have hg:∀i j,Measurable (g i j):=fun i j=> scalarHeatDifference_measurable j.val (hf i)
  have h:=actual_gaussian_vectorize (J:=S) volume volume hp (scalarHeatSqC p) f g hf hg (fun z=> ?_ )
  · have he:∀x,(∑j:S,∑i,ENNReal.ofReal (‖g i j x‖^2))=∑j∈S,∑i,ENNReal.ofReal (‖scalarHeatDifference j (f i) x‖^2):=
      fun x=>by
        unfold g
        exact Finset.sum_attach S (fun j:ℤ=>∑i,ENNReal.ofReal (‖scalarHeatDifference j (f i) x‖^2))
    simp_rw [he] at h
    exact h
  · let F:=fun x:ℝ=> randomComplex (fun i=> f i x) z
    have hmF:Measurable F:=Finset.univ.measurable_sum (fun i _=> measurable_const.mul (hf i))
    have hiF:Integrable F:=integrable_finset_sum _ (fun i _=> (hi i).const_mul _)
    let M:I → ℝ:=fun i=> Classical.choose (hB i)
    have hM:∀i x,‖f i x‖ ≤ M i:=fun i=> Classical.choose_spec (hB i)
    have hMF:∀x,‖F x‖ ≤ ∑i,‖(z i:ℂ)‖*M i:=by
      intro x
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _=> by rw [norm_mul];exact mul_le_mul_of_nonneg_left (hM i x) (norm_nonneg _)))
    have h:=scalar_heatDifference_square_Lp S hmF hiF hMF hp
    have he:∀x,squareMoment (fun j:S=> randomComplex (fun i=> g i j x) z) p=
        (∑j∈S,ENNReal.ofReal (‖scalarHeatDifference j F x‖^2))^(p/2):=by
      intro x
      unfold squareMoment
      have hEq:∀j:S,randomComplex (fun i=> g i j x) z=scalarHeatDifference j.val F x:=
        fun j=> (scalarHeatDifference_randomComplex j.val f hf hB z x).symm
      simp_rw [hEq]
      congr 1
      exact Finset.sum_attach S (fun j:ℤ=>ENNReal.ofReal (‖scalarHeatDifference j F x‖^2))
    simp_rw [he]
    exact h

end
end Directional
