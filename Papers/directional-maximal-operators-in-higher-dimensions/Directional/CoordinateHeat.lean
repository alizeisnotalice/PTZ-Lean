import Directional.ScalarDyadicHeat
import Directional.ActualAxisAE
namespace Directional
open MeasureTheory ProbabilityTheory Set Filter Complex Real Finset R324
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1700000
variable {n:ℕ}

def coordinateSplit (i:Fin (n+1)):EVec (n+1)≃ᵐ ℝ×(Fin n → ℝ):=
  (EuclideanSpace.measurableEquiv (Fin (n+1))).trans (MeasurableEquiv.piFinSuccAbove (fun _=> ℝ) i)
lemma coordinateSplit_preserving (i:Fin (n+1)):MeasurePreserving (coordinateSplit i):=
  (volume_preserving_piFinSuccAbove (fun _=> ℝ) i).comp (EuclideanSpace.volume_preserving_measurableEquiv _)
lemma coordinateSplit_fst (i:Fin (n+1))(x:EVec (n+1)):(coordinateSplit i x).1=x i:=rfl
lemma coordinateSplit_snd (i:Fin (n+1))(x:EVec (n+1))(k:Fin n):(coordinateSplit i x).2 k=x (i.succAbove k):=rfl
lemma coordinateSplit_sub_single (i:Fin (n+1))(x:EVec (n+1))(s:ℝ):
    coordinateSplit i (x-s•EuclideanSpace.single i (1:ℝ))=
      ((coordinateSplit i x).1-s,(coordinateSplit i x).2):=by
  apply Prod.ext
  · rw [coordinateSplit_fst,coordinateSplit_fst]
    simp [EuclideanSpace.single_apply]
  · funext k
    rw [coordinateSplit_snd,coordinateSplit_snd]
    simp [EuclideanSpace.single_apply,Fin.succAbove_ne i k]
lemma coordinateSplit_symm_sub (i:Fin (n+1))(x:ℝ)(z:Fin n → ℝ)(s:ℝ):
    (coordinateSplit i).symm (x,z)-s•EuclideanSpace.single i (1:ℝ)=(coordinateSplit i).symm (x-s,z):=by
  apply (coordinateSplit i).injective
  rw [coordinateSplit_sub_single,MeasurableEquiv.apply_symm_apply,MeasurableEquiv.apply_symm_apply]

def coordinateHeat (i:Fin (n+1))(v:ℝ≥0)(f:EVec (n+1) → ℂ)(x:EVec (n+1)):ℂ:=
  ∫s,f (x-s•EuclideanSpace.single i (1:ℝ)) ∂gaussianReal 0 v
lemma coordinateHeat_eq_shift (i:Fin (n+1))(v:ℝ≥0)(f:EVec (n+1) → ℂ):
    coordinateHeat i v f=shiftConvolution (gaussianReal 0 v) (fun _=> 1)
      (fun s:ℝ=> s•EuclideanSpace.single i (1:ℝ)) f:=by
  funext x
  simp [coordinateHeat,shiftConvolution]
lemma coordinateHeat_measurable (i:Fin (n+1))(v:ℝ≥0){f:EVec (n+1) → ℂ}(hf:Measurable f):
    Measurable (coordinateHeat i v f):=by
  unfold coordinateHeat
  have hm:Measurable (fun z:EVec (n+1)×ℝ=> f (z.1-z.2•EuclideanSpace.single i (1:ℝ))):=
    hf.comp (measurable_fst.sub (measurable_snd.smul_const _))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν:=gaussianReal 0 v)).measurable
lemma coordinateHeat_bound (i:Fin (n+1))(v:ℝ≥0){f:EVec (n+1) → ℂ}{M:ℝ}(hM:∀x,‖f x‖ ≤ M)(x:EVec (n+1)):
    ‖coordinateHeat i v f x‖ ≤ M:=by
  unfold coordinateHeat
  simpa using norm_integral_le_of_norm_le_const (μ:=gaussianReal 0 v) (f:=fun s:ℝ=> f (x-s•EuclideanSpace.single i (1:ℝ)))
    (Eventually.of_forall fun _=> hM _)
lemma coordinateHeat_integrable (i:Fin (n+1))(v:ℝ≥0){f:EVec (n+1) → ℂ}
    (hf:Measurable f)(hi:Integrable f):Integrable (coordinateHeat i v f):=by
  rw [coordinateHeat_eq_shift]
  exact shiftConvolution_integrable _ measurable_const (integrable_const _) (measurable_id.smul_const _) hf hi
lemma coordinateHeat_continuous (i:Fin (n+1))(v:ℝ≥0){f:EVec (n+1) → ℂ}
    (hf:Continuous f){M:ℝ}(hM:∀x,‖f x‖ ≤ M):Continuous (coordinateHeat i v f):=by
  rw [coordinateHeat_eq_shift]
  exact shiftConvolution_continuous _ (integrable_const _) (measurable_id.smul_const _) hf hM
lemma coordinateHeat_chart (i:Fin (n+1))(v:ℝ≥0)(f:EVec (n+1) → ℂ)(x:ℝ)(z:Fin n → ℝ):
    coordinateHeat i v f ((coordinateSplit i).symm (x,z))=
      scalarHeat v (fun y=> f ((coordinateSplit i).symm (y,z))) x:=by
  unfold coordinateHeat scalarHeat
  simp_rw [coordinateSplit_symm_sub]
lemma coordinateHeat_fourier (i:Fin (n+1))(v:ℝ≥0){f:EVec (n+1) → ℂ}(hf:Measurable f)(hi:Integrable f)(ξ:EVec (n+1)):
    𝓕 (coordinateHeat i v f) ξ=(Real.exp (-2*π^2*(v:ℝ)*(ξ i)^2):ℂ)*𝓕 f ξ:=by
  rw [coordinateHeat_eq_shift]
  have h:=actual_shiftConvolution_fourier (gaussianReal 0 v) (h:=fun _:ℝ=>(1:ℂ)) (z:=fun s:ℝ=>s•EuclideanSpace.single i (1:ℝ)) measurable_const (integrable_const _) (measurable_id.smul_const _) hf hi ξ
  rw [h]
  congr 1
  unfold shiftMultiplier
  simp only [one_mul,real_inner_smul_left,EuclideanSpace.inner_single_left,map_one]
  change (∫s:ℝ,cexp (↑(-2*π*(s*ξ i))*I) ∂gaussianReal 0 v)=_
  have he:∀s:ℝ,-2*π*(s*ξ i)= -2*π*s*ξ i:=fun s=> by ring
  simp_rw [he]
  exact gaussianReal_fourier_phase v (ξ i)

def coordinateHeatDifference (i:Fin (n+1))(j:ℤ)(f:EVec (n+1) → ℂ)(x:EVec (n+1)):ℂ:=
  coordinateHeat i (heatScale j) f x-coordinateHeat i (heatScale (j+1)) f x
lemma coordinateHeatDifference_measurable (i:Fin (n+1))(j:ℤ){f:EVec (n+1) → ℂ}(hf:Measurable f):
    Measurable (coordinateHeatDifference i j f):=
  (coordinateHeat_measurable i _ hf).sub (coordinateHeat_measurable i _ hf)
lemma coordinateHeatDifference_integrable (i:Fin (n+1))(j:ℤ){f:EVec (n+1) → ℂ}(hf:Measurable f)(hi:Integrable f):
    Integrable (coordinateHeatDifference i j f):=
  (coordinateHeat_integrable i _ hf hi).sub (coordinateHeat_integrable i _ hf hi)
lemma coordinateHeatDifference_bound (i:Fin (n+1))(j:ℤ){f:EVec (n+1) → ℂ}{M:ℝ}(hM:∀x,‖f x‖ ≤ M)(x:EVec (n+1)):
    ‖coordinateHeatDifference i j f x‖ ≤ 2*M:=
  (norm_sub_le _ _).trans ((add_le_add (coordinateHeat_bound i _ hM x) (coordinateHeat_bound i _ hM x)).trans_eq (by ring))

/-- True arbitrary coordinate Hilbert square estimate, on Euclidean
space of every finite dimension, by actual disintegration. -/
theorem coordinate_heatDifference_vector_Lp {I:Type*}[Fintype I](i:Fin (n+1))(S:Finset ℤ)
    (f:I → EVec (n+1) → ℂ)(hf:∀a,Measurable (f a))(hi:∀a,Integrable (f a))
    (hB:∀a,∃M:ℝ,∀x,‖f a x‖ ≤ M){p:ℝ}(hp:1 < p):
    (∫⁻x,(∑j∈S,∑a,ENNReal.ofReal (‖coordinateHeatDifference i j (f a) x‖^2))^(p/2)) ≤ 
      scalarHeatVectorC p*(∫⁻x,(∑a,ENNReal.ofReal (‖f a x‖^2))^(p/2)):=by
  let X:=EVec (n+1)
  let Z:=Fin n → ℝ
  let e:=coordinateSplit i
  let F:I → ℝ×Z → ℂ:=fun a z=> f a (e.symm z)
  let V:X → ℝ≥0∞:=fun x=> (∑j∈S,∑a,ENNReal.ofReal (‖coordinateHeatDifference i j (f a) x‖^2))^(p/2)
  let U:X → ℝ≥0∞:=fun x=> (∑a,ENNReal.ofReal (‖f a x‖^2))^(p/2)
  have hmV:Measurable V:=(Finset.measurable_sum _ (fun j _=> Finset.univ.measurable_sum
    (fun a _=> ((coordinateHeatDifference_measurable i j (hf a)).norm.pow_const 2).ennreal_ofReal))).pow_const _
  have hmU:Measurable U:=(Finset.univ.measurable_sum (fun a _=> ((hf a).norm.pow_const 2).ennreal_ofReal)).pow_const _
  have hFm:∀a,Measurable (F a):=fun a=> (hf a).comp e.symm.measurable
  have hFi:∀a,Integrable (F a) ((volume:Measure ℝ).prod (volume:Measure Z)):=fun a=> 
    ((coordinateSplit_preserving i).symm e).integrable_comp_emb e.symm.measurableEmbedding |>.2 (hi a)
  have hSlice:∀ᵐz:Z ∂volume,∀a,Integrable (fun x:ℝ=> F a (x,z)) volume:=
    ae_all_iff.mpr fun a=> (hFi a).prod_left_ae
  have hV:∀z:Z,∀x:ℝ,V (e.symm (x,z))=
      (∑j∈S,∑a,ENNReal.ofReal (‖scalarHeatDifference j (fun y=> F a (y,z)) x‖^2))^(p/2):=by
    intro z x
    unfold V coordinateHeatDifference scalarHeatDifference
    dsimp [e]
    simp_rw [coordinateHeat_chart]
    rfl
  have hSlicePay:∀ᵐz:Z ∂volume,(∫⁻x:ℝ,V (e.symm (x,z)))  ≤  scalarHeatVectorC p*(∫⁻x:ℝ,U (e.symm (x,z))):=by
    filter_upwards [hSlice] with z hz
    simp_rw [hV z]
    exact scalar_heatDifference_vector_Lp S (fun a x=> F a (x,z))
      (fun a=> (hFm a).comp (measurable_id.prodMk measurable_const)) hz (fun a=> 
        ⟨Classical.choose (hB a),fun x=> Classical.choose_spec (hB a) _⟩) hp
  change (∫⁻x,V x) ≤ scalarHeatVectorC p*(∫⁻x,U x)
  rw [←((coordinateSplit_preserving i).symm e).lintegral_comp hmV,
    ←((coordinateSplit_preserving i).symm e).lintegral_comp hmU]
  change (∫⁻z:ℝ×Z,V (e.symm z) ∂(volume:Measure ℝ).prod volume) ≤ 
    scalarHeatVectorC p*(∫⁻z:ℝ×Z,U (e.symm z) ∂(volume:Measure ℝ).prod volume)
  have hMV:Measurable (fun z:ℝ×Z=>V (e.symm z)):=hmV.comp e.symm.measurable
  have hMU:Measurable (fun z:ℝ×Z=>U (e.symm z)):=hmU.comp e.symm.measurable
  rw [lintegral_prod_symm (fun z:ℝ×Z=>V (e.symm z)) hMV.aemeasurable,lintegral_prod_symm (fun z:ℝ×Z=>U (e.symm z)) hMU.aemeasurable]
  rw [←lintegral_const_mul _ hMU.lintegral_prod_left']
  exact lintegral_mono_ae hSlicePay

end
end Directional
