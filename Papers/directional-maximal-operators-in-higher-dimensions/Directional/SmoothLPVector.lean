import Directional.ScalarSmoothLP
import Directional.CoordinateHeat
namespace Directional
open MeasureTheory Set Filter Real Finset R324
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1900000

def axisVectorC (p:ℝ):ℝ≥0∞:=(dyadicAxisFamily (1:ℝ) (fun _:Unit=> unitRadius)).vectorC p
lemma axisVectorC_finite {p:ℝ}(hp:1 < p):axisVectorC p≠⊤:=
  (dyadicAxisFamily (1:ℝ) (fun _:Unit=> unitRadius)).vectorC_finite hp
def annularEnvelope (P:AnnularSmoothSymbol):ℝ:=Classical.choose (schwartz_one_add_decay (schwartzInv (annularDividerSchwartz P)) 2)
lemma annularEnvelope_pos (P:AnnularSmoothSymbol):0 < annularEnvelope P:=
  (Classical.choose_spec (schwartz_one_add_decay (schwartzInv (annularDividerSchwartz P)) 2)).1
lemma annularEnvelope_bound (P:AnnularSmoothSymbol)(s:ℝ):
    ‖schwartzInv (annularDividerSchwartz P) s‖*(1+|s|)^2 ≤ annularEnvelope P:=by
  simpa only [Real.norm_eq_abs] using
    (Classical.choose_spec (schwartz_one_add_decay (schwartzInv (annularDividerSchwartz P)) 2)).2 s
def smoothLPC (P:AnnularSmoothSymbol)(p:ℝ):ℝ≥0∞:=
  (ENNReal.ofReal (annularEnvelope P)*16)^p*axisVectorC p*scalarHeatVectorC p
lemma smoothLPC_finite (P:AnnularSmoothSymbol){p:ℝ}(hp:1 < p):smoothLPC P p≠⊤:=
  ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num))) (axisVectorC_finite hp)) (scalarHeatVectorC_finite hp)

theorem scalar_scaledLP_vector {I:Type*}[Fintype I](P:AnnularSmoothSymbol)(S:Finset ℤ)
    (f:I → ℝ → ℂ)(hf:∀a,Measurable (f a))(hi:∀a,Integrable (f a)){M:ℝ}
    (hM:∀a x,‖f a x‖ ≤ M){p:ℝ}(hp:1 < p):
    (∫⁻x,(∑j∈S,∑a,ENNReal.ofReal (‖scaledLP P j (f a) x‖^2))^(p/2)) ≤ 
      smoothLPC P p*(∫⁻x,(∑a,ENNReal.ofReal (‖f a x‖^2))^(p/2)):=by
  let g:S×I → ℝ → ℂ:=fun j=> scalarHeatDifference j.1.val (f j.2)
  have hg:∀i,Measurable (g i):=fun i=> scalarHeatDifference_measurable _ (hf i.2)
  have hG:∀i x,‖g i x‖ ≤ 2*M:=by
    intro i x
    unfold g scalarHeatDifference
    exact (norm_sub_le _ _).trans ((add_le_add (scalarHeat_bound _ (hM i.2) x) (scalarHeat_bound _ (hM i.2) x)).trans_eq (by ring))
  let K:=schwartzInv (annularDividerSchwartz P)
  let r:S×I → PosRadius:=fun i=> dyadicRadius i.1.val
  have hA:=axisSchwartzConv_vector r (1:ℝ) (fun _=> K) (annularEnvelope_pos P).le
    (fun _ s=> annularEnvelope_bound P s) g hg hG hp
  have hH:=scalar_heatDifference_vector_Lp S f hf hi (fun a=> ⟨M,hM a⟩) hp
  have he:∀x:ℝ,(∑i:S×I,ENNReal.ofReal (‖axisSchwartzConv (r i) (1:ℝ) K (g i) x‖^2))=
      ∑j∈S,∑a,ENNReal.ofReal (‖scaledLP P j (f a) x‖^2):=by
    intro x
    rw [Fintype.sum_prod_type]
    have h:∀j:S,∀a:I,axisSchwartzConv (r (j,a)) (1:ℝ) K (g (j,a)) x=scaledLP P j.val (f a) x:=by
      intro j a
      exact congrFun (scaledLP_eq_heat P j.val (hf a) (hi a)).symm x
    simp_rw [h]
    exact Finset.sum_attach S (fun j:ℤ=> ∑a:I,ENNReal.ofReal (‖scaledLP P j (f a) x‖^2))
  have he':∀x:ℝ,(∑i:S×I,ENNReal.ofReal (‖g i x‖^2))=
      ∑j∈S,∑a,ENNReal.ofReal (‖scalarHeatDifference j (f a) x‖^2):=by
    intro x
    rw [Fintype.sum_prod_type]
    unfold g
    exact Finset.sum_attach S (fun j:ℤ=> ∑a:I,ENNReal.ofReal (‖scalarHeatDifference j (f a) x‖^2))
  simp_rw [he,he'] at hA
  have hC:(dyadicAxisFamily (1:ℝ) r).vectorC p=axisVectorC p:=rfl
  rw [hC] at hA
  refine hA.trans ((mul_le_mul_left' hH _).trans_eq ?_)
  unfold smoothLPC
  ring

variable {n:ℕ}
def coordinateLP (P:AnnularSmoothSymbol)(i:Fin (n+1))(j:ℤ)(f:EVec (n+1) → ℂ):EVec (n+1) → ℂ:=
  axisSchwartzConv (dyadicRadius j) (EuclideanSpace.single i 1) (schwartzInv P.φ) f
lemma coordinateLP_measurable (P:AnnularSmoothSymbol)(i:Fin (n+1))(j:ℤ){f:EVec (n+1) → ℂ}
    (hf:Measurable f):Measurable (coordinateLP P i j f):=axisSchwartzConv_measurable _ _ _ hf
lemma coordinateLP_integrable (P:AnnularSmoothSymbol)(i:Fin (n+1))(j:ℤ){f:EVec (n+1) → ℂ}
    (hf:Measurable f)(hi:Integrable f):Integrable (coordinateLP P i j f):=axisSchwartzConv_integrable _ _ _ hf hi
lemma coordinateLP_bound (P:AnnularSmoothSymbol)(i:Fin (n+1))(j:ℤ){f:EVec (n+1) → ℂ}
    (hf:Measurable f){M:ℝ}(hM:∀x,‖f x‖ ≤ M)(x:EVec (n+1)):
    ‖coordinateLP P i j f x‖ ≤ M*(∫s:ℝ,‖schwartzInv P.φ s‖):=axisSchwartzConv_bound _ _ _ hf hM x
lemma coordinateLP_continuous (P:AnnularSmoothSymbol)(i:Fin (n+1))(j:ℤ){f:EVec (n+1) → ℂ}
    (hf:Continuous f){M:ℝ}(hM:∀x,‖f x‖ ≤ M):Continuous (coordinateLP P i j f):=axisSchwartzConv_continuous _ _ _ hf hM
lemma coordinateLP_fourier (P:AnnularSmoothSymbol)(i:Fin (n+1))(j:ℤ){f:EVec (n+1) → ℂ}
    (hf:Measurable f)(hi:Integrable f)(ξ:EVec (n+1)):
    𝓕 (coordinateLP P i j f) ξ=P.φ ((dyadicRadius j).val*ξ i)*𝓕 f ξ:=by
  unfold coordinateLP
  rw [axisSchwartzConv_fourier _ _ _ hf hi,schwartzInv_fourier]
  simp [EuclideanSpace.inner_single_left]
lemma coordinateLP_chart (P:AnnularSmoothSymbol)(i:Fin (n+1))(j:ℤ)(f:EVec (n+1) → ℂ)(x:ℝ)(z:Fin n → ℝ):
    coordinateLP P i j f ((coordinateSplit i).symm (x,z))=
      scaledLP P j (fun y=> f ((coordinateSplit i).symm (y,z))) x:=by
  unfold coordinateLP scaledLP
  rw [axisSchwartzConv_apply,axisSchwartzConv_apply]
  simp_rw [coordinateSplit_symm_sub,smul_eq_mul,mul_one]

/-- The actual smooth dyadic LP vector estimate for any coordinate and
all 1 < p < ∞. The proof is the genuine scalar Gaussian LP transfer and
the physical coordinate Fubini disintegration. -/
theorem coordinateLP_vector {I:Type*}[Fintype I](P:AnnularSmoothSymbol)(i:Fin (n+1))(S:Finset ℤ)
    (f:I → EVec (n+1) → ℂ)(hf:∀a,Measurable (f a))(hi:∀a,Integrable (f a)){M:ℝ}
    (hM:∀a x,‖f a x‖ ≤ M){p:ℝ}(hp:1 < p):
    (∫⁻x,(∑j∈S,∑a,ENNReal.ofReal (‖coordinateLP P i j (f a) x‖^2))^(p/2)) ≤ 
      smoothLPC P p*(∫⁻x,(∑a,ENNReal.ofReal (‖f a x‖^2))^(p/2)):=by
  let X:=EVec (n+1)
  let Z:=Fin n → ℝ
  let e:=coordinateSplit i
  let F:I → ℝ×Z → ℂ:=fun a z=> f a (e.symm z)
  let V:X → ℝ≥0∞:=fun x=> (∑j∈S,∑a,ENNReal.ofReal (‖coordinateLP P i j (f a) x‖^2))^(p/2)
  let U:X → ℝ≥0∞:=fun x=> (∑a,ENNReal.ofReal (‖f a x‖^2))^(p/2)
  have hmV:Measurable V:=(Finset.measurable_sum _ (fun j _=> Finset.univ.measurable_sum
    (fun a _=> ((coordinateLP_measurable P i j (hf a)).norm.pow_const 2).ennreal_ofReal))).pow_const _
  have hmU:Measurable U:=(Finset.univ.measurable_sum (fun a _=> ((hf a).norm.pow_const 2).ennreal_ofReal)).pow_const _
  have hFm:∀a,Measurable (F a):=fun a=> (hf a).comp e.symm.measurable
  have hFi:∀a,Integrable (F a) ((volume:Measure ℝ).prod (volume:Measure Z)):=fun a=> 
    ((coordinateSplit_preserving i).symm e).integrable_comp_emb e.symm.measurableEmbedding |>.2 (hi a)
  have hSlice:∀ᵐz:Z ∂volume,∀a,Integrable (fun x:ℝ=> F a (x,z)) volume:=
    ae_all_iff.mpr fun a=> (hFi a).prod_left_ae
  have hV:∀z:Z,∀x:ℝ,V (e.symm (x,z))=
      (∑j∈S,∑a,ENNReal.ofReal (‖scaledLP P j (fun y=> F a (y,z)) x‖^2))^(p/2):=by
    intro z x
    unfold V
    dsimp [e]
    simp_rw [coordinateLP_chart]
    rfl
  have hSlicePay:∀ᵐz:Z ∂volume,(∫⁻x:ℝ,V (e.symm (x,z))) ≤ smoothLPC P p*(∫⁻x:ℝ,U (e.symm (x,z))):=by
    filter_upwards [hSlice] with z hz
    simp_rw [hV z]
    exact scalar_scaledLP_vector P S (fun a x=> F a (x,z)) (fun a=> (hFm a).comp (measurable_id.prodMk measurable_const))
      hz (fun a x=> hM _ _) hp
  change (∫⁻x,V x) ≤ smoothLPC P p*(∫⁻x,U x)
  rw [←((coordinateSplit_preserving i).symm e).lintegral_comp hmV,
    ←((coordinateSplit_preserving i).symm e).lintegral_comp hmU]
  change (∫⁻z:ℝ×Z,V (e.symm z) ∂(volume:Measure ℝ).prod volume) ≤ 
    smoothLPC P p*(∫⁻z:ℝ×Z,U (e.symm z) ∂(volume:Measure ℝ).prod volume)
  have hMV:Measurable (fun z:ℝ×Z=> V (e.symm z)):=hmV.comp e.symm.measurable
  have hMU:Measurable (fun z:ℝ×Z=> U (e.symm z)):=hmU.comp e.symm.measurable
  rw [lintegral_prod_symm (fun z:ℝ×Z=> V (e.symm z)) hMV.aemeasurable,
    lintegral_prod_symm (fun z:ℝ×Z=> U (e.symm z)) hMU.aemeasurable,←lintegral_const_mul _ hMU.lintegral_prod_left']
  exact lintegral_mono_ae hSlicePay

end
end Directional
