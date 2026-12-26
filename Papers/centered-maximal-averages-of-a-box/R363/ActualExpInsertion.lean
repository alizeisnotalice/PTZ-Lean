import R363.ActualExpExpectation
namespace R363
open MeasureTheory Set Real Filter Topology Finset
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 3000000

lemma expExpectation_split {n:ℕ} (i:Fin (n+1)) (J:Finset (Fin (n+1))) {g:ℝ→ℝ}
    (hg:Continuous g) {M:ℝ} (hM:∀ x,‖g x‖≤M) (u:ℝ):
    expExpectation J g u=
      ∫ y:(Fin n→ℝ), (∫ v:ℝ,g (u+(if i∈J then v else 0)+
        ∑ j:Fin n,if i.succAbove j∈J then y j else 0) ∂expMeasure) ∂independentExp n:=by
  letI:=expMeasure_prob
  letI:=independentExp_prob n
  let e:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>ℝ) i
  have hPres:MeasurePreserving e.symm (expMeasure.prod (independentExp n)) (independentExp (n+1)):=
    (measurePreserving_piFinSuccAbove (fun _:Fin (n+1)=>expMeasure) i).symm
  let f:(Fin (n+1)→ℝ)→ℝ:=fun y=>g (u+maskedSum J y)
  have hF:Integrable f (independentExp (n+1)):=expExpectation_integrable J hg hM u
  have hFI:Integrable (f ∘ e.symm) (expMeasure.prod (independentExp n)):=
    (hPres.integrable_comp_emb e.symm.measurableEmbedding).mpr hF
  change ∫ y,f y ∂independentExp (n+1)=_
  rw [←hPres.integral_comp' f]
  change (∫ z,(f ∘ e.symm) z ∂expMeasure.prod (independentExp n))=_
  rw [integral_prod_symm _ hFI]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  apply integral_congr_ae
  apply Eventually.of_forall
  intro v
  change f (e.symm (v,y))=_
  unfold f maskedSum maskLoss
  rw [i.sum_univ_succAbove]
  simp only [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv_apply,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  congr 1;ring

lemma exp_primitive_difference {g:ℝ→ℝ} (hg:Continuous g) (hc:HasCompactSupport g) (z:ℝ):
    (∫ v,testPrimitive g (z+v) ∂expMeasure)-testPrimitive g z=
      (1/2:ℝ)*(∫ v,g (z+v) ∂expMeasure):=by
  letI:=expMeasure_prob
  have hG:=testPrimitive_cont hg
  have hGb:=testPrimitive_bounded hg hc
  have hI:Integrable (fun v=>testPrimitive g (z+v)) expMeasure:=
    boundedMeasurable_integrable ((hG.comp (continuous_const.add continuous_id)).measurable) ((norm_nonneg _).trans (hGb 0)) (fun v=>hGb (z+v))
  have he:(∫ v,testPrimitive g (z+v) ∂expMeasure)-testPrimitive g z=
      ∫ v,testPrimitive g (z+v)-testPrimitive g z ∂expMeasure:=by
    rw [integral_sub hI (integrable_const _),integral_const]
    simp
  rw [he,integral_expMeasure,integral_expMeasure]
  exact exp_two_ibp hg hc z

lemma expExpectation_insert {d:ℕ} (i:Fin d) (J:Finset (Fin d)) (hi:i∉J)
    {g:ℝ→ℝ} (hg:Continuous g) (hc:HasCompactSupport g) (u:ℝ):
    expExpectation (insert i J) (testPrimitive g) u-expExpectation J (testPrimitive g) u=
      (1/2:ℝ)*expExpectation (insert i J) g u:=by
  cases d with
  | zero=>exact Fin.elim0 i
  | succ n=>
    letI:=expMeasure_prob
    letI:=independentExp_prob n
    obtain ⟨M,hM⟩:=hg.bounded_above_of_compact_support hc
    have hG:=testPrimitive_cont hg
    have hGb:=testPrimitive_bounded hg hc
    rw [expExpectation_split i (insert i J) hG hGb,expExpectation_split i J hG hGb,expExpectation_split i (insert i J) hg hM]
    have hMem (j:Fin n):i.succAbove j∈insert i J ↔ i.succAbove j∈J:=by
      simp [Fin.succAbove_ne]
    simp_rw [hMem,mem_insert_self,if_true,if_neg hi,add_zero]
    let z:(Fin n→ℝ)→ℝ:=fun y=>u+∑ j:Fin n,if i.succAbove j∈J then y j else 0
    have hz:Continuous z:=continuous_const.add (continuous_finset_sum _ (fun j _=>by split_ifs;exact continuous_apply _;exact continuous_const))
    have heG:(fun y:(Fin n→ℝ)=>∫ v,testPrimitive g (u+v+∑ j:Fin n,if i.succAbove j∈J then y j else 0) ∂expMeasure)=
        (fun y=>∫ v,testPrimitive g (z y+v) ∂expMeasure):=by
      funext y
      apply integral_congr_ae
      exact Eventually.of_forall fun v=>congrArg (testPrimitive g) (by unfold z;ring)
    have heg:(fun y:(Fin n→ℝ)=>∫ v,g (u+v+∑ j:Fin n,if i.succAbove j∈J then y j else 0) ∂expMeasure)=
        (fun y=>∫ v,g (z y+v) ∂expMeasure):=by
      funext y
      apply integral_congr_ae
      exact Eventually.of_forall fun v=>congrArg g (by unfold z;ring)
    rw [heG,heg]
    simp only [integral_const,measureReal_univ_eq_one,one_smul]
    have hIG:Integrable (fun y=>∫ v,testPrimitive g (z y+v) ∂expMeasure) (independentExp n):=by
      apply boundedMeasurable_integrable
      · have hM:Measurable (fun x:(Fin n→ℝ)×ℝ=>testPrimitive g (z x.1+x.2)):=hG.measurable.comp ((hz.measurable.comp measurable_fst).add measurable_snd)
        exact hM.stronglyMeasurable.integral_prod_right'.measurable
      · exact (norm_nonneg _).trans (hGb 0)
      · intro y
        rw [←Real.norm_eq_abs]
        simpa [measure_univ] using norm_integral_le_of_norm_le_const (μ:=expMeasure) (Eventually.of_forall fun v=>hGb (z y+v))
    have hI0:Integrable (fun y=>testPrimitive g (z y)) (independentExp n):=
      boundedMeasurable_integrable (hG.comp hz).measurable ((norm_nonneg _).trans (hGb 0)) (fun y=>hGb _)
    change (∫ y,∫ v,testPrimitive g (z y+v) ∂expMeasure ∂independentExp n)-
      (∫ y,testPrimitive g (z y) ∂independentExp n)=_
    rw [←integral_sub hIG hI0,←integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y=>exp_primitive_difference hg hc (z y))

end
end R363
