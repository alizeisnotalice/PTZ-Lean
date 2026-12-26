import Directional.TransportThickening
namespace Directional
open Set MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 2000000

/-- Exact physical realization conclusion of the public Theorem C:
actual finite circular tubes and at most 2^n actual input axes. -/
def GeometricTubeWitness {D:ℕ} (S:Set (EVec D)) (n:ℕ) (δ:ℝ):Prop :=
  ∃ W:Finset (EVec D), (↑W:Set (EVec D))⊆S ∧ W.card≤2^n ∧
    ∃ tubes:Finset (ActualTube (EVec D)),tubes.Nonempty ∧
      (∀ P∈tubes,P.admissible δ ∧ ∃ u∈W,∃ b:ℝ,b≠0∧P.displacement=b•u) ∧
      0<volume.real (tubeUnion tubes 1) ∧
      Real.log (n+1:ℝ)/256≤volume.real (tubeUnion tubes 12)/volume.real (tubeUnion tubes 1)

lemma arcMargin_quarter {n:ℕ} (hn:2≤n):
    (1/(400*(n:ℝ)))=arcMargin n/4:=by
  have h:(n:ℝ)≠0:=by exact_mod_cast (show n≠0 by omega)
  unfold arcMargin
  field_simp [h] <;> ring

theorem actual_geometric_realization_precise {D n:ℕ} (hD:2≤D) (hn:2≤n)
    (S:Set (EVec D)) (h:Form (EVec D)) {δ:ℝ} (hδ:0<δ)
    (ht:HasTree h (1/(400*(n:ℝ))) n S):
    GeometricTubeWitness S n δ:=by
  classical
  obtain ⟨t,htv⟩:=(actual_tree_iff h (1/(400*(n:ℝ))) n S).mp ht
  obtain ⟨u,hu,hne⟩:=ht.truncate (show 0≤n by omega)
  let u0:=normalizeChart h u
  have hu0:h u0=1:=normalizeChart_h h hne
  let T:=chartCoordinates h u0 hu0
  let w:=leafVelocity t T h
  let a:=fun v=>timeCoeff (transportedForm t T v)
  let ξ0:=fun v=>transverseCoeff (transportedForm t T v)
  let e:=1/(400*(n:ℝ))
  have hn':0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have he:0<e:=by dsimp [e];positivity
  have hspeed:∀ s,pathSpeed n e (phaseSpeed a ξ0 (w s)) s:=
    fun s=>chart_tree_speeds t T htv (chartCoordinates_fst h u0 hu0) s
  obtain ⟨ξ,hξ,hspeed'⟩:=actual_perturb_tree_speeds (show 0<D-1 by omega) he a ξ0 w hspeed
  have hspeed'':∀ s,pathSpeed n (arcMargin n) (phaseSpeed a ξ (w s)) s:=by
    intro s
    apply pathSpeed_mono (hspeed' s)
    change 2*(1/(400*(n:ℝ)))≤arcMargin n
    rw [arcMargin_quarter hn]
    linarith [arcMargin_nonneg n]
  let C:=velocityBound w
  obtain ⟨R,hR,hEpos,hgain,hEo,hFo,hEb,hFb⟩:=actual_physical_window_gain hn a ξ hξ (velocityBound_pos w).le
  let E:=lateWindow a ξ R C
  let F:=earlyWindow a ξ R
  have hFp:0<volume.real F:=by
    have hp:0<Real.log (n+1:ℝ)/128:=div_pos (Real.log_pos (by linarith)) (by norm_num)
    have H:0<volume.real F/volume.real E:=hp.trans_le hgain
    exact (div_pos_iff.mp H).elim (fun h=>h.1) (fun h=>False.elim ((not_lt_of_ge hEpos.le) h.2))
  have hseg:∀ z∈F,∃ s:LeafIndex n,∃ c,centeredSegment c (chartDisplacement w s)⊆E ∧
      ∃ t:ℝ,|t|<12/2 ∧ z=c+t•chartDisplacement w s:=by
    intro z hz
    obtain ⟨s,hs,t',ht',heq⟩:=actual_segment_preservation hR a ξ w hspeed'' hz
    exact ⟨s,chartMidpoint w z s,hs,t',by norm_num;exact ht',heq⟩
  have hdispl:∀ s:LeafIndex n,chartDisplacement w s≠0:=by
    intro s hc
    have H:=congrArg Prod.fst hc
    norm_num [chartDisplacement] at H
  letI : (volume:Measure (ℝ×(Fin (D-1)→ℝ))).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨b,hb,tubes,htne,hta,htpos,htgain⟩:=actual_thickening_transport
    (volume:Measure (ℝ×(Fin (D-1)→ℝ))) (volume:Measure (EVec D))
    T.symm (chartDisplacement w) hdispl hEo hFo hEb hFb hEpos hFp
    (by norm_num:1≤(12:ℝ)) hδ (by norm_num:0<(1/2:ℝ)) (by norm_num:(1/2:ℝ)<1) hseg
  let W:=Finset.univ.image (leafAt t)
  have hW:S⊇(↑W:Set (EVec D)):=by
    intro u hu
    obtain ⟨s,_,rfl⟩:=Finset.mem_image.mp hu
    exact (valid_leaf_eligible htv s).1
  have hWcard:W.card≤2^n:=by
    exact Finset.card_image_le.trans_eq (by rw [Finset.card_univ,leafIndex_card])
  refine ⟨W,hW,hWcard,tubes,htne,?_,htpos,?_⟩
  · intro P hP
    obtain ⟨hadm,s,hdis⟩:=hta P hP
    refine ⟨hadm,leafAt t s,Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩,
      b*(1/16)*(h (leafAt t s))⁻¹,?_⟩
    have hleaf: h (leafAt t s)≠0:=(valid_leaf_eligible htv s).2
    refine ⟨mul_ne_zero (mul_ne_zero hb.ne' (by norm_num)) (inv_ne_zero hleaf),?_⟩
    have hz:T (normalizeChart h (leafAt t s))=(1,w s):=
      Prod.ext (chartCoordinates_chart h u0 hu0 hleaf) rfl
    have heq:chartDisplacement w s=(1/16:ℝ)•T (normalizeChart h (leafAt t s)):=by
      rw [hz]
      simp [chartDisplacement]
    rw [hdis,heq,map_smul,T.symm_apply_apply,normalizeChart,smul_smul,smul_smul]
    try ring
  · have h:=mul_le_mul_of_nonneg_left hgain (show 0≤1-(1/2:ℝ) by norm_num)
    have H:=h.trans htgain
    linarith

/-- Theorem C at the paper's arbitrary η and exact sufficient depth
H_n (defined using B=max(1,ceil(800 n η/(1−2η)))). -/
theorem actual_geometric_realization {D n:ℕ} (hD:2≤D) (hn:2≤n)
    (S:Set (EVec D)) {η δ:ℝ} (hη:0<η) (hη1:η<1/2) (hδ:0<δ)
    (hRank:((preciseDepth (max 1 ⌈800*(n:ℝ)*η/(1-2*η)⌉₊) n+1:ℕ):ℕ∞)≤adaptiveWeight η S):
    GeometricTubeWitness S n δ:=by
  let k:=preciseDepth (max 1 ⌈800*(n:ℝ)*η/(1-2*η)⌉₊) n
  have hex:∃ h:Form (EVec D),HasTree h η k S:=by
    by_contra! H
    have hh:adaptiveWeight η S≤(k:ℕ∞):=adaptiveWeight_le_iff.mpr H
    have hbad: k+1≤k:=ENat.coe_le_coe.mp (hRank.trans hh)
    omega
  obtain ⟨h,ht⟩:=hex
  obtain ⟨W,hW,hcard,hprec⟩:=actual_precision_geometric h hη hη1 hn S ht
  exact actual_geometric_realization_precise hD hn S h hδ (hprec.mono hW)

end
end Directional
