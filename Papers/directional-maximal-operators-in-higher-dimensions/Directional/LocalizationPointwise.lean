import Directional.HighLinePhysical
import Directional.DyadicCells
namespace Directional
open MeasureTheory Set Filter Real Finset Complex R324
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform SchwartzMap RealInnerProductSpace ContDiff ComplexConjugate
noncomputable section
set_option maxHeartbeats 2700000
variable {n:ℕ}

def ratioData (Γ:Finset (CoordinatePair (n+1)))(l:Γ→ℤ)(f:DSpace n→ℂ)(x:DSpace n):ℝ≥0∞:=
  ENNReal.ofReal ‖ratioAct Γ l f x‖
def cellReceiver (S:Finset (DSpace n))(Γ:Finset (CoordinatePair (n+1)))(f:DSpace n→ℂ)(x:DSpace n):ℝ≥0∞:=
  seqSup (I:=cellLabels S Γ) (fun l=>augmentedLine (directionCell S Γ l.val)) (fun l=>ratioData Γ l.val f) x

lemma cellReceiver_measurable (S:Finset (DSpace n))(Γ:Finset (CoordinatePair (n+1)))
    {f:DSpace n→ℂ}(hfi:Integrable f)(hF:Integrable (𝓕 f)):
    Measurable (cellReceiver S Γ f):=Measurable.iSup fun l=>
  augmentedLine_measurable _ (S.finite_toSet.countable.mono (directionCell_subset S Γ l.val))
    ((ratioAct_continuous Γ l.val hfi hF).measurable.norm.ennreal_ofReal)

lemma highLine_cell_bound (S:Finset (DSpace n))(Γ:Finset (CoordinatePair (n+1)))
    {u:DSpace n}(huS:u∈S)(hu:∀i,0<u i)(r:PosRadius)
    {f:DSpace n→ℂ}(hfi:Integrable f)(hF:Integrable (𝓕 f))(x:DSpace n):
    ENNReal.ofReal ‖highLine r u hu (ratioAct Γ (fun s=>vectorLabel u s.val) f) x‖≤
      directionalPointC n*cellReceiver S Γ f x:=by
  let l:cellLabels S Γ:=⟨fun s=>vectorLabel u s.val,Finset.mem_image.mpr ⟨u,huS,rfl⟩⟩
  have hCell:u∈directionCell S Γ l.val:=⟨huS,fun s=>rfl⟩
  have h:=highLine_point_upper r u hu (ratioAct_continuous Γ l.val hfi hF).measurable x
  exact h.trans (mul_le_mul_left' ((augmentedLine_monoAxes (singleton_subset_iff.mpr hCell) (ratioData Γ l.val f) x).trans
    (le_iSup (fun l:cellLabels S Γ=>augmentedLine (directionCell S Γ l.val) (ratioData Γ l.val f) x) l)) _)

lemma actual_localization_pointwise (S:Finset (DSpace n))(hS:∀u∈S,∀i,0<u i)
    {f:DSpace n→ℂ}(hf:Continuous f)(hfi:Integrable f)(hF:Integrable (𝓕 f))
    (hpos:∀x,f x=((‖f x‖:ℝ):ℂ)){M:ℝ}(hM:∀x,‖f x‖≤M)(x:DSpace n):
    lineMax (↑S:Set (DSpace n)) (fun y=>ENNReal.ofReal ‖f y‖) x≤
      directionalPointC n*(coordinateStrong (n+1) (fun y=>ENNReal.ofReal ‖f y‖) x+
        ∑Γ∈allNonemptyPairs n,cellReceiver S Γ f x):=by
  unfold lineMax
  apply iSup_le
  intro u
  apply iSup_le
  intro r
  let hu:=hS u.val u.property
  let l:=vectorLabel u.val
  have hl:∀s:CoordinatePair (n+1),(2:ℝ)^(l s)<u.val s.val.2/u.val s.val.1 ∧
      u.val s.val.2/u.val s.val.1≤(2:ℝ)^(l s+1):=fun s=>dyadicLabel_bounds (div_pos (hu _) (hu _))
  refine (smoothLine_point_lower r u.val hf.measurable hpos hM x).trans ?_
  have he:smoothLine r u.val f x=
      lowLine r u.val hu f x+∑Γ∈allNonemptyPairs n,
        inclusionSign Γ*highLine r u.val hu (ratioAct Γ (fun s=>l s.val) f) x:=by
    rw [←highLine_physical_inclusion r u.val hu l hl hf hfi hF x]
    unfold highLine
    ring
  rw [he]
  refine (ENNReal.ofReal_le_ofReal (norm_add_le _ _)).trans ?_
  rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  refine (add_le_add (lowLine_point_upper r u.val hu hf.measurable x) (ENNReal.ofReal_le_ofReal (norm_sum_le _ _))).trans ?_
  simp_rw [norm_mul,inclusionSign_norm,one_mul,ENNReal.ofReal_sum_of_nonneg (fun Γ _=>norm_nonneg _),mul_add,Finset.mul_sum]
  apply add_le_add
  · exact mul_le_mul_right' (by unfold directionalPointC;exact le_add_left le_rfl) _
  · exact Finset.sum_le_sum (fun Γ _=>highLine_cell_bound S Γ u.property hu r hfi hF x)

lemma cellReceiver_energy (S:Finset (DSpace n))(hS:∀u∈S,∀i,0<u i)
    (Γ:Finset (CoordinatePair (n+1)))(hΓ:Γ.Nonempty)
    {f:DSpace n→ℂ}(hf:Continuous f)(hfi:Integrable f)(hF:Integrable (𝓕 f)){M:ℝ}(hM:∀x,‖f x‖≤M)
    {p:ℝ}(hp:1<p){A B:ℝ≥0∞}(hA:AllLineEnergy (↑S:Set (DSpace n)) p A)
    (hB:∀s:CoordinatePair (n+1),∀l:ℤ,AllLineEnergy (ratioSlice (coordForm s.val.1) (coordForm s.val.2) l S) p B):
    (∫⁻x,cellReceiver S Γ f x^p)≤
      directionalSequenceFactor (n+1) p A B*actualRatioC Γ p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  have h:=actual_directional_sequence_bound (I:=cellLabels S Γ) (↑S:Set (DSpace n)) S.finite_toSet.countable
    (fun l=>directionCell S Γ l.val) (fun l=>directionCell_subset S Γ l.val) hp hA
    (fun l=>directionCell_energy S hS Γ hΓ l.val hp hB) (fun l=>ratioData Γ l.val f)
    (fun l=>(ratioAct_continuous Γ l.val hfi hF).measurable.norm.ennreal_ofReal)
    (fun l x=>ENNReal.ofReal_ne_top)
  change (∫⁻x,cellReceiver S Γ f x^p)≤_ at h
  have he:∀x:DSpace n,(seqSquare (fun l:cellLabels S Γ=>ratioData Γ l.val f) x)^p=
      (∑l:cellLabels S Γ,ENNReal.ofReal (‖ratioAct Γ l.val f x‖^2))^(p/2):=by
    intro x
    unfold seqSquare ratioData
    rw [←ENNReal.rpow_mul,show (1/2:ℝ)*p=p/2 by ring]
    simp_rw [ENNReal.ofReal_pow (norm_nonneg _)]
  simp_rw [he] at h
  exact h.trans ((mul_le_mul_left' (actual_ratio_square Γ (cellLabels S Γ) hf hfi hF hM hp) _).trans_eq (by ring))
end
end Directional
