import R17.RadialPower

namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {d:ℕ} [Nonempty (Fin d)]

def potentialExponent (d:ℕ):ℝ := (d:ℝ)/((d:ℝ)-2⁻¹)

lemma potentialExponent_gt_one (hd:1≤d) : 1<potentialExponent d := by
  have hd' : (1:ℝ)≤d:=by exact_mod_cast hd
  unfold potentialExponent
  exact (lt_div_iff₀ (by linarith)).2 (by norm_num <;> linarith)

lemma potentialExponent_identities (hd:1≤d):
    let p:=potentialExponent d
    (1-(d:ℝ))*p+(d:ℝ)=p/2 ∧ -(d:ℝ)*p+(d:ℝ)= -p/2 := by
  have hd' : (1:ℝ)≤d:=by exact_mod_cast hd
  dsimp only
  have H : potentialExponent d*((d:ℝ)-2⁻¹)=d :=
    div_mul_cancel₀ _ (by norm_num <;> linarith)
  norm_num at H
  constructor <;> nlinarith [H]

/-- Translation-invariant punctured-ball moment identity centered at any
actual point y, not a formal radial surrogate. -/
theorem radial_power_inside_translate {q R:ℝ} (hR:0<R) (hq:0<q+(d:ℝ))
    (y:X d) :
    (∫⁻x in {x:X d|0<‖x-y‖ ∧ ‖x-y‖<R},ENNReal.ofReal (‖x-y‖^q) ∂volume)=
      (d:ℝ≥0∞)*volume (ball (0:X d) 1)*
        ENNReal.ofReal (R^(q+(d:ℝ))/(q+(d:ℝ))) := by
  let F:X d→ℝ≥0∞:=({x:X d|0<‖x‖ ∧ ‖x‖<R} : Set (X d)).indicator
    (fun x=>ENNReal.ofReal (‖x‖^q))
  have hF : Measurable F := (measurable_norm.pow_const q).ennreal_ofReal.indicator
    ((measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const))
  have hmeas : MeasurableSet {x:X d|0<‖x-y‖ ∧ ‖x-y‖<R}:=
    (measurableSet_lt measurable_const (measurable_id.sub measurable_const).norm).inter
      (measurableSet_lt (measurable_id.sub measurable_const).norm measurable_const)
  rw [←lintegral_indicator hmeas]
  change (∫⁻ x:X d,({x:X d|0<‖x-y‖ ∧ ‖x-y‖<R}:Set (X d)).indicator
    (fun x=>ENNReal.ofReal (‖x-y‖^q)) x ∂volume)=_
  have he : (fun x:X d=>({x:X d|0<‖x-y‖ ∧ ‖x-y‖<R}:Set (X d)).indicator
    (fun x=>ENNReal.ofReal (‖x-y‖^q)) x)=(fun x=>F (x+(-y))) := by
    funext x
    unfold F
    simp only [sub_eq_add_neg]
    by_cases hx : 0<‖x + -y‖ ∧ ‖x + -y‖<R
    · rw [indicator_of_mem (show x∈{x:X d|0<‖x+ -y‖∧‖x+ -y‖<R} from hx)]
      rw [indicator_of_mem (show x+ -y∈{x:X d|0<‖x‖∧‖x‖<R} from hx)]
    · rw [indicator_of_notMem (show x∉{x:X d|0<‖x+ -y‖∧‖x+ -y‖<R} from hx)]
      rw [indicator_of_notMem (show x+ -y∉{x:X d|0<‖x‖∧‖x‖<R} from hx)]
  rw [he]
  have H := (measurePreserving_add_right (volume:Measure (X d)) (-y)).lintegral_comp_emb
    (measurableEmbedding_addRight _) F
  change (∫⁻x:X d,F (x+ -y) ∂volume)=∫⁻x:X d,F x ∂volume at H
  rw [H]
  unfold F
  rw [lintegral_indicator (show MeasurableSet {x:X d|0<‖x‖∧‖x‖<R} from
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const))]
  exact radial_power_inside hR hq

/-- Translation-invariant exterior radial power integral. -/
theorem radial_power_outside_translate {q R:ℝ} (hR:0<R) (hq:q+(d:ℝ)<0)
    (y:X d) :
    (∫⁻x in {x:X d|R<‖x-y‖},ENNReal.ofReal (‖x-y‖^q) ∂volume)=
      (d:ℝ≥0∞)*volume (ball (0:X d) 1)*
        ENNReal.ofReal (-R^(q+(d:ℝ))/(q+(d:ℝ))) := by
  let F:X d→ℝ≥0∞:=({x:X d|R<‖x‖}:Set (X d)).indicator
    (fun x=>ENNReal.ofReal (‖x‖^q))
  have hmeas : MeasurableSet {x:X d|R<‖x-y‖}:=
    measurableSet_lt measurable_const (measurable_id.sub measurable_const).norm
  rw [←lintegral_indicator hmeas]
  have he : (fun x:X d=>({x:X d|R<‖x-y‖}:Set (X d)).indicator
    (fun x=>ENNReal.ofReal (‖x-y‖^q)) x)=(fun x=>F (x+(-y))) := by
    funext x
    unfold F
    simp only [sub_eq_add_neg]
    by_cases hx : R<‖x + -y‖
    · rw [indicator_of_mem (show x∈{x:X d|R<‖x+ -y‖} from hx)]
      rw [indicator_of_mem (show x+ -y∈{x:X d|R<‖x‖} from hx)]
    · rw [indicator_of_notMem (show x∉{x:X d|R<‖x+ -y‖} from hx)]
      rw [indicator_of_notMem (show x+ -y∉{x:X d|R<‖x‖} from hx)]
  rw [he]
  have H := (measurePreserving_add_right (volume:Measure (X d)) (-y)).lintegral_comp_emb
    (measurableEmbedding_addRight _) F
  change (∫⁻x:X d,F (x+ -y) ∂volume)=∫⁻x:X d,F x ∂volume at H
  rw [H]
  unfold F
  rw [lintegral_indicator (show MeasurableSet {x:X d|R<‖x‖} from
    measurableSet_lt measurable_const measurable_norm)]
  exact radial_power_outside hR hq

end
end R17
