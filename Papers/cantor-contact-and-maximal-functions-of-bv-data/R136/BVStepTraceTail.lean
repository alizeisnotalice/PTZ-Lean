import R136.BVStepScaling
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

def stepTail {d:ℕ} (u:BVSpace d→ℝ) (x e:BVSpace d) (a b δ r:ℝ):Set (BVSpace d):=
  {y|y∈ball x r ∧ δ≤|u y-(if y∈highHalf x e then b else a)|}

lemma stepTail_bound {d:ℕ} {u:BVSpace d→ℝ} (hm:Measurable u) (x e:BVSpace d)
    (a b:ℝ) {r δ:ℝ} (hr:0<r) (hδ:0<δ):
    volume (stepTail u x e a b δ r)/volume (ball x r)≤
      posBallAvg (stepError u a b x e) x r/ENNReal.ofReal δ:=by
  let E:=stepError u a b x e
  let η:=ENNReal.ofReal δ
  let B:=ball x r
  have hE:Measurable E:=stepError_measurable hm a b x e
  have hη:0<η:=ENNReal.ofReal_pos.mpr hδ
  have hηt:η≠⊤:=ENNReal.ofReal_ne_top
  have hTail:=mul_meas_ge_le_lintegral (μ:=volume.restrict B) hE η
  rw [Measure.restrict_apply (measurableSet_le measurable_const hE),inter_comm] at hTail
  have hEq:{y:BVSpace d|η≤E y}={y|δ≤|u y-(if y∈highHalf x e then b else a)|}:=by
    ext y
    exact ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)
  rw [hEq] at hTail
  have hT:volume (stepTail u x e a b δ r)≤(∫⁻ y in B,E y)/η:=
    (ENNReal.le_div_iff_mul_le (Or.inl hη.ne') (Or.inl hηt)).mpr (by simpa [mul_comm,stepTail,B] using hTail)
  calc
    _≤((∫⁻ y in B,E y)/η)/volume B:=ENNReal.div_le_div_right hT _
    _=posBallAvg E x r/η:=by unfold posBallAvg B; simp only [div_eq_mul_inv];ac_rfl

lemma stepTail_tends_zero {d:ℕ} {u:BVSpace d→ℝ} (hm:Measurable u) (x e:BVSpace d)
    (a b:ℝ) {δ:ℝ} (hδ:0<δ)
    (hE:Tendsto (fun r:ℝ=>posBallAvg (stepError u a b x e) x r) (𝓝[>] 0) (𝓝 0)):
    Tendsto (fun r:ℝ=>volume (stepTail u x e a b δ r)/volume (ball x r)) (𝓝[>] 0) (𝓝 0):=by
  have hη:ENNReal.ofReal δ≠0:=(ENNReal.ofReal_pos.mpr hδ).ne'
  have HT:Tendsto (fun r:ℝ=>posBallAvg (stepError u a b x e) x r/ENNReal.ofReal δ) (𝓝[>] 0) (𝓝 0):=
    by simpa using ENNReal.Tendsto.div_const hE (Or.inr hη)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds HT (Eventually.of_forall fun _=>zero_le _)
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact stepTail_bound hm x e a b hr hδ

lemma step_trace_nonneg {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ}
    (hm:Measurable u) (hn:∀ y,0≤u y) (x e:BVSpace d) (he:‖e‖=1)
    {a b:ℝ} (hab:a≤b)
    (hE:Tendsto (fun r:ℝ=>posBallAvg (stepError u a b x e) x r) (𝓝[>] 0) (𝓝 0)):
    0≤a:=by
  by_contra! hA
  let δ:ℝ:= -a
  have hδ:0<δ:=neg_pos.mpr hA
  let C:=ENNReal.ofReal ((1/4:ℝ)^d)
  have hC:0<C:=ENNReal.ofReal_pos.mpr (by positivity)
  have HT:=stepTail_tends_zero hm x e a b hδ hE
  have H:∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),C≤volume (stepTail u x e a b δ r)/volume (ball x r):=by
    filter_upwards [self_mem_nhdsWithin] with r hr
    unfold C
    rw [←subball_volume_ratio x (x-(r/2)•e) hr]
    apply ENNReal.div_le_div_right
    apply measure_mono
    intro y hy
    have hB:=low_subball x e he hr hy
    refine ⟨hB.1,?_⟩
    rw [if_neg hB.2]
    exact (show δ≤u y-a by unfold δ;linarith [hn y]).trans (le_abs_self _)
  exact (not_le_of_gt hC) (ge_of_tendsto HT H)

/-- Vanishing density of the error from a constant, together with an
actual L1 step tangent, forces both traces of that tangent to be equal
to the constant. -/
theorem constant_density_identifies_strong_trace {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ}
    (hm:Measurable u) (x e:BVSpace d) (he:‖e‖=1) (a b p:ℝ)
    (hE:Tendsto (fun r:ℝ=>posBallAvg (stepError u a b x e) x r) (𝓝[>] 0) (𝓝 0))
    (hD:∀ δ:ℝ,0<δ→Tendsto (fun r:ℝ=>volume {y:BVSpace d|y∈ball x r ∧ δ≤|u y-p|}/volume (ball x r)) (𝓝[>] 0) (𝓝 0)):
    a=p ∧ b=p:=by
  let C:=ENNReal.ofReal ((1/4:ℝ)^d)
  have hC:0<C:=ENNReal.ofReal_pos.mpr (by positivity)
  have hOne(side:Bool)(v:ℝ) (hv:v=(if side then b else a)):v=p:=by
    by_contra hV
    let δ:ℝ:=|v-p|/2
    have hδ:0<δ:=div_pos (abs_pos.mpr (sub_ne_zero.mpr hV)) (by norm_num)
    let A:=fun r=>stepTail u x e a b δ r
    let B:=fun r:ℝ=>{y:BVSpace d|y∈ball x r ∧ δ≤|u y-p|}
    have HT:Tendsto (fun r:ℝ=>volume (A r)/volume (ball x r)+volume (B r)/volume (ball x r)) (𝓝[>] 0) (𝓝 0):=by
      simpa only [add_zero] using ((stepTail_tends_zero hm x e a b hδ hE).add (hD δ hδ))
    have H:∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),C≤volume (A r)/volume (ball x r)+volume (B r)/volume (ball x r):=by
      filter_upwards [self_mem_nhdsWithin] with r hr
      let Q:=ball (x+(if side then (r/2) else -(r/2))•e) (r/4)
      have hQB:Q⊆ball x r:=by
        cases side
        · simpa [Q,sub_eq_add_neg,neg_smul] using (low_subball x e he hr).trans inter_subset_left
        · simpa [Q] using (high_subball x e he hr).trans inter_subset_left
      have hQV:volume Q/volume (ball x r)=C:=subball_volume_ratio x _ hr
      have hM(y:BVSpace d)(hy:y∈Q):(if y∈highHalf x e then b else a)=v:=by
        cases side
        · have HH:y∉highHalf x e:=(low_subball x e he hr (by simpa [Q,sub_eq_add_neg,neg_smul] using hy)).2
          simp [HH,hv]
        · have HH:y∈highHalf x e:=(high_subball x e he hr (by simpa [Q] using hy)).2
          simp [HH,hv]
      have hSub:Q⊆A r∪B r:=by
        intro y hy
        have hTri:|v-p|≤|u y-v|+|u y-p|:=by
          calc
            _=|(v-u y)+(u y-p)|:=congrArg abs (by ring)
            _≤_:= (abs_add_le _ _).trans_eq (by rw [abs_sub_comm v])
        by_cases H:δ≤|u y-p|
        · exact Or.inr ⟨hQB hy,H⟩
        · refine Or.inl ⟨hQB hy,?_⟩
          rw [hM y hy]
          unfold δ at *
          linarith [lt_of_not_ge H]
      rw [←hQV,←ENNReal.add_div]
      exact ENNReal.div_le_div_right ((measure_mono hSub).trans (measure_union_le _ _)) _
    exact (not_le_of_gt hC) (ge_of_tendsto HT H)
  exact ⟨hOne false a rfl,hOne true b rfl⟩

end
end R136
