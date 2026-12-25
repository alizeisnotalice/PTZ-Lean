import R407.GPPWResolventSeries
namespace R407
noncomputable section
lemma gppw_exists_small_pow {a b:ℝ} (ha:0<a) (hb:0<b) :
    ∃ ε:ℝ,0<ε ∧ ε<1/2 ∧ ε^a<b := by
  let ε := min (1/4:ℝ) ((b/2)^(1/a))
  have he : 0<ε := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨ε,he,(min_le_left _ _).trans_lt (by norm_num),?_⟩
  have h := Real.rpow_le_rpow he.le (min_le_right (1/4:ℝ) ((b/2)^(1/a))) ha.le
  rw [← Real.rpow_mul (by positivity),show 1/a*a=1 by field_simp,Real.rpow_one] at h
  exact h.trans_lt (by linarith)

lemma gppw_choose_scale {a B D:ℝ} (ha:0<a) (hB:0<B) (hD:0≤D):
    ∃ ε:ℝ,0<ε ∧ ε<1/2 ∧ D*ε^a<B := by
  obtain ⟨ε,he,he2,h⟩:=gppw_exists_small_pow ha (div_pos hB (by linarith:0<D+1))
  refine ⟨ε,he,he2,?_⟩
  have h1:= (lt_div_iff₀ (by linarith:0<D+1)).mp h
  nlinarith [Real.rpow_pos_of_pos he a]

lemma gppw_ratio_normalize {p C a b W:ℝ} (hp:0<p) (hC:0≤C) (ha:0≤a) (hb:0≤b) (hW:0<W)
    (h:C^p*a<b) : C*(a/W)^(1/p)<(b/W)^(1/p) := by
  have h' : C^p*(a/W)<b/W := by rw [←mul_div_assoc]; exact div_lt_div_of_pos_right h hW
  have hn:=Real.rpow_lt_rpow (mul_nonneg (Real.rpow_nonneg hC _) (div_nonneg ha hW.le)) h' (show 0<1/p by positivity)
  rw [Real.mul_rpow (Real.rpow_nonneg hC _) (div_nonneg ha hW.le),← Real.rpow_mul hC,
    show p*(1/p)=1 by field_simp,Real.rpow_one] at hn
  exact hn


lemma gppw_ratio_from_scale {p C A B β δ:ℝ} (hC:0≤C) (hA:0≤A) (hB:0<B) (hδ:0<δ)
    (F G:ℝ→ℝ)
    (hF:∀ ε:ℝ,0<ε→ε<1/2→F ε≤A*ε^(β+δ))
    (hG:∀ ε:ℝ,0<ε→ε<1/2→B*ε^β≤G ε) :
    ∃ ε:ℝ,0<ε ∧ ε<1/2 ∧ C^p*F ε<G ε := by
  obtain ⟨ε,he,he2,hs⟩:=gppw_choose_scale hδ hB
    (mul_nonneg (Real.rpow_nonneg hC p) hA)
  refine ⟨ε,he,he2,?_⟩
  calc
    C^p*F ε ≤ C^p*(A*ε^(β+δ)) := mul_le_mul_of_nonneg_left (hF ε he he2) (Real.rpow_nonneg hC p)
    _ = (C^p*A*ε^δ)*ε^β := by rw [Real.rpow_add he]; ring
    _ < B*ε^β := mul_lt_mul_of_pos_right hs (Real.rpow_pos_of_pos he β)
    _ ≤ G ε := hG ε he he2

end
end R407
